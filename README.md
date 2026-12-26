# Derivation pad

A small algebra system for deriving results **by hand**. Nothing is worked out for you: every line
comes from a named rule you choose, by tapping a term or dragging one term onto another, and the pad
records the rule and any condition it needs (a cancelled factor being non-zero, a boundary term
vanishing, the order of integration being exchangeable). The finished derivation exports as LaTeX.

It runs in a browser with no build step and no server. The only dependency is KaTeX, which is vendored.

## Try it

Open `index.html` in a browser. "How to use the pad" at the top of the page is the manual; in short:

- **Tap** a term to select it and see the rules that apply, each with a preview. Tap again to widen
  the selection. Shift-click, or drag a box, to select several terms; if they share a factor,
  factoring it out is the first suggestion.
- **Drag** a term onto another. Dotted marks show where a drop does something, and a preview under
  the pointer shows the line as it would read. A factor out of a sum factors it out; onto a sum
  distributes it; onto its copy across a fraction bar (at any depth of nesting) cancels it; a term
  across the equals sign moves it over.
- **Operation chips** (Fourier transform, d/d□, ∫, δ/δf, †, d) act on a term or on both sides.
- **Assumptions and definitions**: every symbol is real unless you say otherwise (positive, integer,
  complex, infinitesimal, operator, self-adjoint, matrix, "depends on"). Operators and matrices do
  not commute. Definitions and earlier equations can be dragged in to substitute.
- **Write the next line by hand** when no rule fits: the pad tests it numerically against the
  previous line and says whether they agree.
- **Write-up in LaTeX**: `align*` with the reason and the conditions for each step.

## Publish the demo with GitHub Pages

The repository is itself the static site: `index.html` at the top level loads everything by relative
paths, and `.nojekyll` tells Pages to serve the files as they are. In the repository on GitHub open
Settings, Pages, choose "Deploy from a branch", branch `main`, folder `/ (root)`, and save. The demo
appears at `https://<user>.github.io/<repository>/` a minute or so later.

The demo includes four small original problems (`src/problems/`) to show problem mode.

## What is in it

| File | Contents |
|---|---|
| `src/alg-core.js` | Expression trees, the typing syntax, the LaTeX printer, and the arithmetic done without comment |
| `src/alg-rules.js` | About 120 rules (arranging, factoring, fractions, powers, calculus, series, limits, index notation with upper and lower indices, curvature tensors, distributions, combinatorics, thermodynamic derivatives, commutators, Fourier transforms, functional derivatives) and what each drag means |
| `src/alg-matrix.js` | Exact matrix algebra: products, determinants, inverses, A = UΛU† for self-adjoint matrices, the Jordan form otherwise |
| `src/alg-latex.js` | Reads LaTeX input (`\frac`, `\sqrt`, indices, derivatives, integrals, sums, limits, accents) into the typing syntax |
| `src/alg-check.js` | Numerical checking only (never used to derive): evaluates two expressions at random points, including derivatives, integrals, sums and repeated indices |
| `src/derive.js`, `src/derive.css` | The interface |
| `bin/verify-problem.js` | Checks a problem file (see `PROBLEMS.md`) |
| `test/` | Engine tests |

## Embed it in a page

```html
<link rel="stylesheet" href="vendor/katex.min.css"><link rel="stylesheet" href="src/derive.css">
<div id="pad"></div>
<script src="vendor/katex.min.js"></script>
<script src="src/alg-core.js"></script><script src="src/alg-rules.js"></script>
<script src="src/alg-matrix.js"></script><script src="src/alg-check.js"></script><script src="src/alg-latex.js"></script>
<script src="src/derive.js"></script>
<script>
  const pad = DerivePad.mount(document.getElementById('pad'));
  // pad.state(), pad.latex(), pad.openProblem(v, s, k), pad.destroy()
</script>
```

The pad takes its colours from CSS variables on the page (`--acc`, `--line`, `--panel`, `--mute`,
`--code`, `--ink`, `--bad`, `--key`) and falls back to its own. Derivations are kept in
`localStorage` under keys beginning `tp:drv`.

## Use the engine from Node

```js
const ALG = require('derivation-pad');
const C = {assume: {a: {field: 'positive'}}, dim: 3};
const e = ALG.parse('(a*b + a*c)/(a*d)', C);
for (const o of ALG.options(e, [], {C, eqs: []}))      // rules that apply to the whole line
  console.log(o.n, '->', o.res && ALG.str(o.res), o.cond);
ALG.drag(e, [0, 0, 0], [0], 'L', {C});                  // what dragging a out of the sum means
ALG.tex(e, C, true);                                    // LaTeX
ALG.spotCheck(e, ALG.parse('(b + c)/d', C), C);         // {v: 'same', n: 6}
```

Expressions may be typed in the pad's plain syntax or in LaTeX. Plain syntax: `a*b`, `a/b`, `a^2`, `sqrt(x)`, `diff(f, x)`, `pdiff(f, x)`, `int(f, x, a, b)`,
`sum(f, n, 1, N)`, `lim(f, x, a)`, `fdiff(F, f)`, `[A, B]`, `delta_{ij}`, `eps_{ijk}`,
Greek letters by name, upper and lower indices `A_{^mu nu}`, accents `hat(x)`, `n!`, `binom(n, k)`,
`pdiff(S, V, T)` for a derivative at fixed T. "How to type things" in the pad lists the rest.

## Problem sets

The pad can pose problems: a statement, a starting line, hints, and a stored answer against which
the reader's result is tested for form, algebraically and numerically. Four demo problems ship in
`src/problems/`; `PROBLEMS.md` describes the format and how to add your own.

## Documents

- [docs/syntax.pdf](docs/syntax.pdf): the complete typing syntax, plain and LaTeX.
- [docs/soundness.pdf](docs/soundness.pdf): why the drags are correct, and what that claim covers.

## Are the drags correct?

Each kind of drag relies on one identity (factoring, cancelling across a fraction bar, moving a term
across an equals sign, contracting a delta, the product rule, and so on). Those identities are stated
and proved in Lean 4 with Mathlib in [proofs/Gestures.lean](proofs/Gestures.lean): 38 theorems, with
the condition each needs (such as `a ≠ 0`) as a hypothesis. To check them yourself:

```
cd proofs && lake exe cache get && lake build
```

The JavaScript that performs the drags is not formally verified. It is tested against the same
mathematics: `test/soundness.js` asks the engine for every drag it offers on 42 lines and checks each
result numerically (3,015 drags, none wrong). Details and limits are in the soundness document.

## Export a derivation as a Lean 4 theorem

The Export tab gives the derivation as LaTeX or as a theorem for Lean 4 with Mathlib
(`ALG.toLean(pad)` in the engine, `src/alg-lean.js`). A chain of expressions becomes
`theorem … : first = last` proved by a `calc` with one line per step; a chain of equations becomes
`theorem … (h0 : first equation) : last equation` with one `have` per step. "Positive" is a
hypothesis, definitions and known relations are hypotheses, and every factor in a denominator gets a
hypothesis that it is not zero.

| In the pad | In Lean |
| --- | --- |
| real symbols | `(a b : ℝ)`; a symbol that depends on `t` is a function `ℝ → ℝ` |
| `I`, or a symbol declared complex | the whole derivation is stated over `ℂ`; real symbols are cast into it |
| operators, `[A, B]` | elements of a ring `R` with `[Algebra ℝ R]` (or `ℂ`); products keep their order, a number times an operator is `c • A`, and `[A, B]` is `A * B - B * A` |
| a known commutator, such as `[x, p] = I*hbar` | a hypothesis, used to reorder products |
| `sum(f, n, a, b)` | `∑ n ∈ Finset.Icc a b, f` with integer limits |
| `diff`, `int` with limits | `deriv`, `∫ x in a..b, f` |

The export is a statement with a proof attempt, and only Lean decides whether it holds. Steps that use
a calculus or summation rule are left as `sorry`, because they need differentiability, integrability
or index assumptions the pad does not track. Index notation, matrices written out, limits, infinite
sums, indefinite integrals, functional derivatives and functions of operators (adjoint, inverse,
exponential) are not exported yet and are refused by name. To have Lean check the test derivations
(31 that it must accept, and five deliberately wrong ones that it must reject):

```
LEAN_PROJECT=/path/to/a/lean/project/with/mathlib node test/lean.js
```

## Work on a part

Select a piece of a line and press "Work on this part": it opens as its own derivation, and "Put the
result back" replaces the piece in the line it came from as one step, carrying the part's conditions.
The Parts tab draws the derivations as a graph, each with its start, result and a numerical check.

## Tests

```
npm test
```

## Known limits

- Matrix normal forms need eigenvalues expressible with rational numbers, i and one square root.
- Integrals come from a short table; simplification of nested radicals is basic.
- The numerical check compares at random points: agreement is strong evidence, not proof, and it
  cannot judge expressions with operators or unspecified matrices, definitions such as the
  curvature tensors, or thermodynamic relations between unspecified functions.
- LaTeX input covers the constructs listed in the syntax document; `\pm`, `\nabla` and bra-kets
  are refused by name.
- Tested in Chromium and in WebKit on macOS; touch dragging is supported.

## Licence

MIT (see `LICENSE`). KaTeX is included under its own MIT licence (`vendor/KATEX-LICENSE`).
