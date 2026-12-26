# Problem sets for the pad

A problem is one JSON object; a file holds a list of them.

```json
[{
  "title": "Period of small oscillations",
  "kind": "solve",
  "statement": "A mass $m$ on a spring of stiffness $k$ ... Solve for the period $T$.",
  "assume": {"m": {"field": "positive"}, "k": {"field": "positive"}, "T": {"field": "positive"}},
  "defs": ["omega = sqrt(k/m)"],
  "start": "omega*T = 2*pi",
  "answer": "T = 2*pi*sqrt(m/k)",
  "hints": ["Divide both sides by omega.", "Substitute the definition of omega."]
}]
```

- `kind`: `"equal"` (the start is an expression and the answer is the same quantity in the form
  asked for) or `"solve"` (the start is an equation and the answer isolates the unknown).
- `assume`: the same assumptions as in the pad (`field`: `real`, `positive`, `integer`, `complex`,
  `infinitesimal`, `operator`, `hermitian`, `matrix`; `depends`: list of variables). A symbol may
  carry `"range": [low, high]` when a formula holds only in part of its domain; the numerical test
  then samples there.
- `defs`: equations the reader may drag in.
- `statement` and `hints` are text with `$...$` mathematics.

Check a file before using it:

```
node bin/verify-problem.js my-problems.json
node bin/verify-problem.js --try 'int(x^2, x, 0, 1)'
```

For `equal` it tests that start and answer agree numerically (with the definitions substituted);
for `solve`, that the answer satisfies the starting equation. It also flags words and subscripts the
parser would misread.

To make a set available in the pad, put next to `src/derive.js` a folder `problems/` with

- `problems/index.js`: `window.DPROBIX = {"<volume>": {"<section>": [["<title>", 0], ...]}}`
- `problems/vNN.js` (two-digit volume): `window.DPROB = window.DPROB || {}; window.DPROB[<volume>] = {"<section>": [ ...problems... ]}`

and load `problems/index.js` before `derive.js`. "Volume" and "section" are just two levels of
grouping. `pad.openProblem(volume, section, k)` opens the k-th problem of a section.

Optionally `window.DPROBNAMES = {"<volume>": "Name shown in the menu"}` names the top-level groups.
