/* Node entry: the algebra engine without the interface.
   const ALG = require('derivation-pad');
   const C = {assume: {}, dim: 3};
   const e = ALG.parse('a*b + a*c', C);
   ALG.options(e, [], {C, eqs: []})   -> the rules that apply, each with its result
   ALG.tex(e, C, true)                -> LaTeX */
for (const f of ['core', 'rules', 'matrix', 'check', 'latex', 'lean']) require('./src/alg-' + f + '.js');
module.exports = globalThis.ALG;
