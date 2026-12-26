/* Lean 4 export. Each derivation below is exported as a theorem; the test checks the shape of the export.
   To have Lean check the proofs as well, give a directory of a Lean project that has Mathlib:
     LEAN_PROJECT=/path/to/project node test/lean.js      (each file is checked with `lake env lean`)
   The last derivation contains a wrong step on purpose: Lean must reject it. */
const D=require('path').join(__dirname,'../src/');for(const f of ['core','rules','matrix','check','latex','lean'])require(D+'alg-'+f+'.js');
const A=globalThis.ALG,fs=require('fs'),os=require('os'),path=require('path'),cp=require('child_process');
const pad=(name,assume,defs,lines)=>{const C={assume};return{name,assume,defs:defs.map(d=>({e:A.parse(d,C)})),lines:lines.map((l,i)=>({e:A.parse(Array.isArray(l)?l[0]:l,C),why:i?(Array.isArray(l)?l[1]:'step'):'',cond:[]}))}};
const GOOD=[
 pad('fractions',{},[],['(a*b + a*c)/(a*d) + 1/d',['(a*(b + c))/(a*d) + 1/d','Factor out a'],['(b + c)/d + 1/d','Cancel the common factor'],['(b + c + 1)/d','Combine the two fractions']]),
 pad('nested',{},[],['(a/b)/(c/b)','a/c']),pad('lone term',{},[],['a + b','a*(1 + b/a)']),
 pad('solve linear',{},[],['a*x + b = c','a*x = c - b','x = (c - b)/a']),pad('cross multiply',{},[],['a/b = c/d','a = (c/d)*b','a*d = c*b']),
 pad('energy',{m:{field:'positive'}},['p = m*v'],['p^2/(2*m)','(m*v)^2/(2*m)','m*v^2/2']),
 pad('lorentz',{c:{field:'positive'}},[],['(X + c*T*(V/c))/sqrt(1 - V^2/c^2)','(X + T*V)/sqrt(1 - V^2/c^2)']),
 pad('sqrt square',{a:{field:'positive'}},[],['sqrt(a)*sqrt(a) + b','a + b']),pad('sqrt quotient',{a:{field:'positive'}},[],['a/sqrt(a)','sqrt(a)']),
 pad('exp',{},[],['exp(a)*exp(b) + exp(a)*c','exp(a)*(exp(b) + c)','exp(a + b) + exp(a)*c']),
 pad('circle',{},['x^2 + y^2 = r^2'],['x^2 + y^2 + z^2','r^2 + z^2']),
 pad('kinetic',{x:{dep:['t']},m:{field:'positive'}},[],['m*diff(x,t)^2/2 + m*diff(x,t)^2/2','m*diff(x,t)^2']),
 pad('product rule',{x:{dep:['t']},y:{dep:['t']}},[],['diff(x*y, t)',['diff(x,t)*y + x*diff(y,t)','Product rule']]),
 pad('integral',{},[],['int(a*f(x), x, 0, 1) + b - b','int(a*f(x), x, 0, 1)',['a*int(f(x), x, 0, 1)','Constant out of the integral']]),
 pad('divide eq',{},[],['(a + b)*x = c*x + d','(a + b)*x - c*x = d','x*(a + b - c) = d','x = d/(a + b - c)']),
 pad('powers',{},[],['x^(-2)*x^3 + a^b*a^c','x + a^b*a^c']),pad('trig',{},[],['sin(x)^2*a + cos(x)^2*a','a*(sin(x)^2 + cos(x)^2)']),
 pad('quadratic eq',{},[],['x^2 + 2*x + 1 = 0','(x + 1)^2 = 0'])];
const WRONG=[pad('wrong step',{},[],['a + b','a*b']),pad('wrong equation',{},[],['a*x = b','x = b*a'])];
const SORRY={'product rule':1,integral:1};let fails=0;const bad=m=>{fails++;console.log('FAIL',m)};
const dir=fs.mkdtempSync(path.join(os.tmpdir(),'pad-lean-')),proj=process.env.LEAN_PROJECT;
const lean=f=>{try{cp.execFileSync('lake',['env','lean',f],{cwd:proj,stdio:'pipe'});return true}catch(e){return false}};
GOOD.concat(WRONG).forEach((p,i)=>{let r;try{r=A.toLean(p)}catch(e){return bad(p.name+': '+e.message)}
 if(!/^theorem derivation_/m.test(r.src)||!r.src.includes('import Mathlib'))bad(p.name+': not a theorem');if((SORRY[p.name]||0)!==r.sorries)bad(p.name+': '+r.sorries+' sorry');
 if(proj){const f=path.join(dir,'T'+i+'.lean');fs.writeFileSync(f,r.src);const ok=lean(f),want=i<GOOD.length;if(ok!==want)bad(p.name+(want?': Lean rejects the proof':': Lean ACCEPTS a wrong step'))}});
for(const[src,what]of[['eps_{ijk}*a_j*b_k','index notation'],['[A, B]','a commutator'],['sum(x^n, n, 0, oo)','a sum']]){let m='';try{A.toLean(pad('x',{},[],[src]))}catch(e){m=e.message}if(!m.includes(what))bad(src+' should be refused as '+what)}
console.log(fails?fails+' FAILED':'ALL OK lean export: '+GOOD.length+' derivations'+(proj?', proofs checked by Lean, '+WRONG.length+' wrong ones rejected':' (proofs not run: set LEAN_PROJECT to check them with Lean)'));process.exit(fails?1:0);
