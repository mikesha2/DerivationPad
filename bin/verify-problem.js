#!/usr/bin/env node
/* Check a file of derivation problems against the derivation pad's own engine.
   node tools/verify_problem.js FILE.json          verify; writes FILE.ok when every problem passes
   node tools/verify_problem.js --try 'EXPR' ['{"U":{"field":"function"}}']   show how the pad reads an expression */
const fs=require('fs'),path=require('path'),crypto=require('crypto');const D=path.join(__dirname,'../src/');
for(const f of ['core','rules','matrix','check','latex'])require(D+'alg-'+f+'.js');const katex=require(path.join(__dirname,'../vendor/katex.min.js'));const A=globalThis.ALG;
const WORDS=new Set('sin cos tan exp log ln sqrt sinh cosh tanh abs atan asin acos dirac step det tr inv transpose dag conj O d Re Im eye diff pdiff int sum lim fdiff FT IFT comm D delta eps oo pi I e'.split(' ').concat(A.GREEK));
const FIELDS=new Set('real positive integer complex constant infinitesimal function operator hermitian unitary matrix diagonal'.split(' '));
function words(src){const bad=[];for(const m of src.replace(/_\{[^}]*\}/g,' ').matchAll(/[A-Za-z]{2,}/g)){const w=m[0];if(WORDS.has(w))continue;/* a run of letters made of known words is fine, e.g. "omega" inside; otherwise it is read as a product of single letters */bad.push(w)}return[...new Set(bad)]}
function rd(src,C,what,errs){if(typeof src!=='string'||!src.trim()){errs.push(what+': missing');return null}const w=words(src);if(w.length)errs.push(what+': "'+w.join('", "')+'" would be read as a product of single letters. Use single-letter symbols (with a digit, capital or x/y/z subscript such as m_1, k_B, v_x), Greek names, or the listed functions.');
 if(/_\{?[a-z]{2,}/.test(src.replace(/_\{[a-z, ]+\}/g,'').replace(new RegExp('_(?:'+A.GREEK.join('|')+')(?![A-Za-z])','g'),'')))errs.push(what+': subscripts must be one character (x_0, k_B, v_x) or index lists such as delta_{ij}');
 try{A.setC(C);return A.parse(src,C)}catch(e){errs.push(what+': cannot be read: '+e.message+'   ['+src+']');return null}}
function maths(t,what,errs){for(const m of String(t).matchAll(/\$\$([^]+?)\$\$|\$([^$]+?)\$/g)){try{katex.renderToString(m[1]||m[2],{throwOnError:true,strict:false})}catch(e){errs.push(what+': invalid maths $'+(m[1]||m[2])+'$: '+e.message.slice(0,90))}}
 if((String(t).replace(/\$\$[^]+?\$\$/g,'').match(/\$/g)||[]).length%2)errs.push(what+': unbalanced $')}
const kinds=e=>{const k=new Set();(function go(x){if(['der','int','sum','lim','fder','comm'].includes(x.t)||(x.t==='fn'&&['FT','IFT','eval'].includes(x.name)))k.add(x.t);if(x.a)x.a.forEach(go)})(e);return k};
function check(p,n){const errs=[],w=[];const C={assume:p.assume||{},dim:3};
 for(const k of ['title','statement','start','answer'])if(typeof p[k]!=='string'||!p[k].trim())errs.push(k+': missing');
 if(errs.length)return{errs,w};
 if(p.title.length>90)errs.push('title: longer than 90 characters');if(/\$/.test(p.title))errs.push('title: plain words only, no maths');
 if(p.statement.length<80)errs.push('statement: too short to be self-contained');maths(p.statement,'statement',errs);
 if(!Array.isArray(p.hints)||p.hints.length<2||p.hints.length>6)errs.push('hints: give 2 to 6 short hints');else p.hints.forEach((h,i)=>maths(h,'hint '+(i+1),errs));
 for(const[s,a]of Object.entries(C.assume)){if(a.field&&!FIELDS.has(a.field))errs.push('assume.'+s+': unknown field "'+a.field+'"');if(a.dep&&!Array.isArray(a.dep))errs.push('assume.'+s+'.dep must be a list')}
 if(!['equal','solve'].includes(p.kind))errs.push('kind: must be "equal" or "solve"');
 const defs=(p.defs||[]).map((d,i)=>{const e=rd(d,C,'defs['+i+']',errs);if(e&&e.t!=='eq')errs.push('defs['+i+']: needs an = sign');return e});
 const st=rd(p.start,C,'start',errs),an=rd(p.answer,C,'answer',errs);if(errs.length||!st||!an)return{errs,w};
 const allow=new Set([...A.syms(an)]),extra=[...A.syms(st)].filter(x=>!allow.has(x)&&!A.CONSTS.has(x)&&x!=='e'),ka=kinds(an),open=[...kinds(st)].filter(x=>!ka.has(x));
 if(p.kind==='equal'){
  if(st.t==='eq'&&an.t!=='eq')errs.push('kind "equal": start is an equation but the answer is not');
  const r=A.compare(st,an,C,defs);
  if(r.num==='differs')errs.push('start and answer are NOT equal numerically'+(r.at?' (for example at '+r.at+')':'')+'. One of them is wrong, or a definition or dependence is missing.');
  else if(r.num!=='same')errs.push('start and answer could not be compared numerically (operators, matrices, indefinite integrals, oscillating or divergent integrals, Dirac deltas and unknown words cannot be evaluated). Choose a formulation that can be evaluated.');
  if(!extra.length&&!open.length&&r.alg)errs.push('nothing to derive: the start already has the form of the answer');
  if(!extra.length&&!open.length&&!r.alg)w.push('the start is already written in the answer\'s quantities with nothing to carry out, so the pad will accept it at once only if the reader presses Check; make sure the algebra is the point of the problem');
 }else if(p.kind==='solve'){
  const solved=an.t==='eq'&&['sym','idx','der','fn'].includes(an.a[0].t);
  if(st.t!=='eq')errs.push('kind "solve": start must be an equation');if(!solved)errs.push('kind "solve": answer must have the form  quantity = expression');
  if(!errs.length){const own=A.holds(A.withDefs(st,defs,C),C);if(own.v==='same')errs.push('kind "solve": the start equation is an identity, so there is nothing to solve');
   const r=A.holds(A.withDefs(st,[an,...defs],C),C);if(r.v==='differs')errs.push('the answer does NOT satisfy the start equation'+(r.at?' (for example at '+r.at+')':''));else if(r.v!=='same')errs.push('could not test numerically that the answer satisfies the start equation');
   if(!A.any(st,x=>A.key(x)===A.key(an.a[0])))errs.push('kind "solve": the quantity on the left of the answer does not appear in the start equation')}}
 return{errs,w}}
if(process.argv[2]==='--try'){const C={assume:JSON.parse(process.argv[4]||'{}'),dim:3};const errs=[];const e=rd(process.argv[3],C,'expression',errs);if(e){console.log('read as :',A.str(e));console.log('LaTeX   :',A.tex(e,C,true));const v=A.numeric(e.t==='eq'?e.a[0]:e,C);console.log('value at a random point:',v.every(Number.isFinite)?v[0].toPrecision(6)+(v[1]?' + '+v[1].toPrecision(6)+'i':''):'cannot be evaluated numerically')}errs.forEach(x=>console.log('PROBLEM:',x));process.exit(errs.length?1:0)}
const file=process.argv[2];let J;try{J=JSON.parse(fs.readFileSync(file,'utf8'))}catch(e){console.log('NOT VALID JSON:',e.message);process.exit(1)}
if(!Array.isArray(J)||J.length>4){console.log('The file must be a JSON list of 0 to 4 problems.');process.exit(1)}
let bad=0;J.forEach((p,i)=>{const{errs,w}=check(p,i);if(errs.length){bad++;console.log('Problem '+(i+1)+' ('+(p.title||'untitled')+'):');errs.forEach(e=>console.log('  ERROR: '+e))}w.forEach(x=>console.log('  note (problem '+(i+1)+'): '+x))});
if(bad){console.log(bad+' problem(s) need fixing. Fix them, or remove a problem that cannot be made to verify.');process.exit(1)}
fs.writeFileSync(file.replace(/\.json$/,'.ok'),crypto.createHash('sha1').update(fs.readFileSync(file)).digest('hex'));console.log('VERIFIED '+J.length+' problem(s)');
