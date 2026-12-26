/* Lean 4 export for the derivation pad: A.toLean(pad) writes a derivation as a theorem for Lean 4 with Mathlib.
   pad = {name, assume, defs:[{e}], lines:[{e, why, cond}]}.

   - A derivation of expressions  e0 = e1 = ... = en  becomes   theorem T (...) : e0 = en   proved by a `calc` with one
     line per step. A derivation of equations becomes   theorem T (...) (h0 : first equation) : last equation   with one
     `have` per step.
   - Symbols are real numbers; a symbol that depends on others is a function of them; "positive" becomes a hypothesis.
   - Definitions with a single symbol on the left are substituted (`subst`); other known relations are hypotheses.
   - Every factor that stands in a denominator gets a hypothesis that it is not zero, and every square root one that its
     argument is not negative. These are the conditions the steps of the pad rely on.
   - Each step is closed by a short tactic script. A step that uses calculus (the set of derivatives or integrals in the
     line changes) is left as `sorry` with the rule named, because it needs differentiability or integrability
     assumptions that the pad does not track.
   The export is a statement together with a proof attempt: only Lean can say whether the proof is accepted.
   Not covered (reported by name): index notation, operators and commutators, matrices, sums, limits, indefinite and
   improper integrals, Fourier transforms, functional derivatives, complex numbers. */
(function(){const A=globalThis.ALG;
const GREEK={alpha:'α',beta:'β',gamma:'γ',delta:'δ',epsilon:'ε',varepsilon:'ε',zeta:'ζ',eta:'η',theta:'θ',vartheta:'ϑ',iota:'ι',kappa:'κ',lambda:'lam',mu:'μ',nu:'ν',xi:'ξ',rho:'ρ',sigma:'σ',tau:'τ',upsilon:'υ',phi:'φ',varphi:'ϕ',chi:'χ',psi:'ψ',omega:'ω',
 Gamma:'Γ',Delta:'Δ',Theta:'Θ',Lambda:'Λ',Xi:'Ξ',Pi:'Pi_',Sigma:'Sigma_',Upsilon:'Υ',Phi:'Φ',Psi:'Ψ',Omega:'Ω',hbar:'ℏ',ell:'ℓ'};
const RESERVED=new Set('at by do else end from fun have if in let open show then with where calc match theorem lemma def example variable namespace section import Type Sort Prop set_option instance class structure deriving mutual private protected universe using suffices obtain exists forall'.split(' '));
const FN={sin:'Real.sin',cos:'Real.cos',tan:'Real.tan',sinh:'Real.sinh',cosh:'Real.cosh',tanh:'Real.tanh',exp:'Real.exp',log:'Real.log',asin:'Real.arcsin',acos:'Real.arccos',atan:'Real.arctan'};
const NOT={idx:'index notation',comm:'a commutator',mat:'a matrix',sum:'a sum',lim:'a limit',fder:'a functional derivative'};
const ident=n=>{const parts=n.replace(/~(\w+)/g,'_$1').split('_'),h=GREEK[parts[0]]||parts[0];let s=[h,...parts.slice(1).map(p=>GREEK[p]&&GREEK[p].length===1?GREEK[p]:p)].join('_').replace(/[^\p{L}\p{N}_]/gu,'_');if(/^[0-9]/.test(s))s='x'+s;if(RESERVED.has(s))s+='_';return s};
const fail=m=>{throw new Error('The Lean export does not cover '+m+' yet.')};
A.toLean=function(pad){const assume=pad.assume||{},lines=pad.lines||[];if(lines.length<1)throw new Error('There is nothing to export yet.');
 const C={assume,dim:pad.dim||3},fld=n=>(assume[n]||{}).field||'real',dep=n=>(assume[n]||{}).dep||[];
 const vars=new Map(),fns=new Map();/* name -> arity */
 const scan=e=>{if(NOT[e.t])fail(NOT[e.t]);
  if(e.t==='sym'){if(e.name==='I')fail('complex numbers');if(e.name==='oo')fail('infinite limits');if(e.name!=='pi'){const f=fld(e.name);if(/operator|matrix|tensor/.test(f))fail('operators, matrices and tensors');if(f==='complex')fail('complex numbers');vars.set(e.name,dep(e.name).length);dep(e.name).forEach(d=>{if(!vars.has(d))vars.set(d,dep(d).length)})}}
  if(e.t==='fn'){if(e.user){if(e.d)fail('primes on functions (write the derivative as diff(f(x), x))');fns.set(e.name,e.a.length)}else if(!FN[e.name]&&e.name!=='abs')fail('the function '+e.name)}
  if(e.t==='int'&&e.a.length<4)fail('indefinite integrals');if(e.t==='der'&&(e.h||e.a[1].t!=='sym'))fail('derivatives at fixed variables or with respect to an expression');
  if(e.a)e.a.forEach(scan)};
 lines.forEach(l=>scan(l.e));(pad.defs||[]).forEach(d=>scan(d.e));
 const num=(n,d)=>d===1?(n<0?'('+n+')':''+n):'('+n+' / '+d+' : ℝ)';
 const T=e=>{switch(e.t){
  case'num':return num(e.n,e.d||1);
  case'sym':{if(e.name==='pi')return'Real.pi';const d=dep(e.name);return d.length?'('+ident(e.name)+' '+d.map(ident).join(' ')+')':ident(e.name)}
  case'par':return T(e.a[0]);
  case'add':return'('+e.a.map((x,i)=>{if(i&&x.t==='mul'&&x.a[0].t==='num'&&x.a[0].n<0){const r=A.negc?null:null;const c={t:'num',n:-x.a[0].n,d:x.a[0].d||1},rest=x.a.slice(1),pos=c.n===1&&c.d===1&&rest.length?(rest.length===1?rest[0]:{t:'mul',a:rest}):{t:'mul',a:[c,...rest]};return' - '+T(pos)}if(i&&x.t==='num'&&x.n<0)return' - '+num(-x.n,x.d||1);return(i?' + ':'')+T(x)}).join('')+')';
  case'mul':{if(e.a[0].t==='num'&&e.a[0].n===-1&&(e.a[0].d||1)===1&&e.a.length>1)return'(-'+T(e.a.length===2?e.a[1]:{t:'mul',a:e.a.slice(1)})+')';return'('+e.a.map(T).join(' * ')+')'}
  case'frac':return'('+T(e.a[0])+' / '+T(e.a[1])+')';
  case'pow':{const[b,x]=e.a;if(x.t==='num'){const d=x.d||1;if(d===1&&x.n>=0)return'('+T(b)+' ^ '+x.n+')';if(d===1)return'('+T(b)+' ^ ('+x.n+' : ℤ))';if(x.n===1&&d===2)return'(Real.sqrt '+T(b)+')';if(x.n===-1&&d===2)return'(1 / Real.sqrt '+T(b)+')'}return'('+T(b)+' ^ ('+T(x)+' : ℝ))'}
  case'fn':{if(e.user)return'('+ident(e.name)+' '+e.a.map(T).join(' ')+')';if(e.name==='abs')return'|'+T(e.a[0])+'|';return'('+FN[e.name]+' '+T(e.a[0])+')'}
  case'der':{const v=ident(e.a[1].name),b=e.a[0];if(b.t==='sym'&&dep(b.name).length===1&&dep(b.name)[0]===e.a[1].name)return'(deriv '+ident(b.name)+' '+v+')';return'(deriv (fun '+v+' => '+T(b)+') '+v+')'}
  case'int':return'(∫ '+ident(e.a[1].name)+' in ('+T(e.a[2])+')..('+T(e.a[3])+'), '+T(e.a[0])+')';
  case'eq':return T(e.a[0])+' = '+T(e.a[1]);
  default:fail('this kind of expression ('+e.t+')')}};
 const strip=s=>s[0]==='('&&s.endsWith(')')&&(()=>{let d=0;for(let i=0;i<s.length;i++){if(s[i]==='(')d++;else if(s[i]===')'){d--;if(d===0&&i<s.length-1)return false}}return true})()?s.slice(1,-1):s;
 const TT=e=>e.t==='eq'?strip(T(e.a[0]))+' = '+strip(T(e.a[1])):strip(T(e));
 /* conditions: every denominator factor is non-zero, every square-root argument non-negative (positive in a denominator) */
 const hyps=[],haves=[],seen=new Set(),positive=n=>fld(n)==='positive';let hn=0;
 const sqrtOf=new Set();lines.forEach(l=>A.any(l.e,x=>{if(x.t==='pow'&&x.a[1].t==='num'&&(x.a[1].d||1)===2)A.syms(x.a[0],sqrtOf);return false}));
 for(const[n]of vars)if(positive(n)&&!dep(n).length){hyps.push({n:'h'+ident(n)+'_pos',t:'0 < '+ident(n)});if(sqrtOf.has(n))haves.push('have h'+ident(n)+'_nn : 0 ≤ '+ident(n)+' := h'+ident(n)+'_pos.le')}
 const need=(kind,e)=>{const k=kind+A.key(e);if(seen.has(k))return;seen.add(k);const t=strip(T(e));
  if(kind==='ne'){if(e.t==='num')return;if(e.t==='sym'&&positive(e.name)&&!dep(e.name).length){haves.push('have h'+ident(e.name)+'_ne : '+t+' ≠ 0 := h'+ident(e.name)+'_pos.ne\'');return}hyps.push({n:'hne'+(++hn),t:t+' ≠ 0'})}
  else if(kind==='pos'){if(e.t==='sym'&&positive(e.name))return;const h='hpos'+(++hn);hyps.push({n:h,t:'0 < '+t});haves.push('have '+h+'_ne : Real.sqrt '+T(e)+' ≠ 0 := (Real.sqrt_pos.mpr '+h+').ne\'')}
  else{if(e.t==='sym'&&positive(e.name))return;if(seen.has('pos'+A.key(e)))return;hyps.push({n:'hnn'+(++hn),t:'0 ≤ '+t})}};
 const isSqrt=e=>e.t==='pow'&&e.a[1].t==='num'&&(e.a[1].d||1)===2;
 const den=e=>{const f=e.t==='mul'?e.a:e.t==='par'?[e.a[0]]:[e];for(const x of f){if(x.t==='par'||x.t==='mul')den(x);else if(x.t==='pow'&&x.a[1].t==='num'&&(x.a[1].d||1)===1)den(x.a[0]);else if(isSqrt(x))need('pos',x.a[0]);else if(x.t==='frac'){den(x.a[0]);den(x.a[1])}else need('ne',x)}};
 const walk=(e,bound)=>{if(e.t==='frac')den(e.a[1]);if(e.t==='pow'&&e.a[1].t==='num'&&e.a[1].n<0){if(isSqrt(e))need('pos',e.a[0]);else den(e.a[0])}else if(isSqrt(e))need('nn',e.a[0]);if(e.a)e.a.forEach(x=>walk(x,bound))};
 /* conditions inside a derivative or an integral involve the bound variable and cannot be stated outside it */
 const outer=e=>{if(e.t==='der'||e.t==='int')return;if(e.t==='frac')den(e.a[1]);if(e.t==='pow'&&e.a[1].t==='num'&&e.a[1].n<0){if(isSqrt(e))need('pos',e.a[0]);else den(e.a[0])}else if(isSqrt(e))need('nn',e.a[0]);if(e.a)e.a.forEach(outer)};
 lines.forEach(l=>outer(l.e));
 /* definitions */
 const substs=[],rels=[];(pad.defs||[]).forEach((d,i)=>{const e=d.e;if(e.t!=='eq')return;const h='hdef'+(i+1);
  if(e.a[0].t==='sym'&&!dep(e.a[0].name).length&&e.a[0].name!=='pi'&&!A.any(e.a[1],y=>y.t==='sym'&&y.name===e.a[0].name)&&!substs.some(s=>A.any(e.a[1],y=>y.t==='sym'&&y.name===s.v)))rels.push({h,t:TT(e)});else rels.push({h,t:TT(e)})});
 /* opaque parts: derivatives and integrals. A step that changes them is calculus, not algebra */
 const opq=e=>{const s=new Set();(function go(x){if(x.t==='der'||x.t==='int'){s.add(A.key(x));return}if(x.a)x.a.forEach(go)})(e);return[...s].sort().join('|')};
 const allEq=lines.every(l=>l.e.t==='eq'),noEq=lines.every(l=>l.e.t!=='eq');if(!allEq&&!noEq)throw new Error('The Lean export needs every line to be an expression, or every line to be an equation.');
 const relArgs=rels.map(r=>r.h).join(', '),/* an algebraic step that may also use the known relations */using='(first | pad_step | (simp only ['+rels.map(r=>r.h).join(', ')+'] <;> pad_step) | '+rels.map(r=>'(rw ['+r.h+'] <;> pad_step) | (rw [← '+r.h+'] <;> pad_step) | linear_combination '+r.h+' | linear_combination -'+r.h).join(' | ')+' | (field_simp <;> nlinarith ['+rels.map(r=>r.h).join(', ')+']))',why=l=>(l.why||'').replace(/\s+/g,' ').replace(/-\/|\/-/g,'');
 const out=[],tname=('derivation_'+String(pad.name||'pad').toLowerCase().replace(/[^a-z0-9]+/g,'_').replace(/^_+|_+$/g,'')).slice(0,60)||'derivation';
 let sorries=0;const calc=(a,b,l)=>{if(opq(a)!==opq(b)||l.bad){sorries++;return'sorry'}return rels.length?using:'pad_step'};
 const sig=[];const vs=[...vars].filter(([n,k])=>!k).map(([n])=>ident(n)),fv=[...vars].filter(([n,k])=>k);
 if(vs.length)sig.push('('+vs.join(' ')+' : ℝ)');for(const[n,k]of fv)sig.push('('+ident(n)+' : '+'ℝ → '.repeat(k)+'ℝ)');for(const[n,k]of fns)sig.push('('+ident(n)+' : '+'ℝ → '.repeat(k)+'ℝ)');
 for(const s of substs)sig.push('('+s.h+' : '+s.t+')');for(const r of rels)sig.push('('+r.h+' : '+r.t+')');for(const h of hyps)sig.push('('+h.n+' : '+h.t+')');
 const pre=[...substs.slice().reverse().map(s=>'subst '+s.h),...haves];
 out.push('/-','Exported from the derivation pad: '+String(pad.name||'').replace(/-\//g,''),'','Each step of the derivation is one line of the proof, with the rule that was used as a comment.','Lean checks the proof: a step it does not accept is reported at that line.'+(sorries?'':''),'-/','import Mathlib','',
  '/-- One algebraic step: the two sides are equal as expressions in a field. -/','macro "pad_step" : tactic => `(tactic| first',
  '  | rfl','  | ring1','  | (field_simp <;> ring1)','  | (simp only [Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_zero, Real.sq_sqrt, Real.sqrt_sq, Real.mul_self_sqrt, *] <;> ring1)','  | (field_simp <;> ring_nf <;> simp [Real.sq_sqrt, Real.mul_self_sqrt, *] <;> ring1)','  | (simp [*] <;> ring1)','  | (simp [Real.mul_self_sqrt, Real.sq_sqrt, Real.sqrt_mul_self, *])','  | (field_simp <;> simp [Real.mul_self_sqrt, Real.sq_sqrt, *] <;> ring1))','',
  );
 if(allEq){/* each step: the difference of the two sides is a multiple of the previous difference */
  const D=e=>({t:'add',a:[e.a[0],{t:'mul',a:[{t:'num',n:-1,d:1},e.a[1]]}]}),sub=e=>'('+strip(T(e.a[0]))+') - ('+strip(T(e.a[1]))+')';
  const mult=(p,q)=>{const cands=[{c:'1',e:null},{c:'-1',e:{t:'num',n:-1,d:1}}],ks=new Set();const add=x=>{const k=A.key(x);if(ks.has(k)||x.t==='num'||x.t==='eq')return;ks.add(k);if(cands.length>80)return;const t=T(x);cands.push({c:t,e:x},{c:'(-'+t+')',e:{t:'mul',a:[{t:'num',n:-1,d:1},x]}},{c:'(1 / '+t+')',e:{t:'frac',a:[{t:'num',n:1,d:1},x]}},{c:'(-(1 / '+t+'))',e:{t:'frac',a:[{t:'num',n:-1,d:1},x]}})};
   (function go(x){if(x.a)x.a.forEach(go);add(x)})(p);(function go(x){if(x.a)x.a.forEach(go);add(x)})(q);
   for(const k of cands){const rhs=k.e?{t:'mul',a:[k.e,D(p)]}:D(p);let v;try{v=A.spotCheck(D(q),rhs,C).v}catch{v='unknown'}if(v==='same')return k.c}return null};
  out.push('theorem '+tname+' '+sig.join(' ')+(sig.length?'\n    ':'')+'(h0 : '+TT(lines[0].e)+') :\n    '+TT(lines.at(-1).e)+' := by');pre.forEach(p=>out.push('  '+p));
  for(let i=1;i<lines.length;i++){const p=lines[i-1].e,q=lines[i].e,l=lines[i];out.push('  -- '+i+'. '+why(l));
   if(opq(p)!==opq(q)||l.bad){sorries++;out.push('  have h'+i+' : '+TT(q)+' := by','    sorry');continue}
   const c=mult(p,q);if(c===null){out.push('  have h'+i+' : '+TT(q)+' := by','    first','      | (rw [h'+(i-1)+'])','      | (simp only [h'+(i-1)+(rels.length?', '+relArgs:'')+'] <;> pad_step)','      | linear_combination h'+(i-1)+(rels.length?'\n      | linear_combination h'+(i-1)+' + '+rels.map(r=>r.h).join(' + '):'')+'\n      | (field_simp at h'+(i-1)+' ⊢ <;> nlinarith [h'+(i-1)+'])');continue}
   if(c==='1'){out.push('  have h'+i+' : '+TT(q)+' := by','    linear_combination h'+(i-1));continue}
   out.push('  have h'+i+' : '+TT(q)+' := by','    have key : '+sub(q)+' = '+c+' * ('+sub(p)+') := by '+(rels.length?using:'pad_step'),'    linear_combination key + '+c+' * h'+(i-1))}
  out.push('  exact h'+(lines.length-1))}
 else{out.push('theorem '+tname+' '+sig.join(' ')+(sig.length?' :\n    ':': ')+TT(lines[0].e)+' = '+TT(lines.at(-1).e)+' := by');pre.forEach(p=>out.push('  '+p));
  if(lines.length===1)out.push('  rfl');else{out.push('  calc '+TT(lines[0].e));for(let i=1;i<lines.length;i++)out.push('      -- '+i+'. '+why(lines[i]),'    _ = '+TT(lines[i].e)+' := by '+calc(lines[i-1].e,lines[i].e,lines[i]))}}
 const note=sorries?'\n\n'+sorries+' step'+(sorries>1?'s are':' is')+' left as `sorry`: '+(lines.some(l=>l.bad)?'a hand-written line that does not agree with the one before, or ':'')+'a calculus rule, which needs differentiability or\nintegrability assumptions that the pad does not track. State them as hypotheses and replace the `sorry`.':'';
 out[4]=out[4]+note;return{src:out.join('\n')+'\n',sorries,name:tname}};
})();
