/* Lean 4 export for the derivation pad: A.toLean(pad) writes a derivation as a theorem for Lean 4 with Mathlib.
   pad = {name, assume, defs:[{e}], lines:[{e, why, cond}]}.

   - A derivation of expressions  e0 = e1 = ... = en  becomes   theorem T (...) : e0 = en   proved by a `calc` with one
     line per step. A derivation of equations becomes   theorem T (...) (h0 : first equation) : last equation   with one
     `have` per step.
   - Numbers: a symbol is a real number unless it is declared complex; a symbol that depends on others is a function of
     them; "positive" becomes a hypothesis. If the imaginary unit or a complex symbol occurs, the derivation is stated
     over the complex numbers and the real symbols are cast into them.
   - Operators (operator, matrix, hermitian, unitary, diagonal symbols) are elements of an arbitrary ring R that is an
     algebra over the numbers: products keep their order, a number times an operator is a scalar multiple, a number
     standing alone is that multiple of 1, and [A, B] is written out as A * B - B * A. A known commutator such as
     [x, p] = I*hbar is a hypothesis and is used to reorder products.
   - Finite sums become sums over an interval of the integers; their limits and index are integers.
   - Definitions and known relations are hypotheses. Every factor that stands in a denominator gets a hypothesis that it
     is not zero, and every square root one that its argument is not negative: the conditions the steps rely on.
   - Each step is closed by a short tactic script. A step that uses calculus or a summation rule (the set of
     derivatives, integrals or sums in the line changes) is left as `sorry` with the rule named, because it needs
     differentiability, integrability or index assumptions that the pad does not track.
   The export is a statement together with a proof attempt: only Lean can say whether the proof is accepted.
   Not covered (reported by name): index notation, explicit matrices, limits, infinite sums, indefinite and improper
   integrals, Fourier transforms, functional derivatives, functions of operators, adjoints and inverses. */
(function(){const A=globalThis.ALG;
const GREEK={alpha:'α',beta:'β',gamma:'γ',delta:'δ',epsilon:'ε',varepsilon:'ε',zeta:'ζ',eta:'η',theta:'θ',vartheta:'ϑ',iota:'ι',kappa:'κ',lambda:'lam',mu:'μ',nu:'ν',xi:'ξ',rho:'ρ',sigma:'σ',tau:'τ',upsilon:'υ',phi:'φ',varphi:'ϕ',chi:'χ',psi:'ψ',omega:'ω',
 Gamma:'Γ',Delta:'Δ',Theta:'Θ',Lambda:'Λ',Xi:'Ξ',Pi:'Pi_',Sigma:'Sigma_',Upsilon:'Υ',Phi:'Φ',Psi:'Ψ',Omega:'Ω',hbar:'ℏ',ell:'ℓ'};
const RESERVED=new Set('at by do else end from fun have if in let open show then with where calc match theorem lemma def example variable namespace section import Type Sort Prop set_option instance class structure deriving mutual private protected universe using suffices obtain exists forall R'.split(' '));
const RFN={sin:'Real.sin',cos:'Real.cos',tan:'Real.tan',sinh:'Real.sinh',cosh:'Real.cosh',tanh:'Real.tanh',exp:'Real.exp',log:'Real.log',asin:'Real.arcsin',acos:'Real.arccos',atan:'Real.arctan'};
const CFN={sin:'Complex.sin',cos:'Complex.cos',tan:'Complex.tan',sinh:'Complex.sinh',cosh:'Complex.cosh',tanh:'Complex.tanh',exp:'Complex.exp',log:'Complex.log'};
const NOT={idx:'index notation',mat:'a matrix written out',lim:'a limit',fder:'a functional derivative'};
const OPL='mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_one, one_mul, neg_mul, mul_neg, smul_neg, neg_smul, pow_succ, pow_zero';
const ident=n=>{const parts=n.replace(/~(\w+)/g,'_$1').split('_'),h=GREEK[parts[0]]||parts[0];let s=[h,...parts.slice(1).map(p=>GREEK[p]&&GREEK[p].length===1?GREEK[p]:p)].join('_').replace(/[^\p{L}\p{N}_]/gu,'_');if(/^[0-9]/.test(s))s='x'+s;if(RESERVED.has(s))s+='_';return s};
const fail=m=>{throw new Error('The Lean export does not cover '+m+' yet.')};
/* drop one pair of outer brackets, unless they hold a type ascription such as (a : ℂ) */
const strip=s=>s[0]==='('&&s.endsWith(')')&&(()=>{let d=0;for(let i=0;i<s.length;i++){if(s[i]==='(')d++;else if(s[i]===')'){d--;if(d===0&&i<s.length-1)return false}else if(d===1&&s[i]===':'&&s[i-1]===' '&&s[i+1]===' ')return false}return true})()?s.slice(1,-1):s;
const NUM=(n,d=1)=>({t:'num',n,d}),MUL=a=>a.length===1?a[0]:{t:'mul',a};

A.toLean=function(pad){const assume=pad.assume||{},lines=pad.lines||[],defs=(pad.defs||[]).filter(d=>d.e&&d.e.t==='eq');if(lines.length<1)throw new Error('There is nothing to export yet.');
 const C={assume,dim:pad.dim||3},fld=n=>(assume[n]||{}).field||'real',dep=n=>(assume[n]||{}).dep||[],isOp=e=>A.isOp(e,C);
 /* ---- what occurs: kinds of symbol, complex numbers, operators ---- */
 const vars=new Map(),fns=new Map(),ints=new Set();let complex=false,ops=false;
 const names=(e,s)=>{if(e.t==='sym')s.add(e.name);if(e.a)e.a.forEach(x=>names(x,s))};
 const scan=e=>{if(NOT[e.t])fail(NOT[e.t]);
  if(e.t==='sym'){const n=e.name;if(n==='oo')fail('infinite limits');if(n==='I')complex=true;else if(n!=='pi'){const f=fld(n);if(f==='tensor')fail('tensors');
    if(A.OPF.has(f)){if(dep(n).length)fail('operators that depend on a variable');ops=true;vars.set(n,'op')}else{if(f==='complex')complex=true;vars.set(n,f==='complex'?'complex':'real');dep(n).forEach(d=>{if(!vars.has(d))vars.set(d,'real')})}}}
  if(e.t==='comm')ops=true;
  if(e.t==='fn'){if(e.user){if(e.d)fail('primes on functions (write the derivative as diff(f(x), x))');fns.set(e.name,e.a.length)}else if(e.name==='conj')complex=true;else if(!RFN[e.name]&&e.name!=='abs')fail('the function '+e.name)}
  if(e.t==='int'&&e.a.length<4)fail('indefinite integrals');if(e.t==='der'&&(e.h||e.a[1].t!=='sym'))fail('derivatives at fixed variables or with respect to an expression');
  if(e.t==='sum'){if(e.a.length<4||e.a[1].t!=='sym')fail('sums without limits');ints.add(e.a[1].name);names(e.a[2],ints);names(e.a[3],ints)}
  if(e.a)e.a.forEach(scan)};
 lines.forEach(l=>scan(l.e));defs.forEach(d=>scan(d.e));ints.delete('oo');for(const n of ints)vars.set(n,'int');
 const sm=complex?'C':'R',KT=complex?'ℂ':'ℝ',kind=n=>vars.get(n);
 const hasC=e=>A.any(e,x=>(x.t==='sym'&&(x.name==='I'||kind(x.name)==='complex'))||(x.t==='fn'&&x.name==='conj'));
 const isInt=e=>e.t==='num'?(e.d||1)===1:e.t==='sym'?kind(e.name)==='int':e.t==='par'||e.t==='add'||e.t==='mul'?e.a.every(isInt):e.t==='pow'?isInt(e.a[0])&&e.a[1].t==='num'&&(e.a[1].d||1)===1&&e.a[1].n>=0:false;
 const real=m=>fail(m||'a complex quantity where a real one is needed'),cast=(s,ty)=>ty==='C'?'('+s+' : ℂ)':s;
 /* ---- expressions. ty: 'R' real, 'C' complex, 'Z' integer, 'O' operator ---- */
 const T=(e,ty)=>{if(ty==='O'&&!isOp(e))return'(('+strip(T(e,sm))+' : '+KT+') • (1 : R))';
  switch(e.t){
  case'num':{const n=e.n,d=e.d||1;if(d===1)return n<0?'('+n+')':''+n;if(ty==='Z')fail('sum limits that are not whole numbers');return'('+n+' / '+d+' : '+(ty==='C'?'ℂ':'ℝ')+')'}
  case'sym':{const n=e.name;if(ty==='Z'&&kind(n)!=='int')fail('sum limits that are not whole numbers');
   if(n==='pi')return ty==='C'?'(Real.pi : ℂ)':'Real.pi';if(n==='I')return ty==='C'?'Complex.I':real();
   const k=kind(n),d=dep(n),b=d.length?'('+ident(n)+' '+d.map(ident).join(' ')+')':ident(n);
   if(k==='op')return ty==='O'?b:fail('an operator where a number is needed');if(k==='int')return ty==='Z'?b:'('+b+' : '+(ty==='C'?'ℂ':'ℝ')+')';
   if(k==='complex')return ty==='C'?b:real();return cast(b,ty)}
  case'par':return T(e.a[0],ty);
  case'add':return'('+e.a.map((x,i)=>{if(i&&x.t==='mul'&&x.a[0].t==='num'&&x.a[0].n<0){const c=NUM(-x.a[0].n,x.a[0].d||1),rest=x.a.slice(1),pos=c.n===1&&c.d===1&&rest.length?MUL(rest):{t:'mul',a:[c,...rest]};return' - '+T(pos,ty)}if(i&&x.t==='num'&&x.n<0)return' - '+T(NUM(-x.n,x.d||1),ty);return(i?' + ':'')+T(x,ty)}).join('')+')';
  case'mul':{if(e.a[0].t==='num'&&e.a[0].n===-1&&(e.a[0].d||1)===1&&e.a.length>1)return'(-'+T(MUL(e.a.slice(1)),ty)+')';
   if(ty==='O'){const s=e.a.filter(x=>!isOp(x)),o=e.a.filter(isOp),os=o.length>1?'('+o.map(x=>T(x,'O')).join(' * ')+')':T(o[0],'O');return s.length?'(('+strip(T(MUL(s),sm))+' : '+KT+') • '+os+')':os}
   return'('+e.a.map(x=>T(x,ty)).join(' * ')+')'}
  case'frac':{if(ty==='Z')fail('sum limits that are not whole numbers');if(ty==='O'){if(isOp(e.a[1]))fail('division by an operator');return'((1 / '+T(e.a[1],sm)+' : '+KT+') • '+T(e.a[0],'O')+')'}return'('+T(e.a[0],ty)+' / '+T(e.a[1],ty)+')'}
  case'pow':{const[b,x]=e.a,nat=x.t==='num'&&(x.d||1)===1&&x.n>=0;
   if(ty==='O'||ty==='Z'){if(!nat)fail(ty==='O'?'this power of an operator':'sum limits that are not whole numbers');return'('+T(b,ty)+' ^ '+x.n+')'}
   if(nat)return'('+T(b,ty)+' ^ '+x.n+')';if(x.t==='num'&&(x.d||1)===1)return'('+T(b,ty)+' ^ ('+x.n+' : ℤ))';
   if(x.t==='num'&&x.d===2&&(x.n===1||x.n===-1)){if(ty==='C'&&hasC(b))fail('square roots of complex quantities');const r='Real.sqrt '+T(b,'R'),s=ty==='C'?'(('+r+' : ℝ) : ℂ)':'('+r+')';return x.n===1?s:'(1 / '+s+')'}
   if(x.t!=='num'&&isInt(x))return'('+T(b,ty)+' ^ ('+strip(T(x,'Z'))+' : ℤ))';
   if(ty==='C'&&!hasC(b)&&!hasC(x))return'((('+T(b,'R')+' ^ ('+strip(T(x,'R'))+' : ℝ)) : ℝ) : ℂ)';
   return'('+T(b,ty)+' ^ ('+strip(T(x,ty))+' : '+(ty==='C'?'ℂ':'ℝ')+'))'}
  case'fn':{if(ty==='O')fail('functions of operators, adjoints and inverses');if(ty==='Z')fail('sum limits that are not whole numbers');const x=e.a[0];
   if(e.user)return cast('('+ident(e.name)+' '+e.a.map(y=>T(y,'R')).join(' ')+')',ty);
   if(e.name==='abs'){if(ty==='C'&&hasC(x))fail('the modulus of a complex quantity');return ty==='C'?'((|'+strip(T(x,'R'))+'| : ℝ) : ℂ)':'|'+strip(T(x,'R'))+'|'}
   if(e.name==='conj')return ty==='C'?'((starRingEnd ℂ) '+T(x,'C')+')':T(x,'R');
   if(ty==='C'){if(CFN[e.name])return'('+CFN[e.name]+' '+T(x,'C')+')';if(hasC(x))fail('the function '+e.name+' of a complex quantity');return'(('+RFN[e.name]+' '+T(x,'R')+' : ℝ) : ℂ)'}
   return'('+RFN[e.name]+' '+T(x,'R')+')'}
  case'der':{if(ty==='O'||ty==='Z')fail('derivatives of operators');const v=ident(e.a[1].name),b=e.a[0];
   if(b.t==='sym'&&dep(b.name).length===1&&dep(b.name)[0]===e.a[1].name)return kind(b.name)==='complex'?'(deriv '+ident(b.name)+' '+v+')':cast('(deriv '+ident(b.name)+' '+v+')',ty);
   return'(deriv (fun '+v+' => '+strip(T(b,ty))+') '+v+')'}
  case'int':if(ty==='O'||ty==='Z')fail('integrals of operators');return'(∫ '+ident(e.a[1].name)+' in ('+strip(T(e.a[2],'R'))+')..('+strip(T(e.a[3],'R'))+'), '+T(e.a[0],ty)+')';
  case'sum':if(ty==='Z')fail('sum limits that are not whole numbers');return'(∑ '+ident(e.a[1].name)+' ∈ Finset.Icc ('+strip(T(e.a[2],'Z'))+' : ℤ) ('+strip(T(e.a[3],'Z'))+' : ℤ), '+T(e.a[0],ty)+')';
  case'eq':return T(e.a[0],ty)+' = '+T(e.a[1],ty);
  case'comm':if(ty!=='O')fail('a commutator of numbers');return'('+T(e.a[0],'O')+' * '+T(e.a[1],'O')+' - '+T(e.a[1],'O')+' * '+T(e.a[0],'O')+')';
  default:fail('this kind of expression ('+e.t+')')}};
 const LT=ops?'O':sm,tyOf=e=>ops&&isOp(e)?'O':sm,TT=(e,ty)=>e.t==='eq'?strip(T(e.a[0],ty))+' = '+strip(T(e.a[1],ty)):strip(T(e,ty));
 /* ---- conditions: every denominator factor is non-zero, every square-root argument non-negative (positive in a denominator) ---- */
 const hyps=[],haves=[],seen=new Set(),positive=n=>fld(n)==='positive';let hn=0;
 const isSqrt=e=>e.t==='pow'&&e.a[1].t==='num'&&(e.a[1].d||1)===2,sqrtOf=new Set();lines.forEach(l=>A.any(l.e,x=>{if(isSqrt(x))names(x.a[0],sqrtOf);return false}));
 for(const[n,k]of vars)if(k==='real'&&positive(n)&&!dep(n).length){hyps.push({n:'h'+ident(n)+'_pos',t:'0 < '+ident(n)});if(sqrtOf.has(n))haves.push('have h'+ident(n)+'_nn : 0 ≤ '+ident(n)+' := h'+ident(n)+'_pos.le')}
 const need=(kd,e)=>{const k=kd+A.key(e);if(seen.has(k))return;seen.add(k);const psym=e.t==='sym'&&positive(e.name)&&!dep(e.name).length;
  if(kd==='ne'){if(e.t==='num'||(e.t==='sym'&&(e.name==='I'||e.name==='pi')))return;const t=T(e,sm);if(psym){haves.push('have h'+ident(e.name)+'_ne : '+t+' ≠ 0 := '+(complex?'by exact_mod_cast ':'')+'h'+ident(e.name)+'_pos.ne\'');return}hyps.push({n:'hne'+(++hn),t:t+' ≠ 0'})}
  else if(kd==='pos'){if(psym)return;const h='hpos'+(++hn),r=T(e,'R');hyps.push({n:h,t:'0 < '+strip(r)});haves.push('have '+h+'_ne : '+(complex?'((Real.sqrt '+r+' : ℝ) : ℂ)':'Real.sqrt '+r)+' ≠ 0 := '+(complex?'by exact_mod_cast ':'')+'(Real.sqrt_pos.mpr '+h+').ne\'')}
  else{if(psym||seen.has('pos'+A.key(e)))return;hyps.push({n:'hnn'+(++hn),t:'0 ≤ '+strip(T(e,'R'))})}};
 const den=e=>{const f=e.t==='mul'?e.a:e.t==='par'?[e.a[0]]:[e];for(const x of f){if(x.t==='par'||x.t==='mul')den(x);else if(x.t==='pow'&&x.a[1].t==='num'&&(x.a[1].d||1)===1)den(x.a[0]);else if(isSqrt(x))need('pos',x.a[0]);else if(x.t==='frac'){den(x.a[0]);den(x.a[1])}else need('ne',x)}};
 /* conditions inside a derivative, an integral or a sum involve the bound variable and cannot be stated outside it */
 const outer=e=>{if(e.t==='der'||e.t==='int'||e.t==='sum')return;if(e.t==='frac')den(e.a[1]);if(e.t==='pow'&&e.a[1].t==='num'&&e.a[1].n<0){if(isSqrt(e))need('pos',e.a[0]);else den(e.a[0])}else if(isSqrt(e))need('nn',e.a[0]);if(e.a)e.a.forEach(outer)};
 lines.forEach(l=>outer(l.e));
 /* ---- definitions and known relations: hypotheses. A known commutator [X, Y] = Z also gives the two reordering rules ---- */
 const rels=[],oprw=[];defs.forEach((d,i)=>{const e=d.e,h='hdef'+(i+1),ty=tyOf(e);rels.push({h,t:TT(e,ty),ty});
  if(ty!=='O')return;const c=e.a[0];
  if(c.t==='comm'&&c.a.every(x=>x.t==='sym'&&kind(x.name)==='op')){const X=ident(c.a[0].name),Y=ident(c.a[1].name),Z=T(e.a[1],'O');
   haves.push('have '+h+'_a : '+X+' * '+Y+' = '+Y+' * '+X+' + '+Z+' := by rw [← '+h+']; abel','have '+h+'_b : ∀ r : R, '+X+' * ('+Y+' * r) = '+Y+' * ('+X+' * r) + '+Z+' * r := by\n    intro r; rw [← mul_assoc, '+h+'_a, add_mul, mul_assoc]');oprw.push(h+'_a',h+'_b')}
  else if(c.t==='sym')oprw.push(h)});
 /* ---- opaque parts: derivatives, integrals and sums. A step that changes them is calculus, not algebra ---- */
 const opq=e=>{const s=new Set();(function go(x){if(x.t==='der'||x.t==='int'||x.t==='sum'){s.add(A.key(x));return}if(x.a)x.a.forEach(go)})(e);return[...s].sort().join('|')};
 const allEq=lines.every(l=>l.e.t==='eq'),noEq=lines.every(l=>l.e.t!=='eq');if(!allEq&&!noEq)throw new Error('The Lean export needs every line to be an expression, or every line to be an equation.');
 /* ---- the tactic for one algebraic step ---- */
 const srel=rels.filter(r=>r.ty!=='O').map(r=>r.h),
  sstep=srel.length?'(first\n  | pad_step\n  | (simp only ['+srel.join(', ')+'] <;> pad_step) | '+srel.map(h=>'(rw ['+h+'] <;> pad_step) | (rw [← '+h+'] <;> pad_step) | linear_combination '+h+' | linear_combination -'+h).join(' | ')+' | (field_simp <;> nlinarith ['+srel.join(', ')+']))':'pad_step',
  ostep=oprw.length||srel.length?'(first\n  | pad_op\n  | ((pad_expand <;> simp only ['+[OPL,...oprw,...srel].join(', ')+'] <;> first | module | (match_scalars <;> pad_step)); done))':'pad_op',
  known=ops?oprw.length+srel.length>0:srel.length>0,step=known?'pad_known':ops?'pad_op':'pad_step',why=l=>(l.why||'').replace(/\s+/g,' ').replace(/-\/|\/-/g,'');
 const out=[],tname=('derivation_'+String(pad.name||'pad').toLowerCase().replace(/[^a-z0-9]+/g,'_').replace(/^_+|_+$/g,'')).slice(0,60)||'derivation';
 let sorries=0;const hard=(a,b,l)=>opq(a)!==opq(b)||l.bad;
 /* ---- signature ---- */
 const sig=[],grp=(k,ty)=>{const v=[...vars].filter(([n,kk])=>kk===k&&!dep(n).length).map(([n])=>ident(n));if(v.length)sig.push('('+v.join(' ')+' : '+ty+')')};
 if(ops)sig.push('{R : Type*} [Ring R] [Algebra '+KT+' R]');grp('op','R');grp('real','ℝ');grp('complex','ℂ');grp('int','ℤ');
 for(const[n,k]of vars)if(dep(n).length)sig.push('('+ident(n)+' : '+'ℝ → '.repeat(dep(n).length)+(k==='complex'?'ℂ':'ℝ')+')');for(const[n,k]of fns)sig.push('('+ident(n)+' : '+'ℝ → '.repeat(k)+'ℝ)');
 for(const r of rels)sig.push('('+r.h+' : '+r.t+')');for(const h of hyps)sig.push('('+h.n+' : '+h.t+')');
 /* ---- preamble ---- */
 const alts=['rfl','ring1','field_simp <;> ring1','simp only [Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_zero, Real.sq_sqrt, Real.sqrt_sq, Real.mul_self_sqrt, *] <;> ring1','field_simp <;> ring_nf <;> simp [Real.sq_sqrt, Real.mul_self_sqrt, *] <;> ring1','simp [*] <;> ring1','simp [Real.mul_self_sqrt, Real.sq_sqrt, Real.sqrt_mul_self, *]','field_simp <;> simp [Real.mul_self_sqrt, Real.sq_sqrt, *] <;> ring1'];
 if(complex)alts.push('ring_nf <;> simp only [Complex.I_sq, pad_I_cube, pad_I_fourth] <;> ring1','field_simp <;> ring_nf <;> simp only [Complex.I_sq, pad_I_cube, pad_I_fourth] <;> ring1','simp only [← Complex.exp_add] <;> ring_nf <;> simp',
  'simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj] <;> ring_nf <;> simp only [Complex.I_sq, pad_I_cube, pad_I_fourth] <;> ring1','push_cast <;> ring_nf <;> simp [Complex.I_sq, pad_I_cube, pad_I_fourth]','apply Complex.ext <;> simp [pow_two, pow_succ] <;> ring1');
 out.push('/-','Exported from the derivation pad: '+String(pad.name||'').replace(/-\//g,''),'','Each step of the derivation is one line of the proof, with the rule that was used as a comment.','Lean checks the proof: a step it does not accept is reported at that line.','-/','import Mathlib','',
  'set_option linter.unusedSimpArgs false','set_option linter.unusedTactic false','set_option linter.unreachableTactic false','');
 if(complex)out.push('theorem pad_I_cube : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring','theorem pad_I_fourth : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num','');
 out.push('/-- One algebraic step: the two sides are equal as expressions in a field. -/','macro "pad_step" : tactic => `(tactic| first',...alts.map(a=>'  | ('+a+'; done)'),'  )','');
 if(ops)out.push('/-- Multiply out products of operators and collect the numbers in front. -/','macro "pad_expand" : tactic => `(tactic| try simp only ['+OPL+'])','',
  '/-- One algebraic step with operators: products keep their order, numbers move freely. -/','macro "pad_op" : tactic => `(tactic| first','  | rfl','  | (noncomm_ring; done)','  | (module; done)','  | ((match_scalars <;> pad_step); done)',
  '  | ((pad_expand <;> module); done)','  | ((pad_expand <;> match_scalars <;> pad_step); done)','  | ((pad_expand <;> noncomm_ring); done)','  | ((pad_expand <;> abel); done))','');
 if(known)out.push('set_option hygiene false in','/-- One algebraic step that may also use the known relations (the hypotheses hdef…). -/','macro "pad_known" : tactic => `(tactic| '+(ops?ostep:sstep)+')','');
 const head=allEq?'(h0 : '+TT(lines[0].e,LT)+') :\n    '+TT(lines.at(-1).e,LT):TT(lines[0].e,LT)+' = '+TT(lines.at(-1).e,LT);
 out.push('theorem '+tname+' '+sig.join(' ')+(allEq?(sig.length?'\n    ':''):(sig.length?' :\n    ':': '))+head+' := by');haves.forEach(p=>out.push('  '+p));
 if(allEq){/* each step: the difference of the two sides is a multiple of the previous difference */
  const D=e=>({t:'add',a:[e.a[0],{t:'mul',a:[NUM(-1),e.a[1]]}]}),sub=e=>'('+strip(T(e.a[0],LT))+') - ('+strip(T(e.a[1],LT))+')';
  /* numerical value of an operator line: every operator a random complex 2x2 matrix, every number a multiple of 1 */
  const opSame=(q,rhs)=>{try{for(let t=0;t<3;t++){const env={},rnd=()=>Math.random()*2-1,sc=(r,i=0)=>[[r,i],[0,0],[0,0],[r,i]],cm=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]],ca=(x,y)=>[x[0]+y[0],x[1]+y[1]];
     const mm=(x,y)=>[ca(cm(x[0],y[0]),cm(x[1],y[2])),ca(cm(x[0],y[1]),cm(x[1],y[3])),ca(cm(x[2],y[0]),cm(x[3],y[2])),ca(cm(x[2],y[1]),cm(x[3],y[3]))],ma=(x,y)=>x.map((v,i)=>ca(v,y[i]));
     const ev=e=>{switch(e.t){case'num':return sc(e.n/(e.d||1));case'par':return ev(e.a[0]);case'add':return e.a.map(ev).reduce(ma);case'mul':return e.a.map(ev).reduce(mm);
       case'sym':return e.name==='I'?sc(0,1):e.name==='pi'?sc(Math.PI):env[e.name]||(env[e.name]=kind(e.name)==='op'?[0,0,0,0].map(()=>[rnd(),rnd()]):sc(rnd()+1.7));
       case'comm':{const x=ev(e.a[0]),y=ev(e.a[1]);return ma(mm(x,y),mm(sc(-1),mm(y,x)))}
       case'frac':{const d=ev(e.a[1]);if(isOp(e.a[1]))throw 0;const m=d[0][0]*d[0][0]+d[0][1]*d[0][1];return mm(sc(d[0][0]/m,-d[0][1]/m),ev(e.a[0]))}
       case'pow':{const x=e.a[1];if(x.t!=='num'||(x.d||1)!==1||x.n<0)throw 0;let r=sc(1);const b=ev(e.a[0]);for(let k=0;k<x.n;k++)r=mm(r,b);return r}
       default:throw 0}};
     const a=ev(q),b=ev(rhs);let m=0,dd=0;a.forEach((v,i)=>{m=Math.max(m,Math.abs(v[0]),Math.abs(v[1]));dd=Math.max(dd,Math.abs(v[0]-b[i][0]),Math.abs(v[1]-b[i][1]))});if(!(dd<=1e-9*(1+m)))return false}return true}catch(x){return null}};
  const same=(q,rhs)=>{if(ops)return opSame(q,rhs)===true;try{return A.spotCheck(q,rhs,C).v==='same'}catch(x){return false}};
  const mult=(p,q)=>{const cands=[{c:'1',e:null},{c:'-1',e:NUM(-1)}],ks=new Set();const add=x=>{const k=A.key(x);if(ks.has(k)||x.t==='num'||x.t==='eq'||(ops&&isOp(x)))return;ks.add(k);if(cands.length>80)return;let t;try{t=T(x,sm)}catch(err){return}
     cands.push({c:t,e:x},{c:'(-'+t+')',e:{t:'mul',a:[NUM(-1),x]}},{c:'(1 / '+t+')',e:{t:'frac',a:[NUM(1),x]}},{c:'(-(1 / '+t+'))',e:{t:'frac',a:[NUM(-1),x]}})};
   (function go(x){if(x.a)x.a.forEach(go);add(x)})(p);(function go(x){if(x.a)x.a.forEach(go);add(x)})(q);
   for(const k of cands)if(same(D(q),k.e?{t:'mul',a:[k.e,D(p)]}:D(p)))return k.c;return null};
  const okey=(i,p,q,c)=>'(have key : '+sub(q)+' = (('+c+' : '+KT+') • ('+sub(p)+')) := by '+step+'\n         exact sub_eq_zero.mp (key.trans (by rw [sub_eq_zero.mpr h'+(i-1)+', smul_zero])))';
  for(let i=1;i<lines.length;i++){const p=lines[i-1].e,q=lines[i].e,l=lines[i],pv='h'+(i-1);out.push('  -- '+i+'. '+why(l),'  have h'+i+' : '+TT(q,LT)+' := by');
   if(hard(p,q,l)){sorries++;out.push('    sorry');continue}
   const c=mult(p,q);
   if(ops){out.push('    first',...(c?[c]:['1','-1']).map(k=>'      | '+okey(i,p,q,k)),'      | (rw ['+pv+'])','      | (rw [← '+pv+'])','      | (simp only ['+[pv,...oprw].join(', ')+'] <;> '+step+')');continue}
   if(c===null){out.push('    first','      | (rw ['+pv+'])','      | (simp only ['+[pv,...srel].join(', ')+'] <;> pad_step)','      | linear_combination '+pv+(srel.length?'\n      | linear_combination '+pv+' + '+srel.join(' + '):''),'      | (field_simp at '+pv+' ⊢ <;> nlinarith ['+pv+'])');continue}
   if(c==='1'&&!complex){out.push('    linear_combination '+pv);continue}
   out.push('    have key : '+sub(q)+' = '+c+' * ('+sub(p)+') := by '+step,'    linear_combination key + '+c+' * '+pv)}
  out.push('  exact h'+(lines.length-1))}
 else if(lines.length===1)out.push('  rfl');
 else{out.push('  calc '+TT(lines[0].e,LT));for(let i=1;i<lines.length;i++){const bad=hard(lines[i-1].e,lines[i].e,lines[i]);if(bad)sorries++;out.push('      -- '+i+'. '+why(lines[i]),'    _ = '+TT(lines[i].e,LT)+' := by '+(bad?'sorry':step))}}
 if(sorries)out[4]+='\n\n'+sorries+' step'+(sorries>1?'s are':' is')+' left as `sorry`: '+(lines.some(l=>l.bad)?'a hand-written line that does not agree with the one before, or ':'')+'a calculus or summation rule, which needs\ndifferentiability, integrability or index assumptions that the pad does not track. State them as hypotheses and\nreplace the `sorry`.';
 return{src:out.join('\n')+'\n',sorries,name:tname,over:ops?'operators':complex?'complex':'real'}};
})();
