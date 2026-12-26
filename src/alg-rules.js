/* Rule library and drag-and-drop semantics for the derivation pad.
   A rule looks at the selected sub-expression and proposes a replacement; nothing is applied unless the reader chooses it.
   A rule may return side conditions (cond: LaTeX strings) that the step relies on, e.g. a cancelled factor being non-zero. */
(function(G){'use strict';
const A=G.ALG,{N,S,X,mk,add,mul,pow,frac,eq,par,fn,neg,ZERO,ONE,HALF,I,OO,isNum,isInt,nadd,nmul,ninv,gcd,key,get,put,map,any,subs,facs,terms,negc,fld,isOp,commute,depends,positive,real,
 simp,simpRoot,ck,tidy,split,be,expand1,expandAll,diff,fprime,linear,antider,bad,taylor,indices,reidx,contract1,contractAll,epsEps}=A;
let C={assume:{}};
const T=e=>A.tex(e,C,true),ne0=e=>T(e)+'\\neq 0',gt0=e=>T(e)+'>0',txt=s=>'\\text{'+s+'}';
const s_=e=>simp(e,C),t_=e=>tidy(e,C),dep=(e,v)=>depends(e,v,C),op=e=>isOp(e,C),TWO=N(2),PI=S('pi');
const M=a=>a.length>1?mul(...a):a.length?a[0]:ONE,Sm=a=>a.length>1?add(...a):a.length?a[0]:ZERO;
const isFn=(e,n)=>e.t==='fn'&&e.name===n,sq=e=>pow(e,TWO),inv=x=>op(x)?fn('inv',x):frac(ONE,x);
const R=[],rule=(g,n,d,f,line)=>R.push({g,n,d,f,line});

/* ---------- helpers ---------- */
function commonFactor(e){const ts=e.a;let g=0,allInt=true;for(const t of ts){const c=split(t)[0];if(c.d!==1)allInt=false;g=gcd(g||c.n,c.n)}if(!allInt)g=1;if(ts.every(negc))g=-g;
 const com=[],seen=new Set();
 for(const f of facs(split(ts[0])[1])){if(f.t==='num'||op(f))continue;const[b,x]=be(f),kb=key(b);if(seen.has(kb))continue;seen.add(kb);let mn=x,ok=true;
  for(const t of ts.slice(1)){const h=facs(split(t)[1]).find(y=>!op(y)&&key(be(y)[0])===kb);if(!h){ok=false;break}const hx=be(h)[1];
   if(key(hx)===key(mn))continue;if(hx.t==='num'&&mn.t==='num'&&hx.n>0&&mn.n>0){if(hx.n*mn.d<mn.n*hx.d)mn=hx}else{ok=false;break}}
  if(ok&&!(mn.t==='num'&&mn.n<=0))com.push([b,mn])}
 const seqs=ts.map(t=>facs(split(t)[1]).filter(op));let L=0,Rr=0;const mnl=Math.min(...seqs.map(q=>q.length));
 while(L<mnl&&seqs.every(q=>key(q[L])===key(seqs[0][L])))L++;
 while(Rr<mnl-L&&seqs.every(q=>key(q[q.length-1-Rr])===key(seqs[0][seqs[0].length-1-Rr])))Rr++;
 if(g===1&&!com.length&&!L&&!Rr)return null;
 const rest=ts.map(t=>{const[c,r]=split(t);let fs=facs(r).slice(),nops=fs.filter(op).length,oi=0;
  fs=fs.filter(f=>{if(!op(f))return true;const k=oi++;return!(k<L||k>=nops-Rr)});
  for(const[b,mn]of com){const j=fs.findIndex(y=>!op(y)&&key(be(y)[0])===key(b));const x=t_(add(be(fs[j])[1],neg(mn)));fs[j]=b===A.EXPB?fn('exp',x):pow(b,x)}
  return s_(mul(N(c.n,c.d*g),...fs))});
 const out=[];if(g!==1)out.push(N(g));for(const[b,mn]of com)out.push(b===A.EXPB?fn('exp',mn):s_(pow(b,mn)));
 return{left:out.concat(seqs[0].slice(0,L)),right:Rr?seqs[0].slice(-Rr):[],rest:Sm(rest)}}
const cfNode=cf=>mul(...cf.left,cf.rest,...cf.right);
function factorOut(e,f,side){const cond=[],rest=[];
 for(const t of terms(e)){let[c,r]=split(t),fs=facs(r).filter(x=>!isNum(x,1)).slice();const dv=[];
  for(const ff of facs(f)){if(ff.t==='num'){c=nmul(c,ninv(ff));continue}const[b,x]=be(ff),kb=key(b);
   if(op(ff)){const ops=fs.map((y,j)=>op(y)?j:-1).filter(j=>j>=0),j=side==='R'?ops[ops.length-1]:ops[0];if(j===undefined||key(be(fs[j])[0])!==kb)return null;
    const nx=t_(add(be(fs[j])[1],neg(x)));if(nx.t==='num'&&nx.n<0)return null;fs[j]=s_(pow(b,nx));continue}
   const j=fs.findIndex(y=>!op(y)&&key(be(y)[0])===kb);
   if(j<0){dv.push(ff);if(!cond.includes(ne0(ff)))cond.push(ne0(ff))}else{const nx=t_(add(be(fs[j])[1],neg(x)));fs[j]=b===A.EXPB?fn('exp',nx):pow(b,nx)}}
  rest.push(dv.length?frac(s_(mul(c,...fs)),dv.length>1?mul(...dv):dv[0]):s_(mul(c,...fs)))}
 const inner=Sm(rest);return{res:side==='R'&&op(f)?mul(inner,f):mul(f,inner),cond}}
function numden(t){if(t.t==='frac')return[t.a[0],t.a[1]];if(t.t==='num'&&t.d!==1)return[N(t.n),N(t.d)];
 if(t.t==='mul'&&!t.a.some(op)&&t.a.some(x=>x.t==='frac'||(x.t==='num'&&x.d!==1))){const n=[],d=[];for(const x of t.a){const[a,b]=numden(x);n.push(a);if(!isNum(b,1))d.push(b)}return[s_(M(n)),s_(M(d))]}
 return[t,ONE]}
function combineFr(ts){const parts=ts.map(numden);if(parts.every(p=>isNum(p[1],1)))return null;const L=new Map();let Lc=1;
 const info=parts.map(([n,d])=>{let cd=1;const m=new Map();for(const f of facs(d)){if(isInt(f)){cd*=f.n;continue}let[b,x]=be(f);if(x.t!=='num'){b=f;x=ONE}const k=ck(b,C);m.set(k,{b,x});const o=L.get(k);if(!o||o.x.n*x.d<x.n*o.x.d)L.set(k,{b,x})}
  Lc=Lc*cd/gcd(Lc,cd);return{n,cd,m}});
 const num=info.map(({n,cd,m})=>{const mult=[N(Lc/cd)];for(const[k,{b,x}]of L){const have=m.get(k),dx=have?nadd(x,N(-have.x.n,have.x.d)):x;if(dx.n)mult.push(b===A.EXPB?fn('exp',dx):pow(b,dx))}return s_(mul(...mult,n))});
 return frac(Sm(num),s_(mul(N(Lc),...[...L.values()].map(({b,x})=>b===A.EXPB?fn('exp',x):pow(b,x)))))}
const fparts=e=>{if(e.t==='add'){const cf=commonFactor(e);if(cf&&!cf.right.length&&!cf.left.some(op))return cf.left.concat([cf.rest])}return facs(e).slice()};
function cancelFr(e,only){let nf=fparts(e.a[0]),df=fparts(e.a[1]);const cond=[];let hit=false;
 const cn=nf.filter(x=>x.t==='num').reduce(nmul,ONE),cd=df.filter(x=>x.t==='num').reduce(nmul,ONE);nf=nf.filter(x=>x.t!=='num');df=df.filter(x=>x.t!=='num');
 let q=cd.n?nmul(cn,ninv(cd)):cn;if(!only&&cd.n&&(q.n!==cn.n||q.d!==cd.n||cn.d!==1||cd.d!==1)&&!(isNum(cd,1)&&cn.d===1))hit=true;else if(only||!cd.n)q=null;
 for(let j=0;j<df.length;j++){if(op(df[j]))continue;let[b,x]=be(df[j]);if(x.t!=='num'){b=df[j];x=ONE}const kb=ck(b,C);if(only&&kb!==only)continue;
  const i=nf.findIndex(y=>{if(op(y))return false;let[b2,x2]=be(y);if(x2.t!=='num')b2=y;return ck(b2,C)===kb});if(i<0)continue;
  let[b2,x2]=be(nf[i]);if(x2.t!=='num')x2=ONE;const m=x.n*x2.d<x2.n*x.d?x:x2;if(m.n<=0)continue;
  const mkp=(xx)=>{const r=nadd(xx,N(-m.n,m.d));return b===A.EXPB?fn('exp',r):s_(pow(b,r))};nf[i]=mkp(x2);df[j]=mkp(x);hit=true;if(b!==A.EXPB&&!positive(b,C))cond.push(ne0(b))}
 if(!hit)return null;return{res:s_(frac(mul(q?N(q.n):cn,...nf),mul(q?N(q.d):cd,...df))),cond}}
function ratND(e){switch(e.t){
 case'add':{const ps=e.a.map(ratND),u=[];for(const[,d]of ps)for(const f of facs(d)){if(isNum(f,1))continue;if(!u.some(x=>ck(x,C)===ck(f,C)))u.push(f)}
  return[Sm(ps.map(([n,d])=>{const have=facs(d).map(f=>ck(f,C));return M([n,...u.filter(x=>!have.includes(ck(x,C)))])})),M(u)]}
 case'mul':{if(e.a.some(op))return[e,ONE];const ps=e.a.map(ratND);return[M(ps.map(p=>p[0])),M(ps.map(p=>p[1]).filter(d=>!isNum(d,1)))]}
 case'frac':{const[n1,d1]=ratND(e.a[0]),[n2,d2]=ratND(e.a[1]);return[M([n1,d2].filter(x=>!isNum(x,1))),M([d1,n2].filter(x=>!isNum(x,1)))]}
 case'pow':{if(!isInt(e.a[1])||op(e))return[e,ONE];const[n,d]=ratND(e.a[0]),k=e.a[1].n;return k>0?[pow(n,N(k)),isNum(d,1)?ONE:pow(d,N(k))]:[isNum(d,1)?ONE:pow(d,N(-k)),pow(n,N(-k))]}
 case'par':return ratND(e.a[0])}return[e,ONE]}
function ratsimp(e){if(!any(e,x=>x.t==='frac'))return{res:e,cond:[]};if(e.t==='add'){const ps=e.a.map(ratsimp),r=t_(Sm(ps.map(p=>p.res))),cd=[...new Set(ps.flatMap(p=>p.cond))];if(!any(r,x=>x.t==='frac')||any(r,x=>isFn(x,'O')))return{res:r,cond:cd};const q=ratsimp1(r);return{res:q.res,cond:[...new Set(cd.concat(q.cond))]}}return ratsimp1(e)}
function ratsimp1(e){if(!any(e,x=>x.t==='frac'))return{res:e,cond:[]};let[n,d]=ratND(e);n=t_(expandAll(s_(n),C));d=t_(expandAll(s_(d),C));if(isNum(d,1))return{res:n,cond:[]};let r=s_(frac(n,d));const cond=[];
 for(let k=0;k<4&&r.t==='frac';k++){const c=cancelFr(r);if(!c)break;cond.push(...c.cond);r=c.res}return{res:t_(r),cond:[...new Set(cond)]}}
function polyCoeffs(e,v,max){const ex=t_(expandAll(e,C)),co={};
 for(const t of terms(ex)){let d=0;const rest=[];for(const f of facs(t)){if(key(f)===key(v))d++;else if(f.t==='pow'&&key(f.a[0])===key(v)&&isInt(f.a[1])&&f.a[1].n>0)d+=f.a[1].n;else if(dep(f,v))return null;else rest.push(f)}
  if(d>max)return null;(co[d]=co[d]||[]).push(M(rest))}
 const out=[];for(let d=0;d<=max;d++)out.push(co[d]?ratsimp(t_(Sm(co[d]))).res:ZERO);return out}
const symsIn=e=>[...A.syms(e)].filter(n=>!A.CONSTS.has(n)).map(S);
const sqrtOf=e=>{if(e.t==='num'){const r=s_(pow(e,HALF));return r.t==='num'?r:null}if(e.t==='pow'&&isInt(e.a[1])&&e.a[1].n%2===0)return s_(pow(e.a[0],N(e.a[1].n/2)));if(e.t==='mul'){const r=e.a.map(sqrtOf);return r.every(Boolean)?s_(mul(...r)):null}return null};
function replaceCk(e,from,to){const kf=ck(from,C);let n=0;
 const go=x=>{if(ck(x,C)===kf){n++;return to}
  if((x.t==='mul'||x.t==='add')&&x.t===from.t&&x.a.length>from.a.length){const need=from.a.map(y=>ck(y,C)),used=[];let ok=true;
   if(x.t==='add'||!from.a.some(op)){for(const k of need){const j=x.a.findIndex((y,j)=>!used.includes(j)&&ck(y,C)===k);if(j<0){ok=false;break}used.push(j)}}
   else{ok=false;for(let s=0;s+need.length<=x.a.length;s++)if(need.every((k,q)=>ck(x.a[s+q],C)===k)){ok=true;for(let q=0;q<need.length;q++)used.push(s+q);break}}
   if(ok){n++;const first=Math.min(...used),a=[];x.a.forEach((y,j)=>{if(j===first)a.push(to);if(!used.includes(j))a.push(go(y))});return{t:x.t,a}}}
  return map(x,go)};
 const r=go(e);return n?r:null}
function moveAcross(root,sp){if(root.t!=='eq'||sp.length<2)return null;const side=sp[0],Sd=root.a[side],O=root.a[1-side],q=sp.slice(1),s=get(root,sp),E=(a,b)=>side?eq(b,a):eq(a,b);
 if(Sd.t==='add'&&q.length===1)return{n:'Subtract from both sides',res:E(Sm(Sd.a.filter((_,j)=>j!==q[0])),add(O,neg(s)))};
 if(Sd.t==='mul'&&q.length===1){const rest=M(Sd.a.filter((_,j)=>j!==q[0]));
  if(!op(s))return{n:'Divide both sides',res:E(rest,frac(O,s)),cond:s.t==='num'?[]:[ne0(s)]};
  const ops=Sd.a.map((y,j)=>op(y)?j:-1).filter(j=>j>=0);if(q[0]===ops[0])return{n:'Multiply both sides by the inverse (from the left)',res:E(rest,mul(fn('inv',s),O)),cond:[T(s)+txt(' is invertible')]};
  if(q[0]===ops[ops.length-1])return{n:'Multiply both sides by the inverse (from the right)',res:E(rest,mul(O,fn('inv',s))),cond:[T(s)+txt(' is invertible')]};return null}
 if(Sd.t==='frac'){const[n,d]=Sd.a;if(q[0]===1&&q.length===1)return{n:'Multiply both sides by the denominator',res:E(n,mul(O,d))};
  if(q[0]===1&&q.length===2&&d.t==='mul')return{n:'Multiply both sides',res:E(frac(n,M(d.a.filter((_,j)=>j!==q[1]))),mul(O,s))};
  if(q[0]===0&&q.length===1)return{n:'Divide both sides by the numerator',res:E(frac(ONE,d),frac(O,n)),cond:[ne0(n)]};
  if(q[0]===0&&q.length===2&&n.t==='mul')return{n:'Divide both sides',res:E(frac(M(n.a.filter((_,j)=>j!==q[1])),d),frac(O,s)),cond:s.t==='num'?[]:[ne0(s)]}}
 if(Sd.t==='pow'&&q.length===1&&q[0]===1)return{n:'Take the root of both sides',res:E(Sd.a[0],pow(O,frac(ONE,s))),cond:isInt(s)&&s.n%2===0?[txt('positive root taken')]:[]};
 if(Sd.t==='mul'&&isNum(Sd.a[0],-1)&&q.length===1)return null;return null}
function isolate(root,path){if(root.t!=='eq'||path.length<2)return null;const tgt=get(root,path),kt=key(tgt);let cnt=0;any(root,x=>{if(key(x)===kt)cnt++;return false});if(cnt!==1)return null;
 let L=root.a[path[0]],Rr=root.a[1-path[0]],p=path.slice(1);const cond=[];
 while(p.length){const i=p[0];switch(L.t){
  case'add':Rr=add(Rr,...L.a.filter((_,j)=>j!==i).map(neg));break;
  case'mul':{const b=L.a.slice(0,i),a=L.a.slice(i+1);if(b.concat(a).some(op))Rr=mul(...b.reverse().map(x=>op(x)?fn('inv',x):frac(ONE,x)),Rr,...a.reverse().map(x=>op(x)?fn('inv',x):frac(ONE,x)));
   else{const o=b.concat(a);o.forEach(x=>x.t!=='num'&&!positive(x,C)&&cond.push(ne0(x)));Rr=frac(Rr,M(o))}break}
  case'frac':if(i===0)Rr=mul(Rr,L.a[1]);else{cond.push(ne0(Rr));Rr=frac(L.a[0],Rr)}break;
  case'pow':if(i===0){if(isNum(L.a[1],2)){Rr=pow(Rr,HALF);cond.push(txt('positive root taken'))}else Rr=pow(Rr,frac(ONE,L.a[1]))}else Rr=frac(fn('log',Rr),fn('log',L.a[0]));break;
  case'fn':{const INV={exp:'log',log:'exp',sin:'asin',cos:'acos',tan:'atan'};if(L.a.length!==1||!INV[L.name])return null;Rr=fn(INV[L.name],Rr);break}
  case'par':break;default:return null}
  L=L.a[i];p=p.slice(1)}
 return{res:eq(L,t_(Rr)),cond}}

/* ---------- Simplify, arrange ---------- */
rule('Simplify','Tidy up (numbers, like terms, equal bases)','2x+3x\\to 5x,\\quad x\\,x^2\\to x^3',e=>t_(e));
rule('Simplify','Remove parentheses','a+(b+c)\\to a+b+c',e=>e.t==='par'?e.a[0]:(e.t==='add'||e.t==='mul')&&e.a.some(x=>x.t==='par'&&x.a[0].t===e.t)?{t:e.t,a:e.a.flatMap(x=>x.t==='par'&&x.a[0].t===e.t?x.a[0].a:[x])}:null);
rule('Arrange','Move left / right','a+b\\to b+a,\\quad ab\\to ba\\ \\text{(commuting factors)}',(e,K)=>{const p=K.parent,i=K.i;if(!p||(p.t!=='add'&&p.t!=='mul'))return null;const out=[];
 for(const[d,nm]of[[-1,'Move left'],[1,'Move right']]){const j=i+d;if(j<0||j>=p.a.length)continue;const o=p.a[j];
  if(p.t==='add'||commute(e,o,C)){const a=p.a.slice();a[i]=o;a[j]=e;out.push({n:nm+(p.t==='add'?' (commutativity of addition)':' (factors commute)'),up:1,res:{t:p.t,a}})}
  else{const[x,y]=d>0?[e,o]:[o,e],lo=Math.min(i,j),a=p.a.slice();a.splice(lo,2,add(mul(y,x),mk('comm',x,y)));out.push({n:nm+' past a non-commuting factor: AB = BA + [A,B]',up:1,res:{t:'mul',a}})}}return out});
rule('Arrange','Reverse the order','a+b+c\\to c+b+a',e=>e.t==='add'||(e.t==='mul'&&!e.a.some(op))?{t:e.t,a:e.a.slice().reverse()}:null);

/* ---------- Expand and factor ---------- */
rule('Expand and factor','Distribute (multiply out)','a(b+c)\\to ab+ac,\\quad (a+b)^2\\to a^2+2ab+b^2',e=>e.t==='mul'||e.t==='pow'?expand1(e,C):null);
rule('Expand and factor','Expand everything','(a+b)(c+d)e\\to\\dots',e=>{const r=t_(expandAll(e,C)),o=expand1(e,C);return key(r)!==key(t_(o))?r:null});
rule('Expand and factor','Factor out the common factor','ab+ac\\to a(b+c)',e=>{if(e.t!=='add')return null;const cf=commonFactor(e);return cf&&cfNode(cf)});
rule('Expand and factor','Factor out…','a+b\\to c\\left(\\tfrac{a}{c}+\\tfrac{b}{c}\\right),\\ c\\neq0',e=>e.t==='add'?{ask:'Factor to take out',def:'',make:f=>factorOut(e,f,'L')}:null);
rule('Expand and factor','Difference of squares','a^2-b^2\\to(a-b)(a+b)',e=>{if(e.t!=='add'||e.a.length!==2)return null;const[p,q]=negc(e.a[1])?e.a:[e.a[1],e.a[0]];if(negc(p)||!negc(q))return null;
 const a=sqrtOf(p),b=sqrtOf(s_(neg(q)));return a&&b&&commute(a,b,C)?mul(add(a,neg(b)),add(a,b)):null});
rule('Expand and factor','Factor the quadratic','ax^2+bx+c\\to a(x-r_1)(x-r_2)',e=>{if(e.t!=='add')return null;const out=[];for(const v of symsIn(e)){const c=polyCoeffs(e,v,2);if(!c||!c.every(x=>x.t==='num')||!c[2].n)continue;
  const[c0,c1,a]=c,disc=nadd(nmul(c1,c1),nmul(N(-4),nmul(a,c0))),r=s_(pow(disc,HALF));if(disc.n<0||r.t!=='num')continue;
  const r1=nmul(nadd(N(-c1.n,c1.d),r),ninv(nmul(TWO,a))),r2=nmul(nadd(N(-c1.n,c1.d),N(-r.n,r.d)),ninv(nmul(TWO,a))),f=x=>add(v,N(-x.n,x.d));
  out.push({n:'Factor the quadratic in '+v.name,res:key(r1)===key(r2)?mul(a,sq(f(r1))):mul(a,f(r1),f(r2))})}return out});
rule('Expand and factor','Complete the square','ax^2+bx+c\\to a\\left(x+\\tfrac{b}{2a}\\right)^2+c-\\tfrac{b^2}{4a}',e=>{if(e.t!=='add')return null;const out=[];for(const v of symsIn(e)){const c=polyCoeffs(e,v,2);if(!c||isNum(c[2],0)||isNum(c[1],0))continue;
  const[c0,c1,a]=c;out.push({n:'Complete the square in '+v.name,res:t_(add(mul(a,sq(add(v,frac(c1,mul(TWO,a))))),c0,neg(frac(sq(c1),mul(N(4),a))))),cond:a.t==='num'?[]:[ne0(a)]})}return out});
rule('Expand and factor','Add and subtract…','a\\to a+c-c',e=>({ask:'Term to add and subtract',def:'',make:c=>add(e,c,neg(c))}));
rule('Expand and factor','Multiply and divide by…','a\\to\\frac{a\\,c}{c},\\ c\\neq0',e=>e.t==='eq'?null:{ask:'Factor to multiply and divide by',def:'',make:c=>({res:frac(mul(e,c),c),cond:c.t==='num'?[]:[ne0(c)]})});

/* ---------- Fractions ---------- */
rule('Fractions','Combine into one fraction','\\frac{a}{b}+\\frac{c}{d}\\to\\frac{ad+cb}{bd}',e=>e.t==='add'?combineFr(e.a):null);
rule('Fractions','Simplify the rational expression','\\frac{a}{b}+\\frac{c}{bd}\\to\\frac{ad+c}{bd}\\ \\text{(common denominator, expand, cancel)}',e=>{if(e.t==='eq'||!any(e,x=>x.t==='frac'))return null;const r=ratsimp(e);return r});
rule('Fractions','Split the fraction','\\frac{a+b}{c}\\to\\frac{a}{c}+\\frac{b}{c}',e=>e.t==='frac'&&e.a[0].t==='add'?add(...e.a[0].a.map(x=>frac(x,e.a[1]))):null);
rule('Fractions','Cancel common factors','\\frac{ab}{ac}\\to\\frac{b}{c},\\ a\\neq0',e=>e.t==='frac'?cancelFr(e):null);
rule('Fractions','Multiply top and bottom by…','\\frac{a}{b}\\to\\frac{ac}{bc},\\ c\\neq0',e=>e.t==='frac'?{ask:'Factor for numerator and denominator',def:'',make:c=>({res:frac(mul(e.a[0],c),mul(e.a[1],c)),cond:c.t==='num'?[]:[ne0(c)]})}:null);
rule('Fractions','Multiply by the conjugate','\\frac{1}{a+\\sqrt b}\\to\\frac{a-\\sqrt b}{(a+\\sqrt b)(a-\\sqrt b)}',e=>{if(e.t!=='frac'||e.a[1].t!=='add'||e.a[1].a.length!==2)return null;const d=e.a[1],c=add(d.a[0],neg(d.a[1]));return{res:frac(mul(e.a[0],c),mul(d,c)),cond:[ne0(c)]}});
rule('Fractions','Flatten the nested fraction','\\frac{a/b}{c}\\to\\frac{a}{bc},\\quad\\frac{a}{b/c}\\to\\frac{ac}{b}',e=>{if(e.t!=='frac')return null;const[n,d]=e.a;if(n.t!=='frac'&&d.t!=='frac')return null;const[n1,n2]=n.t==='frac'?n.a:[n,ONE],[d1,d2]=d.t==='frac'?d.a:[d,ONE];return frac(mul(n1,d2),mul(n2,d1))});
rule('Fractions','Merge the product into one fraction','a\\,\\frac{b}{c}\\to\\frac{ab}{c}',e=>{if(e.t!=='mul'||e.a.some(op)||!e.a.some(x=>x.t==='frac'))return null;const[n,d]=numden(e);return frac(n,d)});
rule('Fractions','Write as a negative power','\\frac{a}{b}\\to a\\,b^{-1}',e=>e.t==='frac'?mul(e.a[0],pow(e.a[1],N(-1))):e.t==='pow'&&negc(e.a[1])?frac(ONE,pow(e.a[0],s_(neg(e.a[1])))):null);
rule('Fractions','Partial fractions','\\frac{px+q}{a(x-r_1)(x-r_2)}\\to\\frac{A}{x-r_1}+\\frac{B}{x-r_2}',e=>{if(e.t!=='frac')return null;const out=[];for(const v of symsIn(e.a[1])){const d=polyCoeffs(e.a[1],v,2),n=polyCoeffs(e.a[0],v,1);if(!d||!n||!d.every(x=>x.t==='num')||!d[2].n)continue;
  const[c0,c1,a]=d,disc=nadd(nmul(c1,c1),nmul(N(-4),nmul(a,c0))),r=s_(pow(disc,HALF));if(disc.n<=0||r.t!=='num')continue;
  const r1=nmul(nadd(N(-c1.n,c1.d),r),ninv(nmul(TWO,a))),r2=nmul(nadd(N(-c1.n,c1.d),N(-r.n,r.d)),ninv(nmul(TWO,a))),dr=nmul(a,nadd(r1,N(-r2.n,r2.d)));
  const Aa=t_(frac(add(mul(n[1],r1),n[0]),dr)),Bb=t_(frac(add(mul(n[1],r2),n[0]),N(-dr.n,dr.d)));out.push({n:'Partial fractions in '+v.name,res:add(frac(Aa,s_(add(v,N(-r1.n,r1.d)))),frac(Bb,s_(add(v,N(-r2.n,r2.d)))))})}return out});

/* ---------- Powers, roots, logs ---------- */
rule('Powers, roots, logs','Power of a product','(ab)^n\\to a^nb^n',e=>{if(e.t!=='pow'||e.a[0].t!=='mul'||e.a[0].a.some(op))return null;const x=e.a[1],ok=isInt(x)||e.a[0].a.every(f=>positive(f,C));return{res:mul(...e.a[0].a.map(f=>pow(f,x))),cond:ok?[]:e.a[0].a.filter(f=>f.t!=='num'&&!positive(f,C)).map(f=>T(f)+'\\geq 0')}});
rule('Powers, roots, logs','Power of a power','(a^m)^n\\to a^{mn}',e=>{if(e.t!=='pow'||e.a[0].t!=='pow')return null;const b=e.a[0].a[0],ok=isInt(e.a[1])||positive(b,C);return{res:pow(b,t_(mul(e.a[0].a[1],e.a[1]))),cond:ok?[]:[T(b)+'\\geq 0']}});
rule('Powers, roots, logs','Power of a fraction','\\left(\\frac{a}{b}\\right)^n\\to\\frac{a^n}{b^n}',e=>e.t==='pow'&&e.a[0].t==='frac'?frac(pow(e.a[0].a[0],e.a[1]),pow(e.a[0].a[1],e.a[1])):null);
rule('Powers, roots, logs','Split a sum in the exponent','a^{m+n}\\to a^ma^n,\\quad e^{a+b}\\to e^ae^b',e=>{if(e.t==='pow'&&e.a[1].t==='add')return mul(...e.a[1].a.map(x=>pow(e.a[0],x)));
 if(isFn(e,'exp')&&e.a[0].t==='add'){const ts=e.a[0].a,ops=ts.filter(op);return{res:mul(...ts.map(x=>fn('exp',x))),cond:ops.length>1?[txt('the exponents commute')]:[]}}return null});
rule('Powers, roots, logs','Root of a square','\\sqrt{x^2}\\to|x|',e=>e.t==='pow'&&isNum(e.a[1],1)===false&&key(e.a[1])===key(HALF)&&e.a[0].t==='pow'&&isNum(e.a[0].a[1],2)?(positive(e.a[0].a[0],C)?e.a[0].a[0]:fn('abs',e.a[0].a[0])):null);
rule('Powers, roots, logs','Absolute value','|x|\\to x\\ (x>0),\\quad|ab|\\to|a||b|,\\quad|x|^2\\to x^2',e=>{if(isFn(e,'abs')){const x=e.a[0];if(positive(x,C))return x;if(x.t==='mul')return mul(...x.a.map(f=>f.t==='num'?N(Math.abs(f.n),f.d):fn('abs',f)));return{ask:'Sign assumption: type + if the argument is positive, - if negative',def:'+',raw:1,make:s=>s.trim()==='-'?{res:neg(x),cond:[T(x)+'<0']}:{res:x,cond:[gt0(x)]}}}
 if(e.t==='pow'&&isFn(e.a[0],'abs')&&isInt(e.a[1])&&e.a[1].n%2===0){const x=e.a[0].a[0];return real(x,C)?pow(x,e.a[1]):pow(mul(x,fn('conj',x)),N(e.a[1].n/2))}return null});
rule('Powers, roots, logs','Logarithm rules','\\ln(ab)\\to\\ln a+\\ln b,\\quad\\ln a^n\\to n\\ln a,\\quad\\ln e^x\\to x',e=>{if(isFn(e,'log')){const x=e.a[0],c=y=>y.filter(f=>f.t!=='num'&&!positive(f,C)).map(gt0);
  if(x.t==='mul')return{n:'Logarithm of a product',res:add(...x.a.map(f=>fn('log',f))),cond:c(x.a)};if(x.t==='frac')return{n:'Logarithm of a quotient',res:add(fn('log',x.a[0]),neg(fn('log',x.a[1]))),cond:c(x.a)};
  if(x.t==='pow')return{n:'Logarithm of a power',res:mul(x.a[1],fn('log',x.a[0])),cond:c([x.a[0]])};if(isFn(x,'exp'))return{n:'ln and exp are inverse',res:x.a[0]}}
 if(isFn(e,'exp')){const x=e.a[0];if(isFn(x,'log'))return{n:'exp and ln are inverse',res:x.a[0]};if(x.t==='mul'){const j=x.a.findIndex(f=>isFn(f,'log'));if(j>=0)return{n:'e^{n ln a} = a^n',res:pow(x.a[j].a[0],M(x.a.filter((_,k)=>k!==j)))}}}
 if(e.t==='add'&&e.a.every(x=>isFn(x,'log')||(x.t==='mul'&&isNum(x.a[0],-1)&&x.a.length===2&&isFn(x.a[1],'log')))){const n=[],d=[];e.a.forEach(x=>isFn(x,'log')?n.push(x.a[0]):d.push(x.a[1].a[0]));return{n:'Combine logarithms',res:fn('log',d.length?frac(M(n),M(d)):M(n))}}
 if(e.t==='mul'){const j=e.a.findIndex(f=>isFn(f,'log'));if(j>=0&&e.a.length>1)return{n:'n ln a = ln a^n',res:fn('log',pow(e.a[j].a[0],M(e.a.filter((_,k)=>k!==j))))}}return null});

/* ---------- Trigonometry ---------- */
const trig=(e,n)=>e.t==='pow'&&isNum(e.a[1],2)&&isFn(e.a[0],n)?e.a[0].a[0]:null;
rule('Trigonometry','Pythagorean identity','\\sin^2u+\\cos^2u\\to1,\\quad\\cosh^2u-\\sinh^2u\\to1',e=>{if(e.t==='add'){for(const[f,g,sg]of[['sin','cos',1],['cosh','sinh',-1]])for(let i=0;i<e.a.length;i++)for(let j=0;j<e.a.length;j++){if(i===j)continue;
   const fi=facs(e.a[i]),fj=facs(e.a[j]),pi=fi.findIndex(x=>trig(x,f)),pj=fj.findIndex(x=>trig(x,g));if(pi<0||pj<0||key(trig(fi[pi],f))!==key(trig(fj[pj],g)))continue;
   const ri=M(fi.filter((_,k)=>k!==pi)),rj=M(fj.filter((_,k)=>k!==pj));if(ck(s_(sg>0?rj:neg(rj)),C)!==ck(s_(ri),C))continue;const a=e.a.filter((_,k)=>k!==i&&k!==j);a.splice(Math.min(i,j),0,ri);return Sm(a)}return null}
 const u=trig(e,'sin'),w=trig(e,'cos');if(u)return{n:'sin² = 1 − cos²',res:add(ONE,neg(sq(fn('cos',u))))};if(w)return{n:'cos² = 1 − sin²',res:add(ONE,neg(sq(fn('sin',w))))};return null});
rule('Trigonometry','Double angle and power reduction','\\sin2u\\to2\\sin u\\cos u,\\quad\\sin^2u\\to\\tfrac{1-\\cos2u}{2}',e=>{const out=[];if(e.t==='fn'&&(e.name==='sin'||e.name==='cos')){const[c,r]=split(e.a[0]);if(isInt(c)&&c.n%2===0&&c.n){const u=s_(mul(N(c.n/2),r));out.push({n:'Double angle',res:e.name==='sin'?mul(TWO,fn('sin',u),fn('cos',u)):add(sq(fn('cos',u)),neg(sq(fn('sin',u))))})}}
 const u=trig(e,'sin'),w=trig(e,'cos');if(u)out.push({n:'Power reduction',res:frac(add(ONE,neg(fn('cos',s_(mul(TWO,u))))),TWO)});if(w)out.push({n:'Power reduction',res:frac(add(ONE,fn('cos',s_(mul(TWO,w)))),TWO)});
 if(e.t==='mul'){const i=e.a.findIndex(x=>isFn(x,'sin')),j=e.a.findIndex(x=>isFn(x,'cos')),k=e.a.findIndex(x=>isNum(x,2));if(i>=0&&j>=0&&k>=0&&key(e.a[i].a[0])===key(e.a[j].a[0])){const a=e.a.filter((_,q)=>q!==i&&q!==j&&q!==k);out.push({n:'Double angle (reverse)',res:M(a.concat([fn('sin',s_(mul(TWO,e.a[i].a[0])))]))})}}return out});
rule('Trigonometry','Angle sum','\\sin(a+b)\\to\\sin a\\cos b+\\cos a\\sin b',e=>{if(e.t!=='fn'||e.a[0].t!=='add'||!(e.name==='sin'||e.name==='cos'))return null;const a=e.a[0].a[0],b=Sm(e.a[0].a.slice(1)),s=x=>fn('sin',x),c=x=>fn('cos',x);
 return e.name==='sin'?add(mul(s(a),c(b)),mul(c(a),s(b))):add(mul(c(a),c(b)),neg(mul(s(a),s(b))))});
rule('Trigonometry','Product to sum','\\sin a\\cos b\\to\\tfrac12[\\sin(a+b)+\\sin(a-b)]',e=>{if(e.t!=='mul')return null;const ix=e.a.map((x,i)=>x.t==='fn'&&(x.name==='sin'||x.name==='cos')?i:-1).filter(i=>i>=0);if(ix.length!==2)return null;
 let[p,q]=ix.map(i=>e.a[i]);if(p.name==='cos'&&q.name==='sin')[p,q]=[q,p];const a=p.a[0],b=q.a[0],pl=t_(add(a,b)),mi=t_(add(a,neg(b))),rest=e.a.filter((_,i)=>!ix.includes(i));
 const r=p.name==='sin'&&q.name==='cos'?add(fn('sin',pl),fn('sin',mi)):p.name==='cos'?add(fn('cos',mi),fn('cos',pl)):add(fn('cos',mi),neg(fn('cos',pl)));return M(rest.concat([HALF,r]))});
rule('Trigonometry','Parity','\\sin(-u)\\to-\\sin u,\\quad\\cos(-u)\\to\\cos u',e=>{if(e.t!=='fn'||e.a.length!==1||!negc(e.a[0]))return null;const u=s_(neg(e.a[0]));if(['sin','tan','sinh','atan','asin'].includes(e.name))return neg(fn(e.name,u));if(['cos','cosh','abs','dirac'].includes(e.name))return{...e,a:[u]};return null});
rule('Trigonometry','Euler’s formula','e^{iu}\\to\\cos u+i\\sin u,\\quad\\cos u\\to\\tfrac{e^{iu}+e^{-iu}}{2}',e=>{if(e.t!=='fn')return null;const u=e.a[0],ex=x=>fn('exp',s_(x));
 if(e.name==='exp'){const fs=facs(u),j=fs.findIndex(x=>x.t==='sym'&&x.name==='I');if(j<0)return null;const w=M(fs.filter((_,k)=>k!==j));return add(fn('cos',w),mul(I,fn('sin',w)))}
 if(e.name==='cos')return frac(add(ex(mul(I,u)),ex(mul(N(-1),I,u))),TWO);if(e.name==='sin')return frac(add(ex(mul(I,u)),neg(ex(mul(N(-1),I,u)))),mul(TWO,I));
 if(e.name==='cosh')return frac(add(ex(u),ex(neg(u))),TWO);if(e.name==='sinh')return frac(add(ex(u),neg(ex(neg(u)))),TWO);if(e.name==='tan')return frac(fn('sin',u),fn('cos',u));if(e.name==='tanh')return frac(fn('sinh',u),fn('cosh',u));return null});

/* ---------- Complex numbers ---------- */
rule('Complex numbers','Complex conjugate','(a+b)^*\\to a^*+b^*,\\ (ab)^*\\to a^*b^*,\\ x^*\\to x\\ (x\\in\\mathbb R),\\ i^*\\to-i',e=>{if(!isFn(e,'conj'))return null;const x=e.a[0],c=y=>fn('conj',y);
 if(x.t==='sym'&&x.name==='I')return neg(I);if(real(x,C))return{n:'Conjugate of a real quantity',res:x};if(x.t==='add'||(x.t==='mul'&&!x.a.some(op))||x.t==='frac'||x.t==='eq')return map(x,c);
 if(x.t==='pow'&&real(x.a[1],C))return pow(c(x.a[0]),x.a[1]);if(isFn(x,'conj'))return x.a[0];if(x.t==='fn'&&['exp','sin','cos','sinh','cosh'].includes(x.name))return fn(x.name,c(x.a[0]));return null});
rule('Complex numbers','Modulus squared','z\\,z^*\\to|z|^2',e=>{if(e.t!=='mul')return null;for(let i=0;i<e.a.length;i++){if(!isFn(e.a[i],'conj'))continue;const j=e.a.findIndex(y=>key(y)===key(e.a[i].a[0]));if(j<0)continue;const a=e.a.filter((_,k)=>k!==i&&k!==j);a.splice(Math.min(i,j),0,sq(fn('abs',e.a[j])));return M(a)}return null});

/* ---------- Operators ---------- */
rule('Operators','Write out the commutator','[A,B]\\to AB-BA',e=>e.t==='comm'?add(mul(e.a[0],e.a[1]),neg(mul(e.a[1],e.a[0]))):null);
rule('Operators','Recognise a commutator','AB-BA\\to[A,B]',e=>{if(e.t!=='add'||e.a.length!==2||e.a[0].t!=='mul'||e.a[0].a.length!==2)return null;const[a,b]=e.a[0].a;return key(s_(e.a[1]))===key(s_(neg(mul(b,a))))?mk('comm',a,b):null});
rule('Operators','Commutator with a product','[A,BC]\\to[A,B]C+B[A,C],\\quad[AB,C]\\to A[B,C]+[A,C]B',e=>{if(e.t!=='comm')return null;const[a,b]=e.a,cm=(x,y)=>mk('comm',x,y),out=[];
 if(b.t==='mul'){const sc=b.a.filter(x=>!op(x)),os=b.a.filter(op);if(sc.length)out.push({n:'Scalar out of the commutator',res:mul(...sc,cm(a,M(os)))});else out.push({n:'Commutator with a product: [A,BC] = [A,B]C + B[A,C]',res:add(mul(cm(a,os[0]),...os.slice(1)),mul(os[0],cm(a,M(os.slice(1)))))})}
 if(a.t==='mul'){const sc=a.a.filter(x=>!op(x)),os=a.a.filter(op);if(sc.length)out.push({n:'Scalar out of the commutator',res:mul(...sc,cm(M(os),b))});else out.push({n:'Commutator with a product: [AB,C] = A[B,C] + [A,C]B',res:add(mul(os[0],cm(M(os.slice(1)),b)),mul(cm(os[0],b),...os.slice(1)))})}
 if(a.t==='pow'&&isInt(a.a[1])&&a.a[1].n>=2)out.push({n:'Write the power as a product',res:cm(mul(...Array(a.a[1].n).fill(a.a[0])),b)});if(b.t==='pow'&&isInt(b.a[1])&&b.a[1].n>=2)out.push({n:'Write the power as a product',res:cm(a,mul(...Array(b.a[1].n).fill(b.a[0])))});return out});
rule('Operators','Commutator: linearity, antisymmetry, zero','[A,B+C]\\to[A,B]+[A,C],\\ [A,B]\\to-[B,A],\\ [A,A]\\to0',e=>{if(e.t!=='comm')return null;const[a,b]=e.a,out=[];if(commute(a,b,C))return{n:'The two commute',res:ZERO};
 if(a.t==='add')out.push({n:'Linearity of the commutator',res:add(...a.a.map(x=>mk('comm',x,b)))});else if(b.t==='add')out.push({n:'Linearity of the commutator',res:add(...b.a.map(x=>mk('comm',a,x)))});
 out.push({n:'Antisymmetry of the commutator',res:neg(mk('comm',b,a))});return out});
rule('Operators','Hermitian conjugate','(AB)^\\dagger\\to B^\\dagger A^\\dagger,\\ (cA)^\\dagger\\to c^*A^\\dagger,\\ A^\\dagger\\to A\\ \\text{(self-adjoint)}',e=>{if(!isFn(e,'dag'))return null;const x=e.a[0],d=y=>op(y)?fn('dag',y):real(y,C)?y:fn('conj',y);
 if(!op(x))return{n:'Adjoint of a scalar is its conjugate',res:d(x)};if(x.t==='sym'&&fld(C,x.name)==='hermitian')return{n:'Self-adjoint: A† = A',res:x};if(isFn(x,'dag'))return x.a[0];
 if(x.t==='add'||x.t==='eq')return map(x,d);if(x.t==='mul'){const sc=x.a.filter(y=>!op(y)),os=x.a.filter(op);return{n:'Adjoint of a product reverses the order',res:mul(...sc.map(d),...os.reverse().map(d))}}
 if(x.t==='comm')return mk('comm',d(x.a[1]),d(x.a[0]));if(x.t==='pow'&&real(x.a[1],C))return pow(d(x.a[0]),x.a[1]);if(isFn(x,'exp'))return fn('exp',d(x.a[0]));if(isFn(x,'inv'))return fn('inv',d(x.a[0]));return null});
rule('Operators','Inverse, transpose, unitarity','(AB)^{-1}\\to B^{-1}A^{-1},\\ AA^{-1}\\to1,\\ U^\\dagger U\\to1',e=>{const out=[];
 if(e.t==='fn'&&(e.name==='inv'||e.name==='transpose')){const x=e.a[0],f=y=>fn(e.name,y);if(x.t==='mul'){const sc=x.a.filter(y=>!op(y)),os=x.a.filter(op);out.push({n:(e.name==='inv'?'Inverse':'Transpose')+' of a product reverses the order',res:mul(...sc.map(y=>e.name==='inv'?frac(ONE,y):y),...os.reverse().map(f))})}
  if(e.name==='transpose'&&x.t==='add')out.push(map(x,f));if(isFn(x,e.name))out.push(x.a[0]);if(e.name==='inv'&&x.t==='sym'&&fld(C,x.name)==='unitary')out.push({n:'Unitary: U⁻¹ = U†',res:fn('dag',x)})}
 if(e.t==='mul')for(let i=0;i+1<e.a.length;i++){const[p,q]=[e.a[i],e.a[i+1]],isInv=(u,w)=>(isFn(u,'inv')&&key(u.a[0])===key(w))||(u.t==='pow'&&isNum(u.a[1],-1)&&key(u.a[0])===key(w)),un=(u,w)=>isFn(u,'dag')&&key(u.a[0])===key(w)&&w.t==='sym'&&fld(C,w.name)==='unitary';
  if(op(p)&&(isInv(p,q)||isInv(q,p)||un(p,q)||un(q,p))){out.push({n:un(p,q)||un(q,p)?'Unitarity: U†U = UU† = 1':'A A⁻¹ = 1',res:M(e.a.filter((_,k)=>k!==i&&k!==i+1))});break}}return out});
rule('Operators','Trace and determinant','\\operatorname{tr}(ABC)\\to\\operatorname{tr}(BCA),\\ \\det(AB)\\to\\det A\\det B,\\ \\det e^A\\to e^{\\operatorname{tr}A}',e=>{if(e.t!=='fn')return null;const x=e.a[0],out=[];
 if(e.name==='tr'){if(x.t==='add')out.push({n:'Trace is linear',res:map(x,y=>fn('tr',y))});if(x.t==='mul'){const sc=x.a.filter(y=>!op(y)),os=x.a.filter(op);if(sc.length)out.push({n:'Scalar out of the trace',res:mul(...sc,fn('tr',M(os)))});else if(os.length>1)out.push({n:'Cyclic property of the trace',res:fn('tr',mul(...os.slice(1),os[0]))})}
  if(x.t==='comm')out.push({n:'Trace of a commutator vanishes',res:ZERO,cond:[txt('finite-dimensional (trace-class) operators')]})}
 if(e.name==='det'){if(x.t==='mul'){const os=x.a.filter(op);if(os.length===x.a.length)out.push({n:'Determinant of a product',res:mul(...os.map(y=>fn('det',y)))})}if(isFn(x,'inv'))out.push(frac(ONE,fn('det',x.a[0])));if(isFn(x,'transpose'))out.push(fn('det',x.a[0]));if(isFn(x,'exp'))out.push({n:'det exp A = exp tr A',res:fn('exp',fn('tr',x.a[0]))})}return out});
rule('Operators','Function of a similarity transform','(PXP^{-1})^n\\to PX^nP^{-1},\\quad e^{PXP^{-1}}\\to Pe^XP^{-1}',e=>{const x=e.t==='pow'&&isInt(e.a[1])?e.a[0]:isFn(e,'exp')?e.a[0]:null;if(!x||x.t!=='mul')return null;const sc=x.a.filter(y=>!op(y)),os=x.a.filter(op);if(os.length<3)return null;
 const P=os[0],Q=os[os.length-1],ok=(isFn(Q,'inv')&&key(Q.a[0])===key(P))||(isFn(Q,'dag')&&key(Q.a[0])===key(P)&&P.t==='sym'&&fld(C,P.name)==='unitary');if(!ok)return null;const mid=M(os.slice(1,-1));
 if(e.t==='pow')return mul(...sc.map(y=>pow(y,e.a[1])),P,pow(mid,e.a[1]),Q);return mul(P,fn('exp',M(sc.concat([mid]))),Q)});
rule('Operators','Diagonalize / normal form','A\\to U\\Lambda U^\\dagger\\ \\text{(self-adjoint)},\\qquad A\\to PJP^{-1}\\ \\text{(general)}',e=>{if(e.t!=='sym')return null;const f=fld(C,e.name),sub=n=>S(n+'_'+e.name.replace(/_/g,''));
 if(f==='hermitian'){const U=sub('U'),L=sub('Lambda');return{n:'Spectral theorem: a self-adjoint operator is diagonalizable, A = UΛU†',res:mul(U,L,fn('dag',U)),assume:{[U.name]:{field:'unitary'},[L.name]:{field:'diagonal'}},cond:[T(e)+'='+T(e)+'^{\\dagger}\\;\\Rightarrow\\;'+txt('real eigenvalues, orthonormal eigenvectors')]}}
 if(f==='unitary'){const U=sub('V'),L=sub('Lambda');return{n:'A unitary (normal) operator is diagonalizable, A = VΛV†',res:mul(U,L,fn('dag',U)),assume:{[U.name]:{field:'unitary'},[L.name]:{field:'diagonal'}}}}
 if(f==='matrix'||f==='operator'){const P=sub('P'),J=sub('J');return{n:'Jordan normal form A = PJP⁻¹ (not assumed self-adjoint, so only block-diagonal in general)',res:mul(P,J,fn('inv',P)),assume:{[P.name]:{field:'matrix'},[J.name]:{field:'matrix'}},cond:[T(P)+txt(' invertible; ')+T(J)+txt(' is diagonal iff ')+T(e)+txt(' is diagonalizable')]}}return null});

/* ---------- Indices ---------- */
rule('Indices','Contract the Kronecker delta','\\delta_{ij}v_j\\to v_i,\\qquad\\delta_{ii}\\to3',e=>e.t==='mul'||e.t==='idx'?contract1(e,C):null);
rule('Indices','ε–ε contraction','\\varepsilon_{ijk}\\varepsilon_{ilm}\\to\\delta_{jl}\\delta_{km}-\\delta_{jm}\\delta_{kl}',e=>{if(e.t!=='mul')return null;const ix=e.a.map((x,i)=>x.t==='idx'&&x.name==='eps'&&x.ix.length===3?i:-1).filter(i=>i>=0);if(ix.length<2)return null;
 const[i,j]=ix,r=epsEps(e.a[i],e.a[j],C),a=e.a.filter((_,k)=>k!==i&&k!==j);a.splice(i,0,r);return M(a)});
rule('Indices','Symmetry of δ and ε','\\varepsilon_{ijk}\\to-\\varepsilon_{jik},\\ \\varepsilon_{ijk}\\to\\varepsilon_{jki},\\ \\varepsilon_{iik}\\to0,\\ \\delta_{ij}\\to\\delta_{ji}',e=>{if(e.t!=='idx')return null;const[a,b,c]=e.ix;if(e.name==='delta'&&e.ix.length===2)return{n:'δ is symmetric',res:X('delta',b,a)};
 if(e.name!=='eps'||e.ix.length!==3)return null;if(new Set(e.ix).size<3)return{n:'ε vanishes for a repeated index',res:ZERO};return[{n:'ε is antisymmetric: swap the first two indices',res:neg(X('eps',b,a,c))},{n:'ε is antisymmetric: swap the last two indices',res:neg(X('eps',a,c,b))},{n:'Cyclic permutation of ε',res:X('eps',b,c,a)}]});
rule('Indices','Symmetric times antisymmetric vanishes','\\varepsilon_{ijk}\\,a_ja_k\\to0',e=>{if(e.t!=='mul')return null;const ei=e.a.findIndex(x=>x.t==='idx'&&x.name==='eps');if(ei<0)return null;const rest=M(e.a.filter((_,k)=>k!==ei)),ix=e.a[ei].ix,all=indices(rest);
 for(let p=0;p<3;p++)for(let q=p+1;q<3;q++){const[a,b]=[ix[p],ix[q]];if(!all.includes(a)||!all.includes(b))continue;const sw=reidx(reidx(reidx(rest,a,'\u0002'),b,a),'\u0002',b);if(ck(sw,C)===ck(rest,C))return ZERO}return null});
rule('Indices','Rename a dummy index…','a_jb_j\\to a_mb_m',e=>{const ix=[...new Set(indices(e))];return ix.length?{ask:'Rename index (old,new)',def:ix[0]+',m',raw:1,make:s=>{const[f,t]=s.split(',').map(x=>x.trim());return f&&t&&!indices(e).includes(t)?reidx(e,f,t):null}}:null});

/* ---------- Derivatives ---------- */
function derStep(e){const[b,v]=e.a,dp=x=>dep(x,v),D=x=>({...e,a:[x,v]});
 if(key(b)===key(v))return{n:'dx/dx = 1',res:ONE};if(!dp(b))return{n:'Derivative of a constant',res:ZERO};
 switch(b.t){
 case'idx':{const r=diff(b,v,C);return r.t==='der'?null:{n:'∂x_j/∂x_i = δ_ij',res:r}}
 case'add':return{n:'Linearity of the derivative',res:add(...b.a.map(D))};
 case'par':return{n:'Remove parentheses',res:D(b.a[0])};
 case'mul':{const c=b.a.filter(x=>!dp(x)),r=b.a.filter(dp);if(c.length&&!c.some(op))return{n:'Constant factor out of the derivative',res:mul(...c,D(M(r)))};
  return{n:'Product rule',res:add(...b.a.map((x,i)=>dp(x)?mul(...b.a.map((y,j)=>j===i?D(x):y)):null).filter(Boolean))}}
 case'frac':{const[n,d]=b.a;if(!dp(d))return{n:'Constant denominator out of the derivative',res:frac(D(n),d)};return{n:'Quotient rule',res:frac(add(mul(D(n),d),neg(mul(n,D(d)))),sq(d))}}
 case'pow':{const[u,k]=b.a;if(!dp(k)){const r=mul(k,pow(u,t_(add(k,N(-1)))));return key(u)===key(v)?{n:'Power rule',res:r}:{n:'Power rule, then chain rule',res:mul(r,D(u))}}
  if(!dp(u))return{n:'Derivative of a^u',res:mul(b,fn('log',u),D(k))};return{n:'Logarithmic differentiation',res:mul(b,D(mul(k,fn('log',u))))}}
 case'int':case'sum':{if(b.t==='int'&&key(b.a[1])===key(v)&&b.a.length===2)return{n:'Fundamental theorem of calculus',res:b.a[0]};const[f,x,lo,hi]=b.a,a=[{...b,a:[D(f),...b.a.slice(1)]}];
  if(b.t==='int'&&lo){if(dp(hi))a.push(mul(subs(f,x,hi),D(hi)));if(dp(lo))a.push(neg(mul(subs(f,x,lo),D(lo))))}return{n:'Differentiate under the integral sign (Leibniz rule)',res:Sm(a),cond:[txt('integrand and its derivative are continuous, so d/d')+T(v)+txt(' may pass inside')]}}
 case'fn':{const u=b.a[0];if(['dag','conj','tr','transpose','Re','Im'].includes(b.name))return{n:'Linear operation commutes with the derivative',res:fn(b.name,D(u))};
  if(b.a.length===1){const f=fprime(b);if(f)return key(u)===key(v)?{n:'Derivative of '+(b.user?b.name:b.name==='log'?'ln':b.name),res:f}:{n:'Chain rule',res:mul(f,D(u))}}
  if(b.user&&b.a.length>1&&!b.a.every(x=>x.t==='sym'))return{n:'Chain rule (several variables)',res:add(...b.a.map((x,i)=>dp(x)?mul({t:'der',a:[{...b,a:b.a.map((y,j)=>S('u_'+(j+1)))},S('u_'+(i+1))],p:1},D(x)):null).filter(Boolean))};return null}
 case'comm':return{n:'Product rule for a commutator',res:add(mk('comm',D(b.a[0]),b.a[1]),mk('comm',b.a[0],D(b.a[1])))};
 case'mat':return{n:'Differentiate each entry',res:map(b,D)}}return null}
rule('Derivatives','Differentiate one step','(fg)\'\\to f\'g+fg\',\\quad f(g(x))\'\\to f\'(g)\\,g\',\\quad\\partial_ix_j\\to\\delta_{ij}',e=>e.t==='der'?derStep(e):null);
rule('Derivatives','Differentiate completely','\\tfrac{\\mathrm d}{\\mathrm dx}(\\dots)\\to\\dots',e=>{if(e.t!=='der')return null;const r=t_(contractAll(diff(e.a[0],e.a[1],C),C));return r.t==='der'&&key(r)===key(e)?null:r});
rule('Derivatives','Chain rule through a new variable…','\\frac{\\mathrm df}{\\mathrm dx}\\to\\frac{\\mathrm df}{\\mathrm du}\\frac{\\mathrm du}{\\mathrm dx}',e=>e.t==='der'?{ask:'Intermediate variable u',def:'u',make:u=>mul({...e,a:[e.a[0],u]},{...e,a:[u,e.a[1]]})}:null);
rule('Derivatives','Exchange the order of differentiation','\\partial_x\\partial_yf\\to\\partial_y\\partial_xf',e=>e.t==='der'&&e.a[0].t==='der'?{res:{...e.a[0],a:[{...e,a:[e.a[0].a[0],e.a[1]]},e.a[0].a[1]]},cond:[txt('second derivatives are continuous')]}:null);
rule('Derivatives','Total differential','\\mathrm d(fg)\\to g\\,\\mathrm df+f\\,\\mathrm dg,\\quad\\mathrm df(x,y)\\to\\partial_xf\\,\\mathrm dx+\\partial_yf\\,\\mathrm dy',e=>{if(!isFn(e,'d'))return null;const x=e.a[0],d=y=>fn('d',y);if(x.t==='sym'||x.t==='idx')return null;
 if(x.t==='add')return{n:'Differential of a sum',res:map(x,d)};const vs=symsIn(x).filter(v=>!['constant','integer'].includes(fld(C,v.name))&&!(x.t==='fn'&&x.user&&v.name===x.name));
 return{n:'Total differential',res:t_(add(...vs.map(v=>mul(diff(x,v,C),d(v)))))}});
rule('Derivatives','Ratio of differentials is a derivative','\\frac{\\mathrm dy}{\\mathrm dx}\\ \\text{(quotient)}\\to\\frac{\\mathrm dy}{\\mathrm dx}\\ \\text{(derivative)}',e=>e.t==='frac'&&isFn(e.a[0],'d')&&isFn(e.a[1],'d')?{t:'der',a:[e.a[0].a[0],e.a[1].a[0]]}:null);

/* ---------- Integrals and sums ---------- */
rule('Integrals and sums','Linearity','\\int(f+g)\\to\\int f+\\int g,\\quad\\int cf\\to c\\int f',e=>{if(e.t!=='int'&&e.t!=='sum')return null;const[b,x]=e.a,W=y=>({...e,a:[y,...e.a.slice(1)]});
 if(b.t==='add')return{n:'Linearity: split the '+(e.t==='int'?'integral':'sum'),res:add(...b.a.map(W))};if(b.t==='mul'){const c=b.a.filter(y=>!dep(y,x)),r=b.a.filter(y=>dep(y,x));if(c.length&&!c.some(op))return{n:'Constant factor out',res:mul(...c,W(M(r)))}}
 if(b.t==='frac'&&!dep(b.a[1],x))return{n:'Constant denominator out',res:frac(W(b.a[0]),b.a[1])};return null});
rule('Integrals and sums','Integrate with the table','\\int x^n\\to\\tfrac{x^{n+1}}{n+1},\\ \\int e^{ax}\\to\\tfrac{e^{ax}}{a},\\ \\int\\tfrac1x\\to\\ln|x|',e=>{if(e.t!=='int')return null;const[b,x,lo,hi]=e.a,F=antider(b,x,C);if(!F)return null;const Ft=t_(F);
 if(!lo)return{n:'Antiderivative (constant of integration omitted)',res:Ft};return{n:'Antiderivative, to be evaluated at the limits',res:fn('eval',Ft,x,lo,hi)}});
rule('Integrals and sums','Evaluate at the limits','\\left[F\\right]_a^b\\to F(b)-F(a)',e=>{if(!isFn(e,'eval'))return null;const[F,x,lo,hi]=e.a,inf=y=>any(y,z=>z.t==='sym'&&z.name==='oo'),at=y=>subs(F,x,y);
 if(!inf(lo)&&!inf(hi)){const r=t_(add(at(hi),neg(at(lo))));return bad(r)?null:r}
 return[{n:'Boundary term vanishes',res:inf(lo)&&inf(hi)?ZERO:inf(hi)?t_(neg(at(lo))):t_(at(hi)),cond:[T(F)+'\\to 0'+txt(' as ')+T(x)+'\\to'+(inf(lo)&&inf(hi)?'\\pm':'')+'\\infty']}]});
rule('Integrals and sums','Integrate by parts','\\int u\\,\\mathrm dv\\to uv-\\int v\\,\\mathrm du',e=>{if(e.t!=='int')return null;const[b,x,lo,hi]=e.a,fs=facs(b),out=[];if(fs.some(op))return null;
 const cand=fs.map((u,i)=>[u,M(fs.filter((_,k)=>k!==i))]);if(fs.length===1)cand[0]=[b,ONE];
 for(const[u,dv]of cand){if(!dep(u,x))continue;const v=antider(dv,x,C);if(!v)continue;const vt=t_(v),uv=mul(u,vt),rest={...e,a:[t_(mul(vt,diff(u,x,C))),...e.a.slice(1)]};out.push({n:'Integrate by parts with u = '+A.str(u),res:add(lo?fn('eval',uv,x,lo,hi):uv,neg(rest))})}return out});
rule('Integrals and sums','Substitution…','\\int f(g(x))g\'(x)\\,\\mathrm dx\\to\\int f(u)\\,\\mathrm du',e=>e.t!=='int'?null:{ask:'New variable, as u = g('+A.str(e.a[1])+')',def:'u = ',make:q=>{if(q.t!=='eq'||q.a[0].t!=='sym')return null;const[u,g]=q.a,[b,x,lo,hi]=e.a,gp=t_(diff(g,x,C));if(isNum(gp,0))return null;
  let nb=t_(frac(b,gp));const c=nb.t==='frac'&&cancelFr(nb);if(c)nb=c.res;nb=replaceCk(nb,g,u)||nb;if(dep(nb,x)){const L=linear(g,x,C);if(!L)return null;nb=t_(subs(nb,x,frac(add(u,neg(t_(subs(g,x,ZERO)))),L)))}if(dep(nb,x))return null;
  return{res:{t:'int',a:lo?[nb,u,t_(subs(g,x,lo)),t_(subs(g,x,hi))]:[nb,u]},cond:[T(u)+'='+T(g)+',\\ '+A.DD+T(u)+'='+T(mul(gp,fn('d',x)))]}}});
rule('Integrals and sums','Fubini: exchange the order','\\int\\!\\!\\int f\\,\\mathrm dx\\,\\mathrm dy\\to\\int\\!\\!\\int f\\,\\mathrm dy\\,\\mathrm dx',e=>{if((e.t!=='int'&&e.t!=='sum')||(e.a[0].t!=='int'&&e.a[0].t!=='sum'))return null;const inn=e.a[0];
 if(inn.a.slice(2).some(y=>dep(y,e.a[1]))||e.a.slice(2).some(y=>dep(y,inn.a[1])))return null;const both=e.t==='int'&&inn.t==='int';
 return{n:both?'Fubini’s theorem: exchange the order of integration':'Exchange the order of summation and integration',res:{...inn,a:[{...e,a:[inn.a[0],...e.a.slice(1)]},...inn.a.slice(1)]},cond:[both?txt('Fubini: the integrand is absolutely integrable over the product domain'):txt('the double sum/integral converges absolutely')]}});
rule('Integrals and sums','Dirac delta','\\int f(x)\\,\\delta(x-a)\\,\\mathrm dx\\to f(a),\\qquad\\delta(cx)\\to\\tfrac{\\delta(x)}{|c|}',e=>{if(e.t==='int'){const[b,x,lo,hi]=e.a,fs=facs(b),i=fs.findIndex(f=>isFn(f,'dirac')&&dep(f,x));if(i<0)return null;const u=fs[i].a[0],L=linear(u,x,C);if(!L||!(isNum(L,1)||isNum(L,-1)))return null;
   const a=t_(mul(N(-L.n),subs(u,x,ZERO))),rest=M(fs.filter((_,k)=>k!==i)),k=fs[i].d||0,cond=lo&&!(any(lo,z=>z.name==='oo')&&any(hi,z=>z.name==='oo'))?[T(lo)+'<'+T(a)+'<'+T(hi)]:[];
   let r=rest;for(let j=0;j<k;j++)r=diff(r,x,C);return{n:k?'Sifting with a derivative of δ (integrate by parts)':'Sifting property of the Dirac delta',res:s_(mul(N(k%2?-1:1),N(L.n<0&&k%2?-1:1),t_(subs(r,x,a)))),cond}}
 if(isFn(e,'dirac')&&!e.d){const u=e.a[0],[c,r]=split(u);if(u.t==='mul'&&!isNum(c,1))return{n:'Scaling of the Dirac delta',res:frac(fn('dirac',r),N(Math.abs(c.n),c.d))}}return null});
rule('Integrals and sums','Gaussian integral','\\int_{-\\infty}^{\\infty}e^{-ax^2+bx}\\,\\mathrm dx\\to\\sqrt{\\tfrac{\\pi}{a}}\\,e^{b^2/4a}',e=>{if(e.t!=='int'||e.a.length<4||!isFn(e.a[0],'exp')||key(e.a[2])!==key(s_(neg(OO)))||key(e.a[3])!==key(OO))return null;const c=polyCoeffs(e.a[0].a[0],e.a[1],2);if(!c||isNum(c[2],0))return null;
 const a=t_(neg(c[2])),r=pow(frac(PI,a),HALF),ex=ratsimp(t_(add(c[0],frac(sq(c[1]),mul(N(4),a))))).res;return{res:isNum(ex,0)?r:mul(r,fn('exp',ex)),cond:positive(a,C)?[]:[(real(a,C)?'':'\\operatorname{Re}')+T(a)+'>0']}});
rule('Integrals and sums','Fundamental theorem','\\int_a^bf\'(x)\\,\\mathrm dx\\to f(b)-f(a)',e=>{if(e.t!=='int'||e.a[0].t!=='der'||key(e.a[0].a[1])!==key(e.a[1]))return null;const F=e.a[0].a[0];return e.a.length>2?fn('eval',F,e.a[1],e.a[2],e.a[3]):F});
rule('Integrals and sums','Reverse the limits','\\int_a^b\\to-\\int_b^a',e=>e.t==='int'&&e.a.length>2?neg({...e,a:[e.a[0],e.a[1],e.a[3],e.a[2]]}):null);
rule('Integrals and sums','Rename the bound variable…','\\int f(x)\\,\\mathrm dx\\to\\int f(t)\\,\\mathrm dt',e=>(e.t==='int'||e.t==='sum')?{ask:'New name for '+A.str(e.a[1]),def:'t',make:u=>u.t==='sym'&&!dep(e.a[0],u)?{...e,a:[subs(e.a[0],e.a[1],u),u,...e.a.slice(2)]}:null}:null);
rule('Integrals and sums','Geometric series','\\sum_{n=0}^{\\infty}r^n\\to\\frac{1}{1-r},\\ |r|<1',e=>{if(e.t!=='sum'||e.a[0].t!=='pow'||key(e.a[0].a[1])!==key(e.a[1])||dep(e.a[0].a[0],e.a[1])||!isNum(e.a[2],0))return null;const r=e.a[0].a[0];
 return key(e.a[3])===key(OO)?{res:frac(ONE,add(ONE,neg(r))),cond:['\\left|'+T(r)+'\\right|<1']}:{res:frac(add(ONE,neg(pow(r,add(e.a[3],ONE)))),add(ONE,neg(r))),cond:[T(r)+'\\neq 1']}});

/* ---------- Series and limits ---------- */
const infs=e=>symsIn(e).filter(v=>fld(C,v.name)==='infinitesimal');
function truncate(e,v,n){const ex=t_(expandAll(e,C)),keep=[];let dropped=false;
 for(const t of terms(ex)){let d=0,ok=true;if(isFn(t,'O')){dropped=true;continue}for(const f of facs(t)){if(key(f)===key(v))d++;else if(f.t==='pow'&&key(f.a[0])===key(v)&&isInt(f.a[1]))d+=f.a[1].n;else if(isFn(f,'O')&&dep(f,v)){d=1e9}else if(dep(f,v))ok=false}
  if(ok&&d>n)dropped=true;else keep.push(t)}return dropped?{res:Sm(keep),cond:['\\mathcal{O}\\left('+T(pow(v,N(n+1)))+'\\right)\\to 0']}:null}
rule('Series and limits','Taylor expansion…','f(x)\\to f(a)+f\'(a)(x-a)+\\tfrac12f\'\'(a)(x-a)^2+\\mathcal O\\left((x-a)^3\\right)',e=>{if(e.t==='eq')return null;const vs=symsIn(e);if(!vs.length)return null;const v0=(infs(e)[0]||vs[0]).name;
 return{ask:'Variable, point, order',def:v0+', 0, 2',raw:1,make:s=>{const[v,a,n]=s.split(',').map(x=>x.trim());const r=taylor(e,A.parse(v,C),A.parse(a||'0',C),parseInt(n||'2',10),C);return r&&{res:r,n:'Taylor expansion in '+v+' about '+(a||'0')+' to order '+(n||2)}}}});
rule('Series and limits','Expand to first order in an infinitesimal','f(x+\\epsilon)\\to f(x)+\\epsilon f\'(x)+\\mathcal O(\\epsilon^2)',e=>e.t==='eq'?null:infs(e).map(v=>{const r=taylor(e,v,ZERO,1,C);return r&&{n:'Expand to first order in the infinitesimal '+v.name,res:r}}).filter(Boolean));
rule('Series and limits','Neglect higher-order terms','a+b\\epsilon+c\\epsilon^2\\to a+b\\epsilon',e=>{if(e.t==='eq')return null;const out=[];for(const v of infs(e))for(const n of[1,2]){const r=truncate(e,v,n);if(r)out.push({...r,n:'Keep terms up to order '+n+' in '+v.name})}
 const vs=symsIn(e);if(vs.length)out.push({ask:'Truncate in (variable, highest order kept)',def:vs[0].name+', 1',raw:1,make:s=>{const[v,n]=s.split(',').map(x=>x.trim());return truncate(e,A.parse(v,C),parseInt(n||'1',10))}});return out});
rule('Series and limits','Absorb the divisor into the order term','\\frac{\\mathcal O(\\epsilon^3)}{\\epsilon}\\to\\mathcal O(\\epsilon^2)',e=>{if(e.t!=='frac'||!isFn(e.a[0],'O')||op(e.a[1]))return null;const r=ratsimp(frac(e.a[0].a[0],e.a[1])).res;return{res:fn('O',r)}});
rule('Series and limits','Take the limit','\\lim_{x\\to a}f(x)\\to f(a)',e=>{if(e.t!=='lim')return null;const[b,v,a]=e.a,noO=y=>A.any(y,z=>isFn(z,'O'))?t_(map(y,function g(z){return isFn(z,'O')&&isNum(t_(subs(z.a[0],v,a)),0)?ZERO:map(z,g)})):y;
 const tries=[b,t_(b),t_(expandAll(b,C))];for(let y of tries){for(let k=0;k<3;k++){const r=noO(t_(subs(y,v,a)));if(!bad(r)&&!(any(r,z=>z.t==='frac'&&isNum(t_(z.a[1]),0))))return{n:'Limit by direct substitution',res:r};
   const fr=y.t==='frac'?cancelFr({t:'frac',a:[t_(expandAll(y.a[0],C)),y.a[1]]}):null;if(!fr)break;y=t_(expandAll(fr.res,C));}}
 if(b.t==='frac'&&isNum(t_(subs(b.a[0],v,a)),0)&&isNum(t_(subs(b.a[1],v,a)),0))return{n:'L’Hôpital’s rule (0/0)',res:{...e,a:[frac(t_(diff(b.a[0],v,C)),t_(diff(b.a[1],v,C))),v,a]}};return null});
rule('Series and limits','Exchange limit and integral','\\lim\\int f\\to\\int\\lim f',e=>e.t==='lim'&&(e.a[0].t==='int'||e.a[0].t==='sum')&&!e.a[0].a.slice(2).some(y=>dep(y,e.a[1]))?{res:{...e.a[0],a:[{...e,a:[e.a[0].a[0],e.a[1],e.a[2]]},...e.a[0].a.slice(1)]},cond:[txt('dominated convergence: the limit may pass inside')]}:null);

/* ---------- Functional derivative ---------- */
rule('Functional derivative','Definition as a limit','\\frac{\\delta F}{\\delta f(y)}\\to\\lim_{\\epsilon\\to0}\\frac{F[f+\\epsilon\\,\\delta(x-y)]-F[f]}{\\epsilon}',e=>{if(e.t!=='fder'||e.a[1].t!=='fn')return null;const[F,t]=e.a,y=t.a[0],eps=S('epsilon');
 const go=x=>x.t==='fn'&&x.user&&x.name===t.name&&x.a.length===1?add(x,mul(eps,{t:'fn',name:'dirac',a:[s_(add(x.a[0],neg(y)))],...(x.d?{d:x.d}:{})})):map(x,go),Fp=go(F);if(key(Fp)===key(F))return{n:'The functional does not depend on '+t.name,res:ZERO};
 return{res:{t:'lim',a:[frac(add(Fp,neg(F)),eps),eps,ZERO]},assume:{epsilon:{field:'infinitesimal'}}}});
rule('Functional derivative','Shortcut rules','\\frac{\\delta f(x)}{\\delta f(y)}\\to\\delta(x-y),\\quad\\frac{\\delta}{\\delta f(y)}\\int G\\,\\mathrm dx\\to\\int\\frac{\\delta G}{\\delta f(y)}\\,\\mathrm dx',e=>{if(e.t!=='fder'||e.a[1].t!=='fn')return null;const[F,t]=e.a,y=t.a[0],W=x=>({t:'fder',a:[x,t]});
 if(F.t==='fn'&&F.user&&F.name===t.name&&!F.d)return{n:'δf(x)/δf(y) = δ(x − y)',res:fn('dirac',s_(add(F.a[0],neg(y))))};if(F.t==='add')return{n:'Linearity',res:map(F,W)};if(F.t==='int'||F.t==='sum')return{n:'Functional derivative passes inside the integral',res:{...F,a:[W(F.a[0]),...F.a.slice(1)]}};
 const occ=[];any(F,x=>{if(x.t==='fn'&&x.user&&x.name===t.name&&!x.d&&!occ.some(o=>key(o)===key(x)))occ.push(x);return false});if(!occ.length||any(F,x=>x.t==='fn'&&x.user&&x.name===t.name&&x.d))return null;
 return{n:'Chain rule: differentiate pointwise, then δf(x)/δf(y) = δ(x − y)',res:add(...occ.map(o=>{const tmp=S('\u0003'),d=t_(subs(diff(subs(F,o,tmp),tmp,C),tmp,o));return mul(d,fn('dirac',s_(add(o.a[0],neg(y)))))}))}});

/* ---------- Fourier transform (convention: F[f](k) = ∫ f(x) e^{-ikx} dx) ---------- */
function ftStep(e){const[b,x,k]=e.a,F=y=>fn('FT',y,x,k),dp=y=>dep(y,x);
 if(!dp(b))return{n:'Transform of a constant: 2π δ(k)',res:mul(TWO,PI,b,fn('dirac',k))};
 if(b.t==='add')return{n:'Fourier transform is linear',res:map(b,F)};if(isFn(b,'IFT')&&key(b.a[1])===key(k)&&key(b.a[2])===key(x))return{n:'Fourier inversion',res:b.a[0]};
 if(b.t==='der')return key(b.a[1])===key(x)?{n:'Derivative rule: ∂ₓ → ik',res:mul(I,k,F(b.a[0])),cond:[T(b.a[0])+'\\to 0'+txt(' as ')+T(x)+'\\to\\pm\\infty']}:{n:'A derivative in another variable passes through',res:{...b,a:[F(b.a[0]),b.a[1]]}};
 if(isFn(b,'dirac')){const L=linear(b.a[0],x,C);if(L&&isNum(L,1)&&!b.d)return{n:'Transform of a delta function',res:fn('exp',s_(mul(N(-1),I,k,t_(neg(subs(b.a[0],x,ZERO))))))}}
 if(isFn(b,'exp')){const c=polyCoeffs(b.a[0],x,2);if(c&&!isNum(c[2],0)&&isNum(c[1],0)){const a=t_(neg(c[2]));return{n:'Transform of a Gaussian',res:M([pow(frac(PI,a),HALF),fn('exp',t_(add(c[0],neg(frac(sq(k),mul(N(4),a))))))]),cond:positive(a,C)?[]:[T(a)+'>0']}}}
 if(b.t==='fn'&&b.user&&b.a.length===1&&b.a[0].t==='add'){const L=linear(b.a[0],x,C);if(L&&isNum(L,1)){const a=t_(neg(subs(b.a[0],x,ZERO)));return{n:'Shift theorem',res:mul(fn('exp',s_(mul(N(-1),I,k,a))),F({...b,a:[x]}))}}}
 if(b.t==='mul'){const c=b.a.filter(y=>!dp(y)),r=b.a.filter(dp);if(c.length&&!c.some(op))return{n:'Constant factor out of the transform',res:mul(...c,F(M(r)))};
  const ix=b.a.findIndex(y=>key(y)===key(x));if(ix>=0)return{n:'Multiplication by x becomes i ∂/∂k',res:mul(I,{t:'der',a:[F(M(b.a.filter((_,j)=>j!==ix))),k]})};
  const ie=b.a.findIndex(y=>isFn(y,'exp')&&linear(y.a[0],x,C)&&any(y.a[0],z=>z.name==='I')&&isNum(t_(subs(y.a[0],x,ZERO)),0));
  if(ie>=0){const q=t_(frac(linear(b.a[ie].a[0],x,C),I));return{n:'Modulation shifts the wavenumber',res:fn('FT',M(b.a.filter((_,j)=>j!==ie)),x,t_(add(k,neg(t_(expandAll(q,C))))))}}
  if(b.a.length===2){const q=S('q');return{n:'Convolution theorem: a product becomes a convolution',res:mul(frac(ONE,mul(TWO,PI)),{t:'int',a:[mul(fn('FT',b.a[0],x,q),fn('FT',b.a[1],x,s_(add(k,neg(q))))),q,s_(neg(OO)),OO]})}}}return null}
rule('Fourier transform','Transform one step','\\mathcal F[f\']\\to ik\\,\\mathcal F[f],\\quad\\mathcal F[xf]\\to i\\,\\partial_k\\mathcal F[f],\\quad\\mathcal F[\\delta(x-a)]\\to e^{-ika}',e=>isFn(e,'FT')?ftStep(e):isFn(e,'IFT')&&isFn(e.a[0],'FT')&&key(e.a[0].a[2])===key(e.a[1])?{n:'Fourier inversion',res:subs(e.a[0].a[0],e.a[0].a[1],e.a[2])}:null);
rule('Fourier transform','Write out the definition','\\mathcal F_{x\\to k}[f]\\to\\int_{-\\infty}^{\\infty}f(x)\\,e^{-ikx}\\,\\mathrm dx',e=>{if(e.t!=='fn')return null;const[b,x,k]=e.a,lim=[s_(neg(OO)),OO];
 if(e.name==='FT')return{t:'int',a:[mul(b,fn('exp',s_(mul(N(-1),I,k,x)))),x,...lim]};if(e.name==='IFT')return mul(frac(ONE,mul(TWO,PI)),{t:'int',a:[mul(b,fn('exp',mul(I,x,k))),x,...lim]});return null});

/* ---------- Equation (whole line) ---------- */
const both=(f)=>r=>eq(f(r.a[0]),f(r.a[1]));
rule('Equation','Swap the two sides','a=b\\to b=a',r=>r.t==='eq'?eq(r.a[1],r.a[0]):null,1);
rule('Equation','Bring everything to the left','a=b\\to a-b=0',r=>r.t==='eq'&&!isNum(r.a[1],0)?eq(add(r.a[0],neg(r.a[1])),ZERO):null,1);
rule('Equation','Add to both sides…','a=b\\to a+c=b+c',r=>r.t==='eq'?{ask:'Term to add to both sides',def:'',make:c=>both(x=>add(x,c))(r)}:null,1);
rule('Equation','Multiply both sides by…','a=b\\to ca=cb',r=>r.t==='eq'?{ask:'Factor (applied from the left)',def:'',make:c=>both(x=>mul(c,x))(r)}:null,1);
rule('Equation','Divide both sides by…','a=b\\to\\tfrac ac=\\tfrac bc,\\ c\\neq0',r=>r.t==='eq'?{ask:'Divisor',def:'',make:c=>({res:both(x=>frac(x,c))(r),cond:c.t==='num'?[]:[ne0(c)]})}:null,1);
rule('Equation','Square both sides','a=b\\to a^2=b^2',r=>r.t==='eq'?both(sq)(r):null,1);
rule('Equation','Take the square root of both sides','a=b\\to\\sqrt a=\\sqrt b',r=>r.t==='eq'?{res:both(x=>pow(x,HALF))(r),cond:[T(r.a[0])+'\\geq 0']}:null,1);
rule('Equation','Exponential / logarithm of both sides','a=b\\to e^a=e^b,\\quad\\ln a=\\ln b',r=>r.t==='eq'?[{n:'Exponentiate both sides',res:both(x=>fn('exp',x))(r)},{n:'Take the logarithm of both sides',res:both(x=>fn('log',x))(r),cond:[T(r.a[0])+'>0']}]:null,1);
rule('Equation','Differentiate both sides…','a=b\\to\\tfrac{\\mathrm da}{\\mathrm dx}=\\tfrac{\\mathrm db}{\\mathrm dx}\\ \\text{(implicit differentiation)}',r=>{if(r.t!=='eq')return null;const vs=symsIn(r);return{ask:'Differentiate with respect to (write "x; y" to treat y as a function of x)',def:(vs.find(v=>v.name==='x')||vs[0]||S('x')).name,raw:1,make:s=>{const[v,...fs]=s.split(/[;,]/).map(x=>x.trim()).filter(Boolean),assume={};
  for(const f of fs)assume[f]={...(C.assume[f]||{}),dep:[...new Set([...((C.assume[f]||{}).dep||[]),v])]};const C0=C;C={...C,assume:{...C.assume,...assume}};const V=A.parse(v,C),D=x=>({t:'der',a:[x,V],...(V.t==='idx'?{p:1}:{})});C=C0;
  return{res:both(D)(r),assume,n:fs.length?'Differentiate both sides implicitly, with '+fs.join(', ')+' depending on '+v:'Differentiate both sides with respect to '+v}}}},1);
rule('Equation','Integrate both sides…','a=b\\to\\int a\\,\\mathrm dx=\\int b\\,\\mathrm dx',r=>r.t==='eq'?{ask:'Variable, or "variable, lower, upper"',def:'x',raw:1,make:s=>{const a=s.split(',').map(x=>A.parse(x.trim(),C));return a.length===1||a.length===3?both(x=>({t:'int',a:[x,...a]}))(r):null}}:null,1);
rule('Equation','Take the differential of both sides','a=b\\to\\mathrm da=\\mathrm db',r=>r.t==='eq'?both(x=>fn('d',x))(r):null,1);
rule('Equation','Fourier transform both sides…','a=b\\to\\mathcal F[a]=\\mathcal F[b]',r=>r.t==='eq'?{ask:'Variable and its conjugate (x, k)',def:'x, k',raw:1,make:s=>{const[x,k]=s.split(',').map(y=>A.parse(y.trim(),C));return x&&k?both(y=>fn('FT',y,x,k))(r):null}}:null,1);
rule('Equation','Hermitian conjugate of both sides','A=B\\to A^\\dagger=B^\\dagger',r=>r.t==='eq'&&op(r)?both(x=>fn('dag',x))(r):null,1);
rule('Equation','Solve for the selected quantity','ax+b=c\\to x=\\tfrac{c-b}{a},\\ a\\neq0',(e,K)=>{const r=isolate(K.root,K.path);return r&&{...r,whole:1}});
rule('Equation','Move to the other side','a+b=c\\to a=c-b',(e,K)=>{const r=moveAcross(K.root,K.path);return r&&{...r,whole:1}});

/* ---------- public API ---------- */
function norm(o,r,K,g){const list=Array.isArray(o)?o:[o],out=[];
 for(let x of list){if(!x)continue;if(x.t)x={res:x};const base={g,n:x.n||r.n,cond:x.cond||[],assume:x.assume};
  const fin=y=>{if(!y)return null;if(y.t)y={res:y};if(!y.res)return null;const up=y.up||x.up,whole=y.whole||x.whole||r.line,path=up?K.path.slice(0,-1):K.path,local=simpRoot(y.res,C),root=whole?local:simpRoot(put(K.root,path,local),C);
   if(key(root)===key(K.root))return null;return{...base,n:y.n||base.n,cond:(y.cond||base.cond).filter((c,i,a)=>a.indexOf(c)===i),assume:y.assume||base.assume,res:root,local}};
  if(x.ask)out.push({...base,ask:x.ask,def:x.def||'',make:s=>{let v=s;if(!x.raw){v=A.parse(s,C)}C=K.C;return fin(x.make(v))}});else{const f=fin(x);if(f)out.push(f)}}
 return out}
/* ---- distributions (generalized functions) ---- */
rule('Distributions','A factor next to δ is sampled at its support','f(x)\\,\\delta(x-a)\\to f(a)\\,\\delta(x-a)',e=>{if(e.t!=='mul')return null;const fs=facs(e),i=fs.findIndex(f=>isFn(f,'dirac')&&!f.d);if(i<0)return null;const u=fs[i].a[0],xs=[...A.syms(u)].map(n=>S(n)).filter(x=>{const L=linear(u,x,C);return L&&(isNum(L,1)||isNum(L,-1))});
 for(const x of xs){const L=linear(u,x,C),a=t_(mul(N(-L.n),subs(u,x,ZERO)));if(dep(a,x))continue;const rest=fs.filter((_,k)=>k!==i);if(!rest.some(f=>dep(f,x)&&!op(f)))continue;return s_(mul(...rest.map(f=>op(f)?f:t_(subs(f,x,a))),fs[i]))}return null});
rule('Distributions','The Dirac delta is even','\\delta(-x)\\to\\delta(x)',e=>isFn(e,'dirac')&&!e.d&&negc(e.a[0])?fn('dirac',s_(neg(e.a[0]))):null);
rule('Distributions','Derivative of the step function','\\tfrac{\\mathrm d}{\\mathrm dx}\\theta(x-a)\\to\\delta(x-a)',e=>{if(e.t!=='der'||!isFn(e.a[0],'step'))return null;const u=e.a[0].a[0],L=linear(u,e.a[1],C);return L?s_(mul(L,fn('dirac',u))):null});
rule('Distributions','Delta of a function: one term per simple zero','\\delta(g(x))\\to\\sum_i\\frac{\\delta(x-x_i)}{|g\'(x_i)|},\\quad g(x)=x^2-a^2',e=>{if(!isFn(e,'dirac')||e.d)return null;const u=e.a[0];for(const n of A.syms(u)){const x=S(n),c=polyCoeffs(u,x,2);if(!c||isNum(c[2],0)||!isNum(c[1],0))continue;
  /* g = c2 x^2 + c0 with zeros at ±r, r = sqrt(−c0/c2); |g'(±r)| = 2|c2| r */const r2=t_(neg(frac(c[0],c[2])));if(dep(r2,x))continue;const r=pow(r2,N(1,2));return{res:frac(add(fn('dirac',add(x,neg(r))),fn('dirac',add(x,r))),mul(TWO,fn('abs',c[2]),r)),cond:[T(r2)+'>0']}}return null});
/* ---- combinatorics ---- */
{const fac=x=>fn('factorial',x),bin=(n,k)=>fn('binom',n,k),small=x=>x.t==='num'&&x.d===1&&x.n>=0&&x.n<=20;
 rule('Combinatorics','Evaluate the factorial or binomial coefficient','5!\\to120,\\quad\\binom{5}{2}\\to10',e=>{if(isFn(e,'factorial')&&small(e.a[0])){let r=1;for(let k=2;k<=e.a[0].n;k++)r*=k;return N(r)}
  if(isFn(e,'binom')&&e.a.length===2&&small(e.a[0])&&small(e.a[1])&&e.a[1].n<=e.a[0].n){let r=1;for(let k=1;k<=e.a[1].n;k++)r=r*(e.a[0].n-k+1)/k;return N(Math.round(r))}return null});
 rule('Combinatorics','Peel one factor off the factorial','n!\\to n\\,(n-1)!',e=>isFn(e,'factorial')&&!small(e.a[0])?{res:mul(e.a[0],fac(t_(add(e.a[0],N(-1))))),cond:[T(e.a[0])+'\\geq 1']}:null);
 rule('Combinatorics','Binomial coefficient in factorials','\\binom{n}{k}\\to\\frac{n!}{k!\\,(n-k)!}',e=>isFn(e,'binom')&&e.a.length===2?frac(fac(e.a[0]),mul(fac(e.a[1]),fac(t_(add(e.a[0],neg(e.a[1])))))):null);
 rule('Combinatorics','Symmetry of the binomial coefficient','\\binom{n}{k}\\to\\binom{n}{n-k}',e=>isFn(e,'binom')&&e.a.length===2?bin(e.a[0],t_(add(e.a[0],neg(e.a[1])))):null);
 rule('Combinatorics','Pascal\'s rule','\\binom{n}{k}\\to\\binom{n-1}{k-1}+\\binom{n-1}{k}',e=>{if(!isFn(e,'binom')||e.a.length!==2)return null;const n1=t_(add(e.a[0],N(-1)));return add(bin(n1,t_(add(e.a[1],N(-1)))),bin(n1,e.a[1]))});
 rule('Combinatorics','Stirling\'s formula','\\ln n!\\to n\\ln n-n,\\qquad n!\\to\\sqrt{2\\pi n}\\,\\left(\\tfrac ne\\right)^{n}',e=>{if(isFn(e,'log')&&isFn(e.a[0],'factorial')){const n=e.a[0].a[0];return{res:add(mul(n,fn('log',n)),neg(n)),cond:[T(n)+'\\gg 1']}}
  if(isFn(e,'factorial')&&!small(e.a[0])){const n=e.a[0];return{res:mul(pow(mul(TWO,PI,n),N(1,2)),pow(n,n),fn('exp',neg(n))),cond:[T(n)+'\\gg 1']}}return null});
 rule('Combinatorics','Binomial theorem','(a+b)^{n}\\to\\sum_{k=0}^{n}\\binom nk a^{k}b^{n-k}',(e,K)=>{if(e.t!=='pow'||e.a[0].t!=='add'||e.a[0].a.length!==2||e.a[1].t==='num')return null;const used=A.syms(K.root||e),kn=['k','j','m','l','r'].find(x=>!used.has(x));if(!kn)return null;const k=S(kn),[a,b]=e.a[0].a,n=e.a[1];
  return{res:{t:'sum',a:[mul(bin(n,k),pow(a,k),pow(b,add(n,neg(k)))),k,ZERO,n]},cond:[T(n)+'\\in\\mathbb{N}']}});}
/* ---- thermodynamics: derivatives at fixed variables ---- */
{const H=(x,y,z)=>({t:'der',a:[x,y],p:1,h:[z]}),one=e=>e.t==='der'&&e.h&&e.h.length===1,nm=x=>x.t==='sym'?(x.name==='p'?'P':x.name):null;
 /* from dU = T dS − P dV, dH = T dS + V dP, dF = −S dT − P dV, dG = −S dT + V dP */
 const MAX=[['T','V','S',-1,'P','S','V'],['T','P','S',1,'V','S','P'],['S','V','T',1,'P','T','V'],['S','P','T',-1,'V','T','P']];
 rule('Thermodynamics','Maxwell relation','\\left(\\frac{\\partial S}{\\partial V}\\right)_{T}\\to\\left(\\frac{\\partial P}{\\partial T}\\right)_{V}\\ \\ (\\mathrm dF=-S\\,\\mathrm dT-P\\,\\mathrm dV)',e=>{if(!one(e))return null;const[x,y]=e.a,z=e.h[0],k=[nm(x),nm(y),nm(z)],by={T:null,S:null,P:null,V:null};for(const q of[x,y,z])if(nm(q))by[nm(q)]=q;
  const sym=n=>by[n]||S(n==='P'&&[x,y,z].some(q=>q.t==='sym'&&q.name==='p')?'p':n);
  for(const[a,b,c,sg,d,f,g]of MAX){if(k[0]===a&&k[1]===b&&k[2]===c){const r=H(sym(d),sym(f),sym(g));return sg<0?neg(r):r}if(k[0]===d&&k[1]===f&&k[2]===g){const r=H(sym(a),sym(b),sym(c));return sg<0?neg(r):r}}return null});
 rule('Thermodynamics','Reciprocal of a derivative at fixed variable','\\left(\\frac{\\partial x}{\\partial y}\\right)_{z}\\to\\left[\\left(\\frac{\\partial y}{\\partial x}\\right)_{z}\\right]^{-1}',e=>one(e)&&(e.a[0].t==='sym'||e.a[0].t==='idx')?{res:frac(ONE,H(e.a[1],e.a[0],e.h[0])),cond:[T(H(e.a[1],e.a[0],e.h[0]))+'\\neq 0']}:null);
 rule('Thermodynamics','Cyclic (triple product) rule','\\left(\\frac{\\partial x}{\\partial y}\\right)_{z}\\to-\\left(\\frac{\\partial x}{\\partial z}\\right)_{y}\\left(\\frac{\\partial z}{\\partial y}\\right)_{x}',e=>one(e)&&(e.a[0].t==='sym'||e.a[0].t==='idx')?neg(mul(H(e.a[0],e.h[0],e.a[1]),H(e.h[0],e.a[1],e.a[0]))):null);
 rule('Thermodynamics','Chain rule through another variable','\\left(\\frac{\\partial x}{\\partial y}\\right)_{z}\\to\\left(\\frac{\\partial x}{\\partial w}\\right)_{z}\\left(\\frac{\\partial w}{\\partial y}\\right)_{z}',e=>one(e)?{ask:'Intermediate variable w',def:'T',make:w=>w&&mul(H(e.a[0],w,e.h[0]),H(w,e.a[1],e.h[0]))}:null);}
/* ---- curvature: the standard definitions, written out when the reader asks ---- */
{const GRK='alpha beta gamma lambda sigma rho kappa tau mu nu'.split(' ');
 const fresh=(K,e,n)=>{const used=new Set(indices(K.root||e)),ix=e.ix||[],greek=!ix.length||ix.some(i=>GRK.includes(i)),pool=greek?['lambda','sigma','rho','kappa','tau','alpha','beta','gamma','mu','nu']:['l','m','n','a','b','i','j','k'],o=[];for(const c of pool)if(!used.has(c)&&o.length<n)o.push(c);return o.length===n?o:null};
 const T=(name,...spec)=>{const ix=spec.map(x=>x.replace(/^\^/,'')),u=spec.map(x=>x[0]==='^'?1:0);return u.some(Boolean)?{t:'idx',name,ix,u}:{t:'idx',name,ix}};
 const Dn=(b,i)=>({t:'der',a:[b,X('x',i)],p:1});
 const pat=(e,name,u)=>e.t==='idx'&&e.name===name&&e.ix.length===u.length&&u.every((v,k)=>!!(e.u&&e.u[k])===!!v)&&new Set(e.ix).size===e.ix.length;
 const G=(a,b,c)=>T('Gamma','^'+a,b,c);
 rule('Curvature','Christoffel symbol in terms of the metric','\\Gamma^{\\lambda}{}_{\\mu\\nu}\\to\\tfrac12 g^{\\lambda\\sigma}\\left(\\partial_{\\mu}g_{\\sigma\\nu}+\\partial_{\\nu}g_{\\sigma\\mu}-\\partial_{\\sigma}g_{\\mu\\nu}\\right)',(e,K)=>{if(!pat(e,'Gamma',[1,0,0]))return null;const f=fresh(K,e,1);if(!f)return null;const[l,m,n]=e.ix,[s]=f;
  return mul(N(1,2),T('g','^'+l,'^'+s),add(Dn(T('g',s,n),m),Dn(T('g',s,m),n),neg(Dn(T('g',m,n),s))))});
 rule('Curvature','Riemann tensor in terms of the Christoffel symbols','R^{\\rho}{}_{\\sigma\\mu\\nu}\\to\\partial_{\\mu}\\Gamma^{\\rho}{}_{\\nu\\sigma}-\\partial_{\\nu}\\Gamma^{\\rho}{}_{\\mu\\sigma}+\\Gamma^{\\rho}{}_{\\mu\\lambda}\\Gamma^{\\lambda}{}_{\\nu\\sigma}-\\Gamma^{\\rho}{}_{\\nu\\lambda}\\Gamma^{\\lambda}{}_{\\mu\\sigma}',(e,K)=>{if(!pat(e,'R',[1,0,0,0]))return null;const f=fresh(K,e,1);if(!f)return null;const[r,sg,m,n]=e.ix,[l]=f;
  return add(Dn(G(r,n,sg),m),neg(Dn(G(r,m,sg),n)),mul(G(r,m,l),G(l,n,sg)),neg(mul(G(r,n,l),G(l,m,sg))))});
 rule('Curvature','Lower the first index of the Riemann tensor','R_{\\rho\\sigma\\mu\\nu}\\to g_{\\rho\\lambda}R^{\\lambda}{}_{\\sigma\\mu\\nu}',(e,K)=>{if(!pat(e,'R',[0,0,0,0]))return null;const f=fresh(K,e,1);if(!f)return null;const[r,sg,m,n]=e.ix;return mul(T('g',r,f[0]),T('R','^'+f[0],sg,m,n))});
 rule('Curvature','Ricci tensor as a contraction of the Riemann tensor','R_{\\mu\\nu}\\to R^{\\lambda}{}_{\\mu\\lambda\\nu}',(e,K)=>{if(!pat(e,'R',[0,0]))return null;const f=fresh(K,e,1);if(!f)return null;const[m,n]=e.ix;return T('R','^'+f[0],m,f[0],n)});
 /* the scalar R is read as the curvature scalar only in a line that already has curvature or the metric in it */
 rule('Curvature','Ricci scalar as the trace of the Ricci tensor','R\\to g^{\\mu\\nu}R_{\\mu\\nu}',(e,K)=>{if(e.t!=='sym'||e.name!=='R')return null;if(fld(C,'R')!=='tensor'&&!A.any(K.root,x=>x.t==='idx'&&(x.name==='g'||x.name==='R'||x.name==='Gamma'||x.name==='G'||x.name==='C')))return null;const f=fresh(K,e,2);if(!f)return null;return mul(T('g','^'+f[0],'^'+f[1]),T('R',f[0],f[1]))});
 rule('Curvature','Einstein tensor','G_{\\mu\\nu}\\to R_{\\mu\\nu}-\\tfrac12 g_{\\mu\\nu}R',e=>{if(!pat(e,'G',[0,0]))return null;const[m,n]=e.ix;return add(T('R',m,n),neg(mul(N(1,2),T('g',m,n),S('R'))))});
 rule('Curvature','Weyl tensor: the Riemann tensor with its traces removed','C_{\\rho\\sigma\\mu\\nu}\\to R_{\\rho\\sigma\\mu\\nu}-\\tfrac{1}{n-2}\\left(g_{\\rho\\mu}R_{\\sigma\\nu}-g_{\\rho\\nu}R_{\\sigma\\mu}-g_{\\sigma\\mu}R_{\\rho\\nu}+g_{\\sigma\\nu}R_{\\rho\\mu}\\right)+\\tfrac{R}{(n-1)(n-2)}\\left(g_{\\rho\\mu}g_{\\sigma\\nu}-g_{\\rho\\nu}g_{\\sigma\\mu}\\right)',e=>{if(!pat(e,'C',[0,0,0,0]))return null;const n=C.dim||4;if(n<3)return null;const[r,s,m,v]=e.ix,g=(a,b)=>T('g',a,b),Rc=(a,b)=>T('R',a,b);
  return add(T('R',r,s,m,v),neg(mul(N(1,n-2),add(mul(g(r,m),Rc(s,v)),neg(mul(g(r,v),Rc(s,m))),neg(mul(g(s,m),Rc(r,v))),mul(g(s,v),Rc(r,m))))),mul(N(1,(n-1)*(n-2)),S('R'),add(mul(g(r,m),g(s,v)),neg(mul(g(r,v),g(s,m))))))});
 rule('Curvature','Swap the symmetric indices','g_{\\mu\\nu}=g_{\\nu\\mu},\\ R_{\\mu\\nu}=R_{\\nu\\mu},\\ \\Gamma^{\\lambda}{}_{\\mu\\nu}=\\Gamma^{\\lambda}{}_{\\nu\\mu}',e=>{if(e.t!=='idx')return null;const sw=(a,b)=>{const ix=e.ix.slice();[ix[a],ix[b]]=[ix[b],ix[a]];return{...e,ix}};
  if((e.name==='g'||e.name==='eta'||e.name==='R'||e.name==='G')&&e.ix.length===2&&!!(e.u&&e.u[0])===!!(e.u&&e.u[1]))return sw(0,1);if(pat(e,'Gamma',[1,0,0]))return sw(1,2);return null});
 rule('Curvature','Antisymmetry of the Riemann tensor in its last two indices','R^{\\rho}{}_{\\sigma\\mu\\nu}=-R^{\\rho}{}_{\\sigma\\nu\\mu}',e=>{if(!(pat(e,'R',[1,0,0,0])||pat(e,'R',[0,0,0,0])))return null;const ix=e.ix.slice();[ix[2],ix[3]]=[ix[3],ix[2]];return neg({...e,ix})});}
A.options=function(root,path,K){C=K.C;const e=get(root,path),parent=path.length?get(root,path.slice(0,-1)):null,KK={...K,root,path,parent,i:path[path.length-1]},out=[];
 for(const r of R){let o;try{o=r.line?r.f(root,KK):r.f(e,KK)}catch(err){o=null}if(o)out.push(...norm(o,r,KK,r.g))}
 for(const q of K.eqs||[]){if(q.e.t!=='eq')continue;const[l,rr]=q.e.a;for(const[f,t,nm]of[[l,rr,'Substitute '+q.label],[rr,l,'Use '+q.label+' in reverse']]){if(f.t==='num')continue;const r2=replaceCk(e,f,t);if(r2)out.push(...norm({n:nm,res:r2},{n:nm},KK,'Definitions and earlier results'))}}
 if(A.matrixRules)for(const r of A.matrixRules){let o;try{o=r.f(e,KK)}catch(err){o=null}if(o)out.push(...norm(o,r,KK,r.g))}
 const seen=new Set();return out.filter(o=>o.ask||!seen.has(o.n+key(o.res))&&seen.add(o.n+key(o.res)))};
A.subst=function(root,dp,q,K){C=K.C;const e=get(root,dp),out=[];if(q.t!=='eq')return out;const[l,r]=q.a;
 for(const[f,t,nm]of[[l,r,'Substitute the definition'],[r,l,'Fold back into the defined symbol']]){if(f.t==='num')continue;const r2=replaceCk(e,f,t);if(r2)out.push({n:nm,cond:[],res:simpRoot(put(root,dp,r2),C)})}return out};
A.groupSel=function(root,paths,K){C=K.C;const pp=paths[0].slice(0,-1),p=get(root,pp);if(p.t!=='add'&&p.t!=='mul')return null;const ix=paths.map(q=>q[q.length-1]).sort((a,b)=>a-b);if(ix.length<2||ix.length>=p.a.length)return null;
 if(p.t==='mul'&&ix.some((j,k)=>k&&j!==ix[k-1]+1)){const sel=ix.map(j=>p.a[j]);for(let j=ix[0];j<=ix[ix.length-1];j++)if(!ix.includes(j)&&sel.some(s=>!commute(s,p.a[j],C)))return null}
 const a=[];p.a.forEach((x,j)=>{if(j===ix[0])a.push(par({t:p.t,a:ix.map(k=>p.a[k])}));if(!ix.includes(j))a.push(x)});return{root:put(root,pp,{t:p.t,a}),path:pp.concat([ix[0],0])}};
const anc=(p,q)=>p.length<=q.length&&p.every((x,i)=>x===q[i]);
A.drag=function(root,sp,dp,side,K){C=K.C;const out=[],s=get(root,sp),d=get(root,dp),push=(n,res,cond)=>{if(!res)return;const r=simpRoot(res,C);if(key(r)!==key(root)&&!out.some(o=>key(o.res)===key(r)))out.push({n,res:r,cond:cond||[]})};
 if(sp.join('.')===dp.join('.'))return out;
 if(anc(sp,dp)&&sp.length<dp.length){let o=null;if(s.t==='der')o=derStep(s);else if(s.t==='int'||s.t==='sum'){const r=R.find(r=>r.n.startsWith('Fubini')).f(s);o=r||R.find(r=>r.n==='Linearity').f(s)}else if(isFn(s,'FT'))o=ftStep(s);else if(s.t==='fder')o=R.find(r=>r.n==='Definition as a limit').f(s);else if(s.t==='lim')o=R.find(r=>r.n==='Take the limit').f(s);else if(s.t==='comm')o={n:'Write out the commutator',res:add(mul(s.a[0],s.a[1]),neg(mul(s.a[1],s.a[0])))};
  if(o){if(o.assume)out.assume=o.assume;push(o.n||'Apply',put(root,sp,o.res),o.cond)}return out}
 if(!sp.length)return out;
 if(root.t==='eq'&&sp[0]!==dp[0]&&dp.length){const m=moveAcross(root,sp);if(m)push(m.n,m.res,m.cond)}
 let cp=0;while(cp<sp.length&&cp<dp.length&&sp[cp]===dp[cp])cp++;const pp=sp.slice(0,cp),P=get(root,pp);
 if(P.t==='frac'&&sp.length>cp&&dp.length>cp){const b=be(s)[0],r=cancelFr(P,ck(b.t==='num'?s:(be(s)[1].t==='num'?b:s),C));if(r)push('Cancel the common factor',put(root,pp,r.res),r.cond)}
 /* nested fractions: equal factors that sit on opposite sides of the overall fraction cancel, however deep.
     Each step into a denominator flips the side; the path may pass only through products and fractions. */
  if((P.t==='frac'||P.t==='mul')&&sp.length>cp&&dp.length>cp&&!op(s)&&ck(s,C)===ck(d,C)&&!isNum(s,1)&&!isNum(s,0)){
   const side=q=>{let x=P,par=0;for(let k=cp;k<q.length;k++){if(x.t==='frac'){if(q[k]===1)par^=1}else if(x.t!=='mul'&&x.t!=='par')return null;x=x.a[q[k]]}return par},a1=side(sp),a2=side(dp);
   if(a1!==null&&a2!==null&&a1!==a2)push('Cancel the common factor',put(put(root,sp,ONE),dp,ONE),[ne0(s)])}
  if((P.t==='add'||P.t==='mul')&&sp.length===cp+1&&dp.length>=cp+1){const i=sp[cp],j=dp[cp],o=P.a[j],a=P.a.slice(),rm=(x)=>{const b=P.a.filter((_,k)=>k!==i&&k!==j);b.splice(Math.min(i,j),0,x);return{t:P.t,a:b}};
  if(P.t==='add'){const[c1,r1]=split(s),[c2,r2]=split(o);if(ck(r1,C)===ck(r2,C))push('Combine like terms',put(root,pp,rm(s_(mul(nadd(c1,c2),r2)))));
   const fr=(s.t==='frac'||o.t==='frac'||numden(s)[1].t!=='num'||numden(o)[1].t!=='num')&&combineFr(i<j?[s,o]:[o,s]);if(fr)push('Combine the two fractions',put(root,pp,rm(fr)));
   if((s.t==='int'||s.t==='sum')&&o.t===s.t&&key({...s,a:s.a.slice(1)})===key({...o,a:o.a.slice(1)}))push('Combine under one '+(s.t==='int'?'integral':'sum'),put(root,pp,rm({...s,a:[i<j?add(s.a[0],o.a[0]):add(o.a[0],s.a[0]),...s.a.slice(1)]})));
   if(dp.length===cp+1){a.splice(i,1);a.splice(j,0,s);push('Reorder the terms (addition is commutative)',put(root,pp,{t:'add',a}))}}
  else{const adj=Math.abs(i-j)===1,between=P.a.slice(Math.min(i,j)+1,Math.max(i,j)),free=between.every(x=>commute(s,x,C));
   /* index notation: a delta dropped on (anything inside) a factor sharing an index, one epsilon on another, the metric on an
      index in the opposite position: the drop means contraction, and nothing else */
   {const dl=[s,o].find(x=>x.t==='idx'&&x.name==='delta'),ot=dl===s?o:s;
    if(dl&&dl.ix.some(q=>indices(ot).includes(q))){const r=contract1(mul(dl,ot),C);if(r){push('Contract the Kronecker delta',put(root,pp,rm(r)));if(out.length)return out}}
    if(s.t==='idx'&&o.t==='idx'&&s.name==='eps'&&o.name==='eps'){push('ε–ε contraction',put(root,pp,rm(i<j?epsEps(s,o,C):epsEps(o,s,C))));if(out.length)return out}
    for(const[g,x]of[[s,o],[o,s]]){const r=A.isMetric(g)&&A.metric1(g,x,C);if(r){push(A.isMetric(x)?'Contract the metric with its inverse':'Raise or lower the index with the metric',put(root,pp,rm(r)));if(out.length)return out}}}
   if(dp.length===cp+1){
    if(key(be(s)[0])===key(be(o)[0])&&free&&(commute(s,o,C)))push('Combine powers of the same base',put(root,pp,rm(t_(mul(s,o)))));
    if(s.t==='mat'&&o.t==='mat'&&adj&&A.matMul){const r=A.matMul(i<j?s:o,i<j?o:s,C);if(r)push('Multiply the matrices',put(root,pp,rm(r)))}
    const dl=[s,o].find(x=>x.t==='idx'&&x.name==='delta'),ot=dl===s?o:s;if(dl&&dl.ix.some(q=>indices(ot).includes(q))){const r=contract1(mul(dl,ot),C);if(r)push('Contract the Kronecker delta',put(root,pp,rm(r)))}
    if(s.t==='idx'&&o.t==='idx'&&s.name==='eps'&&o.name==='eps')push('ε–ε contraction',put(root,pp,rm(i<j?epsEps(s,o,C):epsEps(o,s,C))));
    if((s.t==='frac'||o.t==='frac')&&free&&commute(s,o,C)){const[n1,d1]=numden(s),[n2,d2]=numden(o);push('Multiply into one fraction',put(root,pp,rm(frac(s_(i<j?mul(n1,n2):mul(n2,n1)),s_(mul(d1,d2))))))}
    if(free&&commute(s,o,C)){a.splice(i,1);a.splice(j,0,s);push('Reorder the factors (they commute)',put(root,pp,{t:'mul',a}))}
    else if(adj){const[x,y]=i<j?[s,o]:[o,s],b=P.a.slice();b.splice(Math.min(i,j),2,add(mul(y,x),mk('comm',x,y)));push('Swap non-commuting factors: AB = BA + [A,B]',put(root,pp,{t:'mul',a:b}))}}
   const g=o.t==='par'?o.a[0]:o,rest=k=>P.a.filter((_,q)=>q!==i).map((x,q)=>q===(j>i?j-1:j)?k:x);
   if(dp.length>=cp+1&&free){
    if(g.t==='add')push('Distribute over the sum',put(root,pp,{t:'mul',a:rest(add(...g.a.map(t=>i<j?mul(s,t):mul(t,s))))}));
    if(g.t==='frac'&&dp.length>cp+1&&dp[cp+1]===0&&!op(s))push('Multiply into the numerator',put(root,pp,{t:'mul',a:rest(frac(mul(s,g.a[0]),g.a[1]))}));
    /* a factor dropped on the denominator of a neighbouring fraction cancels against it directly */if(g.t==='frac'&&dp.length>cp+1&&dp[cp+1]===1&&!op(s)){const b=be(s)[0],r=cancelFr(frac(mul(s,g.a[0]),g.a[1]),ck(b.t==='num'?s:(be(s)[1].t==='num'?b:s),C));if(r)push('Cancel the common factor',put(root,pp,{t:'mul',a:rest(r.res)}),r.cond)}
     const bv=g.t==='int'||g.t==='sum'||g.t==='lim'||g.t==='der'?g.a[1]:isFn(g,'FT')?g.a[1]:null;
    if(bv&&dp.length>cp+1&&!dep(s,bv)&&!op(s))push('Move the constant factor inside',put(root,pp,{t:'mul',a:rest({...g,a:[mul(s,g.a[0]),...g.a.slice(1)]})}))}}}
 /* a factor of one fraction dropped on the same side of a neighbouring fraction moves over to it: (1/c^2)(V x/t) = (V/c^2)(x/t) */
  if(P.t==='mul'&&sp.length>cp+1&&dp.length>cp&&sp[cp]!==dp[cp]&&!op(s)&&s.t!=='num'){const o=P.a[dp[cp]];let x=P,par=0,tg;for(let k=cp;k<sp.length&&par!==null;k++){if(x.t==='frac'){if(sp[k]===1)par^=1}else if(x.t!=='mul'&&x.t!=='par')par=null;x=x.a[sp[k]]}
   tg=dp.length>cp+1?dp[cp+1]:par;if(o.t==='frac'&&par!==null&&par===tg&&P.a.slice(Math.min(sp[cp],dp[cp])+1,Math.max(sp[cp],dp[cp])).every(y=>commute(s,y,C)))push('Move the factor over to the other fraction',put(root,pp,put(put(P,sp.slice(cp),ONE),[dp[cp]],tg?frac(o.a[0],mul(o.a[1],s)):frac(mul(s,o.a[0]),o.a[1]))))}
  /* a factor buried in a (nested) fraction, dragged out of it: write it in front, as x or as 1/x according to the side it sits on */
  if(!op(s)&&s.t!=='num'){let k=sp.length,par=0,saw=false;while(k>0){const Pn=get(root,sp.slice(0,k-1));if(Pn.t==='frac'){if(sp[k-1]===1)par^=1;saw=true}else if(Pn.t!=='mul'&&Pn.t!=='par')break;k--}
   const fp=sp.slice(0,k);if(saw&&sp.length-k>=2&&!(anc(fp,dp)&&dp.length>fp.length)){const F=get(root,fp);push(par?'Take 1/'+A.str(s)+' out in front of the fraction':'Take '+A.str(s)+' out in front of the fraction',put(root,fp,mul(par?frac(ONE,s):s,put(F,sp.slice(k),ONE))))}}
  for(let k=sp.length-1;k>=0;k--){const ap=sp.slice(0,k),Ad=get(root,ap);
  if(Ad.t==='add'&&sp.length>k+1||(Ad.t==='add'&&sp.length===k+1&&(Ad.a.some((t,q)=>q!==sp[k]&&facs(t).some(f=>key(be(f)[0])===key(be(s)[0])))||(!op(s)&&s.t!=='num'&&!(anc(ap,dp)&&dp.length>ap.length)&&/* a term dropped on the other side of an equation is being moved across, not factored */!(root.t==='eq'&&dp.length&&dp[0]!==sp[0]))))){/* dropped inside the same sum: only a factor dropped on a different term still means factoring out */if(anc(ap,dp)&&dp.length>ap.length&&(sp.length===k+1||dp[k]===sp[k]))break;const rel=sp.slice(k+1);if(rel.length>3)break;
   const tm=Ad.a[sp[k]];if(rel.length&&!(tm.t==='mul'||tm.t==='pow'))break;if(rel.length>=2&&!(tm.t==='mul'&&tm.a[rel[0]].t==='pow'&&rel[1]===0&&rel.length===2))break;if(rel.length===1&&tm.t==='pow'&&rel[0]!==0)break;
   const r=factorOut(Ad,s,side);if(r)push('Factor out '+A.str(s)+(r.cond.length?' (dividing the other terms by it)':' (distributive law in reverse)'),put(root,ap,r.res),r.cond);break}
  const bv=Ad.t==='int'||Ad.t==='sum'||Ad.t==='lim'||Ad.t==='der'?Ad.a[1]:isFn(Ad,'FT')?Ad.a[1]:null;
  if(bv&&sp[k]===0&&!(anc(ap,dp)&&dp.length>ap.length)){const rel=sp.slice(k+1),b=Ad.a[0];if(rel.length>1||(rel.length===1&&b.t!=='mul'))break;if(dep(s,bv)||op(s))break;
   push('Take the constant factor outside',put(root,ap,mul(s,{...Ad,a:[rel.length?M(b.a.filter((_,q)=>q!==rel[0])):ONE,...Ad.a.slice(1)]})));break}}
 return out};
A.applyOp=function(root,opn,dp,K){C=K.C;const e=get(root,dp),W={dag:x=>fn('dag',x),d:x=>fn('d',x),conj:x=>fn('conj',x)},wrap=f=>({n:'Apply',cond:[],res:simpRoot(root.t==='eq'&&!dp.length?eq(f(root.a[0]),f(root.a[1])):put(root,dp,f(e)),C)});
 const ask=(label,def,mkf,nm)=>({ask:label,def,n:nm,make:s=>{const a=s.split(',').map(x=>A.parse(x.trim(),K.C));const f=mkf(a);return f&&{...wrap(f),n:nm}}});
 if(W[opn])return[{...wrap(W[opn]),n:{dag:'Take the Hermitian conjugate',d:'Take the differential',conj:'Take the complex conjugate'}[opn]}];
 if(opn==='FT')return[ask('Variable and its conjugate','x, k',a=>a.length===2&&(x=>fn('FT',x,a[0],a[1])),'Apply the Fourier transform')];
 if(opn==='IFT')return[ask('Variable and its conjugate','k, x',a=>a.length===2&&(x=>fn('IFT',x,a[0],a[1])),'Apply the inverse Fourier transform')];
 if(opn==='ddx')return[ask('Differentiate with respect to','x',a=>a.length===1&&(x=>({t:'der',a:[x,a[0]],...(a[0].t==='idx'?{p:1}:{})})),'Differentiate')];
 if(opn==='int')return[ask('Variable, or "variable, lower, upper"','x',a=>(a.length===1||a.length===3)&&(x=>({t:'int',a:[x,...a]})),'Integrate')];
 if(opn==='fder')return[ask('Functional derivative with respect to','f(y)',a=>a.length===1&&a[0].t==='fn'&&(x=>({t:'fder',a:[x,a[0]]})),'Take the functional derivative')];return[]};
A.catalogue=()=>R.map(r=>({g:r.g,n:r.n,d:r.d})).concat((A.matrixRules||[]).map(r=>({g:r.g,n:r.n,d:r.d})));
Object.assign(A,{ratsimp,commonFactor,factorOut,combineFr,cancelFr,polyCoeffs,replaceCk,moveAcross,isolate,derStep,ftStep,truncate,setC:c=>{C=c}});
})(typeof window!=='undefined'?window:globalThis);
