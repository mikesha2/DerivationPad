/* Checking, never deriving: evaluate two expressions at random points (derivatives by finite differences,
   definite integrals by quadrature, repeated indices summed), and compare a result with a known answer
   both algebraically (same canonical form) and numerically. */
(function(G){'use strict';const A=G.ALG;
const c=(r,i=0)=>[r,i],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],sc=(a,k)=>[a[0]*k,a[1]*k],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],
 div=(a,b)=>{const d=b[0]*b[0]+b[1]*b[1];return[(a[0]*b[0]+a[1]*b[1])/d,(a[1]*b[0]-a[0]*b[1])/d]},
 exp=a=>{const m=Math.exp(a[0]);return[m*Math.cos(a[1]),m*Math.sin(a[1])]},log=a=>[Math.log(Math.hypot(a[0],a[1])),Math.atan2(a[1],a[0])],
 pw=(a,b)=>{if(b[1]===0&&Number.isInteger(b[0])&&Math.abs(b[0])<=64){let r=c(1),k=Math.abs(b[0]);for(let j=0;j<k;j++)r=mul(r,a);return b[0]<0?div(c(1),r):r}
  if(a[0]===0&&a[1]===0)return b[0]>0?c(0):c(NaN);return exp(mul(b,log(a)))},
 sin=a=>[Math.sin(a[0])*Math.cosh(a[1]),Math.cos(a[0])*Math.sinh(a[1])],cos=a=>[Math.cos(a[0])*Math.cosh(a[1]),-Math.sin(a[0])*Math.sinh(a[1])],
 sinh=a=>[Math.sinh(a[0])*Math.cos(a[1]),Math.cosh(a[0])*Math.sin(a[1])],cosh=a=>[Math.cosh(a[0])*Math.cos(a[1]),Math.sinh(a[0])*Math.sin(a[1])],
 re=f=>a=>a[1]===0?c(f(a[0])):c(NaN);
/* gamma function (Lanczos), for factorials and binomial coefficients of real arguments */
const gam=x=>{if(x<.5)return Math.PI/(Math.sin(Math.PI*x)*gam(1-x));x-=1;const g=7,p=[.99999999999980993,676.5203681218851,-1259.1392167224028,771.32342877765313,-176.61502916214059,12.507343278686905,-.13857109526572012,9.9843695780195716e-6,1.5056327351493116e-7];let a=p[0];const t=x+g+.5;for(let i=1;i<g+2;i++)a+=p[i]/(x+i);return Math.sqrt(2*Math.PI)*Math.pow(t,x+.5)*Math.exp(-t)*a};
const F={factorial:a=>c(gam(a[0]+1)),exp,log,ln:log,sin,cos,sinh,cosh,tan:a=>div(sin(a),cos(a)),tanh:a=>div(sinh(a),cosh(a)),
 sqrt:a=>pw(a,c(.5)),abs:a=>c(Math.hypot(a[0],a[1])),conj:a=>[a[0],-a[1]],dag:a=>[a[0],-a[1]],Re:a=>c(a[0]),Im:a=>c(a[1]),transpose:a=>a,tr:a=>a,
 atan:re(Math.atan),asin:re(x=>Math.abs(x)<=1?Math.asin(x):NaN),acos:re(x=>Math.abs(x)<=1?Math.acos(x):NaN),asinh:re(Math.asinh),acosh:re(x=>x>=1?Math.acosh(x):NaN),atanh:re(x=>Math.abs(x)<1?Math.atanh(x):NaN),
 step:re(x=>x>0?1:x<0?0:.5),sign:re(Math.sign)};
const hash=s=>{let h=7;for(const ch of s)h=(h*31+ch.charCodeAt(0))%9973;return h};
/* an arbitrary smooth stand-in for an unspecified function f(x, …) */
const standIn=(name,args)=>{const h=hash(name);let z=c(.3+h%7/10);args.forEach((a,k)=>{z=add(z,mul(c(.7+((h>>k)%5)/7),a))});return add(sin(z),mul(c(.2),mul(z,z)))};
A.assumed=(C,n)=>!!(C.assume&&C.assume[n]&&(C.assume[n].field||(C.assume[n].dep||[]).length));
const bad=c(NaN),fin=a=>Number.isFinite(a[0])&&Number.isFinite(a[1]);
/* d/dh of g at 0 by central differences with Richardson extrapolation */
function deriv(g){const T=[];let h=.02;for(let i=0;i<4;i++,h/=2){T[i]=[sc(sub(g(h),g(-h)),1/(2*h))];for(let j=1;j<=i;j++){const k=4**j;T[i][j]=sc(sub(sc(T[i][j-1],k),T[i-1][j-1]),1/(k-1))}}return T[3][3]}
/* tanh-sinh quadrature of g over (-1,1) */
function ts(g,h){let s=c(0);for(let k=-Math.round(3.2/h);k<=Math.round(3.2/h);k++){const t=k*h,u=Math.PI/2*Math.sinh(t),x=Math.tanh(u),w=Math.PI/2*Math.cosh(t)/Math.cosh(u)**2;if(1-Math.abs(x)<1e-15||w<1e-300)continue;const v=g(x,w);if(!fin(v)){if(Number.isNaN(v[0])||Number.isNaN(v[1]))return bad;continue}s=add(s,sc(v,w))}return sc(s,h)}
/* double-exponential rules for half-infinite and infinite ranges: x = lo + exp(π/2 sinh t),  x = sinh(π/2 sinh t) */
function de(f,h,map){let s=c(0);for(let k=-Math.round(4/h);k<=Math.round(4/h);k++){const t=k*h,[x,w]=map(t);if(!Number.isFinite(x)||!Number.isFinite(w)||w===0)continue;const v=f(x);if(!fin(v)){if(Number.isNaN(v[0])||Number.isNaN(v[1]))return bad;continue}const u=sc(v,w);if(!fin(u))continue;s=add(s,u)}return sc(s,h)}
function quad(f,lo,hi){let run;const q=Math.PI/2;
 if(lo===hi)return c(0);
 if(Number.isFinite(lo)&&Number.isFinite(hi))run=h=>ts(x=>sc(f((lo+hi)/2+(hi-lo)/2*x),(hi-lo)/2),h);
 else if(Number.isFinite(lo)&&hi===Infinity)run=h=>de(f,h,t=>{const x=Math.exp(q*Math.sinh(t));return[lo+x,x*q*Math.cosh(t)]});
 else if(lo===-Infinity&&Number.isFinite(hi))run=h=>de(f,h,t=>{const x=Math.exp(q*Math.sinh(t));return[hi-x,x*q*Math.cosh(t)]});
 else if(lo===-Infinity&&hi===Infinity)run=h=>de(f,h,t=>[Math.sinh(q*Math.sinh(t)),Math.cosh(q*Math.sinh(t))*q*Math.cosh(t)]);
 else if(Number.isFinite(lo)||Number.isFinite(hi)||lo===Infinity)return sc(quad(f,hi,lo),-1);else return bad;
 const a=run(1/16),b=run(1/32);if(!fin(a)||!fin(b))return bad;return Math.hypot(a[0]-b[0],a[1]-b[1])<=3e-7*(Math.hypot(b[0],b[1])+1e-12)?b:bad}
/* free indices of a term */
function free(e){if(e.t==='idx'){return e.ix.filter(i=>!/^\d+$/.test(i)&&e.ix.indexOf(i)===e.ix.lastIndexOf(i))}
 if(e.t==='add'){/* a free index must be carried by every term */let f=null;for(const x of e.a){const g=free(x);f=f?f.filter(i=>g.includes(i)):g}return f||[]}if(e.t==='num'||e.t==='sym')return[];
 const cnt={};for(const x of e.a||[])for(const i of new Set(free(x)))cnt[i]=(cnt[i]||0)+1;return Object.keys(cnt).filter(i=>cnt[i]===1)}
function dummies(e){if(e.t==='idx')return[...new Set(e.ix.filter(i=>!/^\d+$/.test(i)&&e.ix.indexOf(i)!==e.ix.lastIndexOf(i)))];
 if(e.t!=='mul'&&e.t!=='der'&&e.t!=='frac')return[];const cnt={};for(const x of e.a)for(const i of new Set(free(x)))cnt[i]=(cnt[i]||0)+1;return Object.keys(cnt).filter(i=>cnt[i]>1)}
const ixv=(i,env)=>/^\d+$/.test(i)?+i:(i in env.$ix?env.$ix[i]:(env.$ix[i]=1+Math.floor(env.$r()*env.$dim)));
const comp=(name,vals,env)=>{const k=name+'#'+vals.join(',');if(!(k in env.$c))env.$c[k]=c((.4+1.1*env.$r())*(env.$r()<.4?-1:1));return k in env.$ov?env.$ov[k]:env.$c[k]};
function val(e,env,C){
 const ds=dummies(e).filter(i=>!env.$sum.includes(i));
 if(ds.length){let s=c(0);const i=ds[0],old=env.$ix[i];env.$sum.push(i);for(let k=1;k<=env.$dim;k++){env.$ix[i]=k;s=add(s,val(e,env,C))}env.$sum.pop();if(old===undefined)delete env.$ix[i];else env.$ix[i]=old;return s}
 if((e.t==='der'||e.t==='fn')&&env.$nov){const k=A.key(e);if(k in env.$ov)return env.$ov[k]}
 switch(e.t){
 case'num':return c(e.n/e.d);
 case'sym':{const n=e.name;if(n==='I')return c(0,1);if(n==='pi')return c(Math.PI);if(n==='e')return c(Math.E);if(n==='oo')return c(Infinity);if(n in env.$ov)return env.$ov[n];if(A.isOp(e,C))return bad;if(n in env)return env[n];{const m=/^([A-Za-z]+)_(\d)$/.exec(n);if(m&&!A.assumed(C,n))return comp(m[1],[+m[2]],env)}
  const dp=A.deps(C,n)||[];if(dp.length){let z=standIn(n,dp.map(d=>val(A.S(d),env,C)));if(A.fld(C,n)==='positive')z=add(c(1.3),sc(sin(z),.6));return n in env.$sh?add(z,env.$sh[n]):z}if(!(n in env))env[n]=env.$new(n);return env[n]}
 case'add':{let s=c(0);for(const x of e.a)s=add(s,val(x,env,C));return s}
 case'mul':{let s=c(1);for(const x of e.a)s=mul(s,val(x,env,C));return s}
 case'frac':return div(val(e.a[0],env,C),val(e.a[1],env,C));
 case'pow':return pw(val(e.a[0],env,C),val(e.a[1],env,C));
 case'par':return val(e.a[0],env,C);
 case'idx':{const v=e.ix.map(i=>ixv(i,env));if(e.name==='delta'&&v.length===2)return c(v[0]===v[1]?1:0);/* with upper and lower indices in play the check uses the flat model in which the metric is the identity */if((e.u||FLAT)&&(e.name==='g'||e.name==='eta')&&v.length===2)return c(v[0]===v[1]?1:0);
  if(e.name==='eps'){if(v.length===3&&env.$dim===3)return c((v[0]-v[1])*(v[1]-v[2])*(v[2]-v[0])/2);if(v.length===2&&env.$dim===2)return c(v[1]-v[0]);return bad}return comp(e.name,v,env)}
 case'fn':{if(e.name==='binom'&&e.a.length===2){const n=val(e.a[0],env,C),k=val(e.a[1],env,C);return c(gam(n[0]+1)/(gam(k[0]+1)*gam(n[0]-k[0]+1)))}
  const as=e.a.map(x=>val(x,env,C)),f=F[e.name]&&as.length===1?F[e.name]:e.user?(...z)=>standIn(e.name,z):null;if(!f)return bad;
  if(!e.d)return f(...as);if(as.length!==1||e.d>3)return bad;let g=z=>f(z);for(let k=0;k<e.d;k++){const g0=g;g=z=>deriv(h=>g0(add(z,c(h))))}return g(as[0])}
 case'der':{const v=e.a[1],k=v.t==='sym'&&!(A.deps(C,v.name)||[]).length?null:v.t==='idx'?v.name+'#'+v.ix.map(i=>ixv(i,env)).join(','):v.t==='sym'?v.name:A.key(v);
  if(v.t!=='sym'&&v.t!=='idx'&&v.t!=='der'&&v.t!=='fn')return bad;const base=val(v,env,C);if(!fin(base))return bad;
  if(k===null){const n=v.name,had=n in env,o=base;const r=deriv(h=>{env[n]=add(o,c(h));return val(e.a[0],env,C)});if(had)env[n]=o;else delete env[n];return r}
  if(v.t==='sym'){/* a coordinate q(t): shift its value, leaving its derivatives as they are */const n=v.name,o=env.$sh[n];const r=deriv(h=>{env.$sh[n]=add(o||c(0),c(h));return val(e.a[0],env,C)});if(o===undefined)delete env.$sh[n];else env.$sh[n]=o;return r}
  const had=k in env.$ov,o=env.$ov[k];env.$nov++;const r=deriv(h=>{env.$ov[k]=add(base,c(h));return val(e.a[0],env,C)});env.$nov--;if(had)env.$ov[k]=o;else delete env.$ov[k];return r}
 case'int':{if(e.a.length<4||e.a[1].t!=='sym')return bad;const lo=val(e.a[2],env,C),hi=val(e.a[3],env,C);if(lo[1]||hi[1]||Number.isNaN(lo[0])||Number.isNaN(hi[0]))return bad;const n=e.a[1].name,o=env[n];
  const r=quad(x=>{env[n]=c(x);return val(e.a[0],env,C)},lo[0],hi[0]);if(o===undefined)delete env[n];else env[n]=o;return r}
 case'sum':{if(e.a.length<4||e.a[1].t!=='sym')return bad;const lo=val(e.a[2],env,C)[0],hi=val(e.a[3],env,C)[0];if(!Number.isInteger(lo)||!(Number.isInteger(hi)||hi===Infinity))return bad;const n=e.a[1].name,o=env[n];
  let s=c(0),half=null;const top=hi===Infinity?lo+4000:hi;if(top-lo>20000){return bad}for(let k=lo;k<=top;k++){env[n]=c(k);s=add(s,val(e.a[0],env,C));if(hi===Infinity&&k===lo+2000)half=s}if(o===undefined)delete env[n];else env[n]=o;
  if(hi===Infinity&&!(Math.hypot(s[0]-half[0],s[1]-half[1])<=1e-9*(Math.hypot(s[0],s[1])+1e-12)))return bad;return s}
 case'lim':{if(e.a[1].t!=='sym')return bad;const n=e.a[1].name,o=env[n];env[n]=val(e.a[2],env,C);const r=val(e.a[0],env,C);if(o===undefined)delete env[n];else env[n]=o;return fin(r)?r:bad}}
 return bad}
function mkEnv(C,k,seed){let s=seed;const r=()=>{s=(s*16807+11)%2147483647;return s/2147483647};
 const env={$ix:{},$c:{},$ov:{},$sh:{},$nov:0,$sum:[],$dim:C.dim||3,$r:r,$new:n=>{const f=A.fld(C,n),u=()=>.35+1.3*r(),rg=C.assume&&C.assume[n]&&C.assume[n].range;if(Array.isArray(rg)&&rg.length===2)return c(rg[0]+(rg[1]-rg[0])*(.05+.9*r()));
  return f==='positive'?c(u()):f==='integer'?c(1+((k+hash(n))%4)):f==='complex'?c(u()*(r()<.5?-1:1),u()):f==='infinitesimal'?c(.01*u()):c(u()*(r()<.4?-1:1))}};return env}
const shown=env=>Object.keys(env).filter(n=>n[0]!=='$'&&env[n]&&env[n][1]===0).slice(0,5).map(n=>n+' = '+env[n][0].toFixed(3)).join(', ');
/* 'same' | 'differs' | 'unknown', with the point where it differs */
let FLAT=false;const hasUp=x=>x.t==='idx'&&!!x.u;
A.spotCheck=function(p,q,C,tries=6){FLAT=A.any(p,hasUp)||A.any(q,hasUp);if(p.t==='eq'||q.t==='eq')return{v:'unknown'};let ok=0,skipped=0;const cx=x=>A.any(x,y=>(y.t==='sym'&&(y.name==='I'||A.fld(C,y.name)==='complex'))),realIn=!cx(p)&&!cx(q);const hard=x=>x.t==='der'||x.t==='int'||x.d,loose=A.any(p,hard)||A.any(q,hard)?3e-5:1e-7;
 for(let k=0;k<tries*5&&ok<tries;k++){const seed=1+Math.floor(Math.random()*2e9),e1=mkEnv(C,k,seed),a=val(p,e1,C);const e2=mkEnv(C,k,seed);for(const n in e1)if(n[0]!=='$')e2[n]=e1[n];e2.$ix={...e1.$ix};e2.$c={...e1.$c};const b=val(q,e2,C);
  if(![...a,...b].every(Number.isFinite)){if(![...a,...b].some(Number.isNaN))continue;if(k<tries*5-1&&ok===0&&k<8)continue;return ok?{v:'same',n:ok}:{v:'unknown'}}
  /* symbols first met in q got fresh values that p never saw: evaluate p again in q's environment */
  const e3=mkEnv(C,k,seed);for(const n in e2)if(n[0]!=='$')e3[n]=e2[n];e3.$ix={...e2.$ix};e3.$c={...e2.$c};const a2=val(p,e3,C);
  /* the scale is the size of the terms, so that a sum whose terms cancel is recognised as zero despite rounding */
  const mag=x=>{if(x.t==='par')return mag(x.a[0]);if(x.t==='add')return x.a.reduce((m,y)=>m+mag(y),0);const v=val(x,e3,C),f=fin(v)?Math.hypot(v[0],v[1]):0;if(x.t==='der'||x.t==='int'){const b=mag(x.a[0]);return f+(Number.isFinite(b)?b:0)}return f};
  const s0=Math.hypot(a2[0],a2[1])+Math.hypot(b[0],b[1]),s1=mag(p)+mag(q),s=Math.max(s0,Number.isFinite(s1)?s1:0)+1e-9;if(!(Math.hypot(a2[0]-b[0],a2[1]-b[1])<=loose*s)){if(realIn&&(Math.abs(a2[1])>1e-9*s||Math.abs(b[1])>1e-9*s)&&++skipped<=tries*3)continue;return{v:'differs',at:shown(e3)}}ok++}
 return ok?{v:'same',n:ok}:{v:'unknown'}};
/* does the equation hold identically? */
A.holds=(eqn,C)=>A.spotCheck(eqn.a[0],eqn.a[1],C);
const canon=(e,C)=>{try{A.setC(C);const x=A.tidy(A.expandAll(A.simp(e,C),C),C);return A.ck(x,C)}catch(x){return null}};
const zero=(e,C)=>{try{A.setC(C);let x=A.tidy(A.expandAll(A.simp(e,C),C),C);if(A.isNum(x,0))return true;x=A.ratsimp(x).res;return A.isNum(A.tidy(A.expandAll(x,C),C),0)}catch(x){return false}};
const algSame=(p,q,C)=>{const a=canon(p,C);return(a!==null&&a===canon(q,C))||zero(A.add(p,A.neg(q)),C)};
/* substitute definitions of the form  symbol = expression  (repeatedly, so chains resolve) */
A.withDefs=function(e,defs,C){A.setC(C);for(let n=0;n<6;n++){const k=A.key(e);for(const d of defs){if(d.t!=='eq')continue;const l=d.a[0];if(l.t==='sym'||l.t==='idx'||(l.t==='fn'&&l.user)||l.t==='der')e=A.replaceCk(e,l,A.par(d.a[1]))||e}
  e=A.simp(e,C);if(A.key(e)===k)break}return e};
const solved=e=>e.t==='eq'&&(e.a[0].t==='sym'||e.a[0].t==='idx'||e.a[0].t==='der'||(e.a[0].t==='fn'&&e.a[0].user));
/* Compare the reader's line p with the answer q. Returns {alg:bool, num:'same'|'differs'|'unknown', at, how}. */
A.compare=function(p,q,C,defs=[]){const P=A.withDefs(p,defs,C),Q=A.withDefs(q,defs,C),pe=P.t==='eq',qe=Q.t==='eq';let alg=false,num={v:'unknown'},how='';
 const both=(a,b)=>{const r=A.spotCheck(a,b,C);return r};
 if(!pe&&!qe){alg=algSame(P,Q,C);num=both(P,Q);how='expression against expression'}
 else if(!pe&&qe){/* the reader gives the value of the quantity the answer defines */alg=algSame(P,Q.a[1],C);num=both(P,Q.a[1]);how='your expression against the right-hand side of the answer'}
 else if(pe&&!qe){alg=algSame(P.a[1],Q,C)||algSame(P.a[0],Q,C);num=both(P.a[1],Q);if(num.v!=='same'){const n2=both(P.a[0],Q);if(n2.v==='same')num=n2}how='one side of your equation against the answer'}
 else{const d1=A.add(P.a[0],A.neg(P.a[1])),d2=A.add(Q.a[0],A.neg(Q.a[1]));
  alg=(algSame(P.a[0],Q.a[0],C)&&algSame(P.a[1],Q.a[1],C))||(algSame(P.a[0],Q.a[1],C)&&algSame(P.a[1],Q.a[0],C))||algSame(d1,d2,C)||algSame(d1,A.neg(d2),C);
  num=both(d1,d2);if(num.v==='differs'){const n2=both(d1,A.neg(d2));if(n2.v==='same')num=n2}how='both sides against the answer';
  if(num.v!=='same'&&solved(Q)){/* an equivalent equation in another form: it must hold once the answer is put in */const r=A.holds(A.withDefs(P,[Q],C),C);if(r.v!=='unknown'){num=r;how='your equation with the answer substituted into it'}}}
 return{alg,num:num.v,at:num.at,n:num.n,how}};
A.numeric=(e,C,seed=12345)=>val(e,mkEnv(C,0,seed),C);
})(typeof window!=='undefined'?window:globalThis);
