/* Exact matrix algebra for the derivation pad: products, determinants, inverses, and the normal forms
   A = U Λ U† (self-adjoint: always diagonalizable, orthonormal eigenvectors) and A = P J P⁻¹ (general: Jordan form).
   Arithmetic is exact in Q(i), extended by one square root when the eigenvalues need it. */
(function(G){'use strict';
const A=G.ALG,{N,S,add,mul,pow,frac,fn,neg,ZERO,ONE,HALF,I,isNum,isInt,nadd,nmul,ninv,gcd,key,simp,tidy,expandAll,real}=A;
const nneg=x=>N(-x.n,x.d),nz=x=>x.n===0;
/* Gaussian rationals [re, im] */
const g0=[ZERO,ZERO],g1=[ONE,ZERO],gadd=(x,y)=>[nadd(x[0],y[0]),nadd(x[1],y[1])],gneg=x=>[nneg(x[0]),nneg(x[1])],gmul=(x,y)=>[nadd(nmul(x[0],y[0]),nneg(nmul(x[1],y[1]))),nadd(nmul(x[0],y[1]),nmul(x[1],y[0]))],
 ginv=x=>{const n=ninv(nadd(nmul(x[0],x[0]),nmul(x[1],x[1])));return[nmul(x[0],n),nneg(nmul(x[1],n))]},gz=x=>nz(x[0])&&nz(x[1]),gconj=x=>[x[0],nneg(x[1])],geq=(x,y)=>gz(gadd(x,gneg(y)));
function toG(e){switch(e.t){case'num':return[e,ZERO];case'sym':return e.name==='I'?[ZERO,ONE]:null;
 case'add':{let r=g0;for(const x of e.a){const v=toG(x);if(!v)return null;r=gadd(r,v)}return r}
 case'mul':{let r=g1;for(const x of e.a){const v=toG(x);if(!v)return null;r=gmul(r,v)}return r}
 case'frac':{const a=toG(e.a[0]),b=toG(e.a[1]);return a&&b&&!gz(b)?gmul(a,ginv(b)):null}
 case'pow':{const b=toG(e.a[0]);if(!b||!isInt(e.a[1])||Math.abs(e.a[1].n)>20)return null;let r=g1;const x=e.a[1].n<0?(gz(b)?null:ginv(b)):b;if(!x)return null;for(let i=0;i<Math.abs(e.a[1].n);i++)r=gmul(r,x);return r}
 case'par':return toG(e.a[0])}return null}
const gnode=x=>simp(add(x[0],mul(x[1],I)),{assume:{}});
/* Field Q(i)(√m): elements [a, b] meaning a + b√m, with a, b Gaussian rationals; m = null means no extension. */
function Field(m){const M=m===null?null:[N(m),ZERO],F={m,
 zero:[g0,g0],one:[g1,g0],of:a=>[a,g0],add:(x,y)=>[gadd(x[0],y[0]),gadd(x[1],y[1])],neg:x=>[gneg(x[0]),gneg(x[1])],
 mul:(x,y)=>[gadd(gmul(x[0],y[0]),M?gmul(M,gmul(x[1],y[1])):g0),gadd(gmul(x[0],y[1]),gmul(x[1],y[0]))],
 inv:x=>{const den=gadd(gmul(x[0],x[0]),gneg(M?gmul(M,gmul(x[1],x[1])):g0)),di=ginv(den);return[gmul(x[0],di),gneg(gmul(x[1],di))]},
 isZero:x=>gz(x[0])&&gz(x[1]),conj:x=>[gconj(x[0]),m!==null&&m<0?gneg(gconj(x[1])):gconj(x[1])],eq:(x,y)=>F.isZero(F.add(x,F.neg(y))),
 node:x=>{if(gz(x[1]))return gnode(x[0]);const r=m<0?mul(I,pow(N(-m),HALF)):pow(N(m),HALF);return simp(add(gnode(x[0]),mul(gnode(x[1]),r)),{assume:{}})}};return F}
const sqfree=n=>{let s=1,m=Math.abs(n);for(let p=2;p*p<=m;p++)while(m%(p*p)===0){m/=p*p;s*=p}return[s,n<0?-m:m]};
/* characteristic polynomial (Faddeev–LeVerrier), coefficients low → high */
const mmulG=(X,Y,n)=>X.map((r,i)=>r.map((_,j)=>{let s=g0;for(let k=0;k<n;k++)s=gadd(s,gmul(X[i][k],Y[k][j]));return s}));
function charpoly(Ag){const n=Ag.length,c=Array(n+1).fill(g0);c[n]=g1;let Mk=Ag.map((r,i)=>r.map((_,j)=>i===j?g1:g0));
 for(let k=1;k<=n;k++){const AM=mmulG(Ag,Mk,n);let tr=g0;for(let i=0;i<n;i++)tr=gadd(tr,AM[i][i]);c[n-k]=gmul([N(-1,k),ZERO],tr);Mk=AM.map((r,i)=>r.map((x,j)=>i===j?gadd(x,c[n-k]):x))}return c}
const peval=(p,x)=>p.reduceRight((s,c)=>gadd(gmul(s,x),c),g0);
const deflate=(p,r)=>{const q=[];let c=g0;for(let i=p.length-1;i>0;i--){c=gadd(p[i],gmul(c,r));q.unshift(c)}return q};
const divisors=n=>{n=Math.abs(n);const d=[];for(let i=1;i*i<=n&&d.length<400;i++)if(n%i===0){d.push(i);if(i*i!==n)d.push(n/i)}return d};
function gsqrt(D){const[x,y]=D,rat=q=>{const r=simp(pow(q,HALF),{assume:{}});return r.t==='num'?r:null};if(nz(y)){if(x.n>=0){const r=rat(x);return r&&[r,ZERO]}const r=rat(nneg(x));return r&&[ZERO,r]}
 const r=rat(nadd(nmul(x,x),nmul(y,y)));if(!r)return null;const u=rat(nmul(nadd(r,x),HALF)),v=rat(nmul(nadd(r,nneg(x)),HALF));return u&&v?[u,y.n<0?nneg(v):v]:null}
function roots(p){p=p.slice();const out=[];let m=null;const lam=[];
 while(p.length>1){let found=null;
  if(gz(p[0]))found=g0;else{const realp=p.every(c=>nz(c[1]));let L=1;for(const c of p)for(const q of c)L=L*q.d/gcd(L,q.d);
   const a0=p[0].map(q=>q.n*(L/q.d)),an=p[p.length-1].map(q=>q.n*(L/q.d)),n0=gcd(a0[0]||a0[1],a0[1]||a0[0]),nn=gcd(an[0]||an[1],an[1]||an[0]);
   search:for(const pp of divisors(n0))for(const qq of divisors(nn))for(const sg of[1,-1])for(const cand of realp?[[N(sg*pp,qq),ZERO],[ZERO,N(sg*pp,qq)]]:[[N(sg*pp,qq),ZERO],[ZERO,N(sg*pp,qq)],[N(sg*pp,qq),N(pp,qq)],[N(sg*pp,qq),N(-pp,qq)]])if(gz(peval(p,cand))){found=cand;break search}}
  if(found){lam.push([found,g0]);p=deflate(p,found);continue}
  if(p.length!==3)return null;const[c,b,a]=p,D=gadd(gmul(b,b),gneg(gmul([N(4),ZERO],gmul(a,c)))),i2a=ginv(gmul([N(2),ZERO],a)),sq=gsqrt(D);
  if(sq){lam.push([gmul(gadd(gneg(b),sq),i2a),g0],[gmul(gadd(gneg(b),gneg(sq)),i2a),g0])}
  else{if(!nz(D[1]))return null;const[s,mm]=sqfree(D[0].n*D[0].d);if(m!==null&&m!==mm)return null;m=mm;const coef=gmul([N(s,D[0].d),ZERO],i2a),base=gmul(gneg(b),i2a);lam.push([base,coef],[base,gneg(coef)])}
  p=[g1]}
 const F=Field(m),uniq=[];for(const l of lam){const u=uniq.find(u=>F.eq(u.l,l));if(u)u.mult++;else uniq.push({l,mult:1})}return{F,eig:uniq}}
/* linear algebra over F */
function rref(Mx,F){const Rw=Mx.map(r=>r.slice()),piv=[];let r=0;const nc=Rw.length?Rw[0].length:0;
 for(let c=0;c<nc&&r<Rw.length;c++){let p=r;while(p<Rw.length&&F.isZero(Rw[p][c]))p++;if(p===Rw.length)continue;[Rw[r],Rw[p]]=[Rw[p],Rw[r]];const iv=F.inv(Rw[r][c]);Rw[r]=Rw[r].map(x=>F.mul(x,iv));
  for(let i=0;i<Rw.length;i++)if(i!==r&&!F.isZero(Rw[i][c])){const f=Rw[i][c];Rw[i]=Rw[i].map((x,j)=>F.add(x,F.neg(F.mul(f,Rw[r][j]))))}piv.push(c);r++}return{Rw,piv}}
function nullspace(Mx,F){const{Rw,piv}=rref(Mx,F),n=Mx[0].length,out=[];for(let c=0;c<n;c++){if(piv.includes(c))continue;const v=Array(n).fill(F.zero);v[c]=F.one;piv.forEach((pc,i)=>{v[pc]=F.neg(Rw[i][c])});out.push(v)}return out}
const rank=(rows,F)=>rows.length?rref(rows,F).piv.length:0;
const mmul=(X,Y,F)=>X.map(r=>Y[0].map((_,j)=>r.reduce((s,x,k)=>F.add(s,F.mul(x,Y[k][j])),F.zero)));
const mvec=(X,v,F)=>X.map(r=>r.reduce((s,x,k)=>F.add(s,F.mul(x,v[k])),F.zero));
function inverse(Mx,F){const n=Mx.length,aug=Mx.map((r,i)=>r.concat(Array.from({length:n},(_,j)=>i===j?F.one:F.zero))),{Rw,piv}=rref(aug,F);if(piv.length<n||piv[n-1]!==n-1)return null;return Rw.map(r=>r.slice(n))}
const rowsOf=e=>Array.from({length:e.r},(_,i)=>e.a.slice(i*e.c,(i+1)*e.c));
const matNode=(rows)=>({t:'mat',r:rows.length,c:rows[0].length,a:rows.flat()});
function exact(e){if(e.t!=='mat'||e.r!==e.c)return null;const g=e.a.map(toG);return g.every(Boolean)?rowsOf({...e,a:g}):null}
const scaleInt=(v,F)=>{let L=1;for(const x of v)for(const gq of x)for(const q of gq)L=L*q.d/gcd(L,q.d);return L===1?v:v.map(x=>F.mul(x,F.of([N(L),ZERO])))};
function decompose(e){const Ag=exact(e);if(!Ag)return null;const n=Ag.length,rt=roots(charpoly(Ag));if(!rt)return{fail:1};const{F,eig}=rt,Af=Ag.map(r=>r.map(F.of));
 const herm=Ag.every((r,i)=>r.every((x,j)=>geq(x,gconj(Ag[j][i]))));
 if(herm){const cols=[],lams=[];for(const{l}of eig){const Nl=Af.map((r,i)=>r.map((x,j)=>i===j?F.add(x,F.neg(l)):x)),basis=nullspace(Nl,F).map(v=>scaleInt(v,F)),orth=[];
   const ip=(u,v)=>u.reduce((s,x,k)=>F.add(s,F.mul(F.conj(x),v[k])),F.zero);
   for(let v of basis){for(const u of orth){const c=F.mul(ip(u,v),F.inv(ip(u,u)));v=v.map((x,k)=>F.add(x,F.neg(F.mul(c,u[k]))))}v=scaleInt(v,F);orth.push(v)}
   for(const v of orth){cols.push({v,n2:ip(v,v)});lams.push(l)}}
  if(cols.length!==n)return{fail:1};const C0={assume:{}},nrm=c=>{const nd=F.node(c.n2),r=simp(pow(nd,HALF),C0);return r},ent=(x,c)=>{const r=nrm(c);return tidy(r.t==='num'?mul(ninv(r),F.node(x)):frac(F.node(x),r),C0)};
  const U=matNode(Array.from({length:n},(_,i)=>cols.map(c=>ent(c.v[i],c)))),Ud=matNode(cols.map(c=>c.v.map(x=>ent(F.conj(x),c)))),L=matNode(Array.from({length:n},(_,i)=>lams.map((l,j)=>i===j?F.node(l):ZERO)));
  return{herm:1,res:mul(U,L,Ud)}}
 const Pc=[],blocks=[];
 for(const{l,mult}of eig){const Nl=Af.map((r,i)=>r.map((x,j)=>i===j?F.add(x,F.neg(l)):x)),kers=[[]];let Np=Nl;for(let k=1;k<=n;k++){kers.push(nullspace(Np,F));if(kers[k].length>=mult)break;Np=mmul(Np,Nl,F)}
  const tops=[];for(let k=kers.length-1;k>=1;k--){const W=kers[k-1].slice();for(const t of tops){if(t.len>=k){let v=t.v;for(let q=0;q<t.len-k;q++)v=mvec(Nl,v,F);W.push(v)}}
    for(const b of kers[k]){if(rank(W.concat([b]),F)>rank(W,F)){W.push(b);tops.push({v:scaleInt(b,F),len:k})}}}
  for(const t of tops){const chain=[t.v];for(let q=1;q<t.len;q++)chain.unshift(mvec(Nl,chain[0],F));chain.forEach(v=>Pc.push(v));blocks.push({l,len:t.len})}}
 if(Pc.length!==n)return{fail:1};const P=Array.from({length:n},(_,i)=>Pc.map(v=>v[i])),Pi=inverse(P,F);if(!Pi)return{fail:1};
 const J=Array.from({length:n},()=>Array(n).fill(F.zero));let o=0;for(const b of blocks){for(let q=0;q<b.len;q++){J[o+q][o+q]=b.l;if(q)J[o+q-1][o+q]=F.one}o+=b.len}
 const nd=X=>matNode(X.map(r=>r.map(F.node)));return{diag:blocks.every(b=>b.len===1),res:mul(nd(P),nd(J),nd(Pi)),blocks}}
/* symbolic-entry operations */
function matMul(a,b,C){if(a.c!==b.r)return null;const out=[];for(let i=0;i<a.r;i++)for(let j=0;j<b.c;j++)out.push(tidy(add(...Array.from({length:a.c},(_,k)=>mul(a.a[i*a.c+k],b.a[k*b.c+j]))),C));return{t:'mat',r:a.r,c:b.c,a:out}}
function det(e,C){const n=e.r,R=rowsOf(e);if(n===1)return R[0][0];if(n===2)return add(mul(R[0][0],R[1][1]),neg(mul(R[0][1],R[1][0])));
 return add(...R[0].map((x,j)=>mul(N(j%2?-1:1),x,det(matNode(R.slice(1).map(r=>r.filter((_,k)=>k!==j))),C))))}
const transpose=e=>({t:'mat',r:e.c,c:e.r,a:Array.from({length:e.c*e.r},(_,q)=>e.a[(q%e.r)*e.c+Math.floor(q/e.r)])});
const conjE=(x,C)=>{const g=toG(x);return g?gnode(gconj(g)):real(x,C)?x:fn('conj',x)};
const isDiag=e=>e.r===e.c&&e.a.every((x,q)=>Math.floor(q/e.c)===q%e.c||isNum(x,0));
A.matMul=matMul;A.matDecompose=decompose;
const MR=[],rule=(n,d,f)=>MR.push({g:'Matrices',n,d,f});
rule('Multiply matrices','\\begin{pmatrix}a&b\\\\c&d\\end{pmatrix}\\begin{pmatrix}e\\\\f\\end{pmatrix}\\to\\begin{pmatrix}ae+bf\\\\ce+df\\end{pmatrix}',(e,K)=>{if(e.t!=='mul')return null;const C=K.C;
 for(let i=0;i+1<e.a.length;i++)if(e.a[i].t==='mat'&&e.a[i+1].t==='mat'){const r=matMul(e.a[i],e.a[i+1],C);if(!r)return null;const a=e.a.slice();a.splice(i,2,r);return{n:'Multiply the matrices (row times column)',res:{t:'mul',a}}}
 const j=e.a.findIndex(x=>x.t==='mat');if(j<0)return null;const sc=e.a.filter((x,k)=>k!==j&&!A.isOp(x,C));if(!sc.length)return null;const a=e.a.filter((x,k)=>k===j||A.isOp(x,C)).map(x=>x===e.a[j]?A.map(x,y=>tidy(mul(...sc,y),C)):x);return{n:'Multiply the scalar into the matrix',res:a.length>1?{t:'mul',a}:a[0]}});
rule('Add matrices','\\begin{pmatrix}a\\\\b\\end{pmatrix}+\\begin{pmatrix}c\\\\d\\end{pmatrix}\\to\\begin{pmatrix}a+c\\\\b+d\\end{pmatrix}',(e,K)=>{if(e.t!=='add'||!e.a.every(x=>x.t==='mat'&&x.r===e.a[0].r&&x.c===e.a[0].c))return null;return{...e.a[0],a:e.a[0].a.map((_,q)=>tidy(add(...e.a.map(m=>m.a[q])),K.C))}});
rule('Evaluate on the matrix','A^{\\mathsf T},\\ A^\\dagger,\\ \\operatorname{tr}A,\\ \\det A,\\ A^{-1},\\ A^n,\\ e^{\\operatorname{diag}}',(e,K)=>{const C=K.C;
 if(e.t==='pow'&&e.a[0].t==='mat'&&isInt(e.a[1])&&e.a[1].n>=2&&e.a[1].n<=12&&e.a[0].r===e.a[0].c){let r=e.a[0];for(let i=1;i<e.a[1].n;i++)r=matMul(r,e.a[0],C);return{n:'Matrix power by repeated multiplication',res:r}}
 if(e.t!=='fn'||e.a[0].t!=='mat')return null;const m=e.a[0];
 switch(e.name){case'transpose':return{n:'Transpose: swap rows and columns',res:transpose(m)};case'conj':return{n:'Conjugate every entry',res:A.map(m,x=>conjE(x,C))};
  case'dag':return{n:'Adjoint: conjugate transpose',res:A.map(transpose(m),x=>conjE(x,C))};
  case'tr':return m.r===m.c?{n:'Trace: sum of the diagonal',res:tidy(add(...Array.from({length:m.r},(_,i)=>m.a[i*m.c+i])),C)}:null;
  case'det':return m.r===m.c&&m.r<=4?{n:m.r===2?'Determinant: ad − bc':'Determinant by cofactor expansion along the first row',res:tidy(expandAll(det(m,C),C),C)}:null;
  case'exp':return isDiag(m)?{n:'Exponential of a diagonal matrix acts on each diagonal entry',res:{...m,a:m.a.map((x,q)=>Math.floor(q/m.c)===q%m.c?simp(fn('exp',x),C):ZERO)}}:null;
  case'inv':{if(m.r!==m.c)return null;const Ag=exact(m);if(Ag){const F=Field(null),iv=inverse(Ag.map(r=>r.map(F.of)),F);return iv?{n:'Inverse by Gauss–Jordan elimination',res:matNode(iv.map(r=>r.map(F.node)))}:null}
   if(m.r===2){const[a,b,c,d]=m.a,D=tidy(add(mul(a,d),neg(mul(b,c))),C);return{n:'Inverse of a 2×2 matrix: adjugate over determinant',res:mul(frac(ONE,D),{...m,a:[d,simp(neg(b),C),simp(neg(c),C),a]}),cond:[A.tex(D,C,true)+'\\neq 0']}}return null}}return null});
rule('Diagonalize / Jordan normal form','A\\to U\\Lambda U^\\dagger\\ (A=A^\\dagger),\\qquad A\\to PJP^{-1}',(e,K)=>{if(e.t!=='mat'||e.r!==e.c||e.r<2||e.r>6)return null;const d=decompose(e);if(!d||d.fail)return null;const T=x=>A.tex(x,K.C,true);
 if(d.herm)return{n:'Diagonalize the self-adjoint matrix: A = UΛU† with orthonormal eigenvectors',res:d.res,cond:[T(e)+'='+T(e)+'^{\\dagger}\\ \\Rightarrow\\ \\text{real eigenvalues, unitary }U']};
 return d.diag?{n:'Diagonalize: A = PDP⁻¹ (columns of P are eigenvectors)',res:d.res,cond:['\\text{a full set of independent eigenvectors exists}']}:{n:'Jordan normal form: A = PJP⁻¹ (not diagonalizable)',res:d.res,cond:['\\text{eigenvectors do not span the space; generalized eigenvectors complete the basis}']}});
A.matrixRules=MR;
})(typeof window!=='undefined'?window:globalThis);
