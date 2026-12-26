const D=require('path').join(__dirname,'../src/');require(D+'alg-core.js');require(D+'alg-rules.js');require(D+'alg-matrix.js');
const A=globalThis.ALG,C={assume:{},dim:3},K={C,eqs:[]};
// complex float evaluation
const ev=e=>{switch(e.t){case'num':return[e.n/e.d,0];case'sym':return e.name==='I'?[0,1]:[NaN,NaN];case'add':return e.a.map(ev).reduce((p,q)=>[p[0]+q[0],p[1]+q[1]]);case'mul':return e.a.map(ev).reduce((p,q)=>[p[0]*q[0]-p[1]*q[1],p[0]*q[1]+p[1]*q[0]]);
 case'frac':{const[p,q]=e.a.map(ev),n=q[0]*q[0]+q[1]*q[1];return[(p[0]*q[0]+p[1]*q[1])/n,(p[1]*q[0]-p[0]*q[1])/n]}
 case'pow':{const[b,x]=e.a.map(ev);const r=Math.hypot(b[0],b[1]),th=Math.atan2(b[1],b[0]),m=Math.pow(r,x[0]);return[m*Math.cos(th*x[0]),m*Math.sin(th*x[0])]}}return[NaN,NaN]};
let bad=0;
for(const m of ['[[2,1],[1,2]]','[[2,1],[1,1]]','[[0,-I],[I,0]]','[[2,1,0],[1,2,1],[0,1,2]]','[[1,2],[3,4]]','[[1,1+I],[1-I,2]]','[[3,1,1],[1,3,1],[1,1,3]]','[[0,1,0],[0,0,1],[1,0,0]]','[[1,2,3],[4,5,6],[7,8,10]]','[[0,1,0],[0,0,1],[0,0,0]]','[[2,-1],[1,0]]']){
 const root=A.parse(m,C),o=A.options(root,[],K).find(o=>/Diagonalize|Jordan/.test(o.n));if(!o){console.log('no decomposition offered:',m);continue}
 const[P,J,Q]=o.res.a,n=P.r,g=(M,i,j)=>ev(M.a[i*n+j]);let err=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let s=[0,0];for(let k=0;k<n;k++)for(let l=0;l<n;l++){const a=g(P,i,k),b=g(J,k,l),c=g(Q,l,j),ab=[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];s=[s[0]+ab[0]*c[0]-ab[1]*c[1],s[1]+ab[0]*c[1]+ab[1]*c[0]]}
  const t=ev(root.a[i*n+j]);err=Math.max(err,Math.hypot(s[0]-t[0],s[1]-t[1]))}
 // unitarity for hermitian
 let uerr=0;if(/self-adjoint/.test(o.n))for(let i=0;i<n;i++)for(let j=0;j<n;j++){let s=[0,0];for(let k=0;k<n;k++){const a=g(Q,i,k),b=g(P,k,j);s=[s[0]+a[0]*b[0]-a[1]*b[1],s[1]+a[0]*b[1]+a[1]*b[0]]}uerr=Math.max(uerr,Math.hypot(s[0]-(i===j?1:0),s[1]))}
 if(!(err<1e-9&&uerr<1e-9))bad++;console.log(err<1e-9&&uerr<1e-9?'ok ':'BAD',m,o.n.slice(0,34),'err',err.toExponential(1),'U†U err',uerr.toExponential(1))}
console.log(bad?'FAIL':'matrix decompositions verified');
console.log(A.str(A.tidy(A.parse('(1/sqrt(2))^2 + sqrt(2)*sqrt(2) + (I/sqrt(2))^2',C),C)));
