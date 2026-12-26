/* Every drag the engine offers, on every pair of parts of a corpus of lines, must leave the meaning of the line unchanged.
   Expression: the line before and the line after are compared numerically at random values of the symbols (alg-check.js).
   Equation L = R: with D = L - R before and D' after, the step must give D' = ±D, or D' = ±D/s or ±D*s where s is the
   part that was dragged (dividing or multiplying both sides by it). Anything else is reported as wrong.
   Run with --kinds to list the kinds of step that were exercised. */
const D=require('path').join(__dirname,'../src/');for(const f of ['core','rules','matrix','check'])require(D+'alg-'+f+'.js');
const A=globalThis.ALG;
const BASE={x:{dep:['t']},y:{dep:['t']}},OPS={P:{field:'operator'},Q:{field:'operator'},S:{field:'operator'},W:{field:'operator'}};
const CORPUS=[[BASE,3,['(a*b + a*c)/(a*d) + 1/d','a*x + b*y + a*z + c','(a/b)/(c/b)','(a/(b*e))/(c/(b*f))','c*T*(V/c)','(X + c*T*(V/c))/sqrt(1 - V^2/c^2)',
 'N/(t*(1 + ((V*x)/c^2)/t))','y + (1/c^2)*((V*x)/t)','a + b','(a + b)*c','a*b + c*d','x*(y + z) - x*y','a^2*b + a*b^2','(a + b)/(c + d) + e/(c + d)',
 'a*(b/c)*(d/e)','(a*b)/(c*d)','1/a + 1/b','a/b + c/d + e/f','(u/v)/(w/z) + p/q','a*b*c + a*b*d + a*e','exp(a)*exp(b) + exp(a)*c','sin(a)*b + sin(a)*c',
 'a*x^2 + b*x + c','(a - b)*(a + b)','m*diff(x, t)^2/2 + k*x^2/2','diff(a*x*y, t)','diff(x + y, t)*a','int(a*f(x) + b*f(x), x, 0, 1)',
 'delta_{ij}*a_j*b_i','eps_{ijk}*eps_{imn}*a_j*b_k*c_m*d_n','a*x + b = c','a/b = c/d','(a + b)*x = c*x + d','y = a*x + b*x','a*b = c*d + e']],
 [OPS,3,['P*Q + P*S','P*Q*S + W*S','a*P*Q + b*Q*P','P*(Q + S)*W']],
 [{A:{field:'tensor'},B:{field:'tensor'}},4,['g_{mu nu}*A^nu*B^mu','g^{mu nu}*g_{nu lambda}*A^lambda','delta_{^mu nu}*A^nu']]];
const paths=e=>{const o=[];(function go(x,p){o.push(p);if(x.a&&p.length<5)x.a.forEach((y,i)=>go(y,p.concat([i])))})(e,[]);return o};
const kindOf=n=>n.replace(/^Take .* out in front of the fraction$/,'Take a factor out in front of the fraction').replace(/^Take 1\/.*$/,'Take a factor out in front of the fraction').replace(/^Take .* \(.*$/,'Take a factor out').replace(/^Factor out .*/,'Factor out').replace(/ [^ ]*\(.*$/,'');
/* Lines with operators: every symbol is given a random 2x2 real matrix (scalars a multiple of the identity) and the
   two lines are multiplied out as matrices. */
function matSame(p,q,ops){for(let t=0;t<4;t++){const env={},rnd=()=>Math.random()*2-1;
  const M=n=>env[n]||(env[n]=ops.has(n)?[rnd(),rnd(),rnd(),rnd()]:(x=>[x,0,0,x])(rnd()+1.5));
  const mul=(x,y)=>[x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3]],add=(x,y)=>x.map((v,i)=>v+y[i]),sc=(x,c)=>x.map(v=>v*c);
  const ev=e=>{switch(e.t){case'num':return sc([1,0,0,1],e.n/(e.d||1));case'sym':return M(e.name);case'par':return ev(e.a[0]);
    case'add':return e.a.map(ev).reduce(add);case'mul':return e.a.map(ev).reduce(mul);case'comm':{const x=ev(e.a[0]),y=ev(e.a[1]);return add(mul(x,y),sc(mul(y,x),-1))}
    case'pow':{if(e.a[1].t!=='num'||(e.a[1].d||1)!==1||e.a[1].n<0)throw 0;let r=[1,0,0,1];const b=ev(e.a[0]);for(let k=0;k<e.a[1].n;k++)r=mul(r,b);return r}
    case'frac':{const d=ev(e.a[1]);/* only division by a scalar has a meaning here */if(Math.abs(d[1])+Math.abs(d[2])+Math.abs(d[0]-d[3])>1e-12)throw 1;return sc(ev(e.a[0]),1/d[0])}
    default:throw 0}};
  let x,y;try{x=ev(p);y=ev(q)}catch(z){return z===1?'divides by an operator':'unknown'}if(x.some((v,i)=>Math.abs(v-y[i])>1e-9*(1+Math.abs(v)+Math.abs(y[i]))))return'differs'}return'same'}
let lines=0,drags=0,same=0,unknown=0,bad=0;const kinds=new Map();
for(const[assume,dim,list]of CORPUS)for(const src of list){lines++;const C={assume:JSON.parse(JSON.stringify(assume)),dim},K={C},r=A.parse(src,C),ps=paths(r);
 const ops=new Set(Object.keys(assume).filter(n=>/operator|matrix/.test(assume[n].field||'')));const P=s=>A.parse(s,C),dif=e=>'(('+A.str(e.a[0])+') - ('+A.str(e.a[1])+'))';
 for(const sp of ps)for(const dp of ps)for(const side of['L','R']){let os;try{os=A.drag(r,sp,dp,side,K)}catch(e){bad++;console.log('THROWS',src,sp.join('.'),'->',dp.join('.'),e.message);continue}
  for(const o of os){drags++;const kn=kindOf(o.n);kinds.set(kn,(kinds.get(kn)||0)+1);let v;
   if(r.t==='eq'){if(o.res.t!=='eq'){bad++;console.log('NOT AN EQUATION',src,o.n,A.str(o.res));continue}
    const d0=dif(r),d1=P(dif(o.res)),s='('+A.str(A.get(r,sp))+')';v='differs';
    for(const c of[d0,'-'+d0,d0+'/'+s,'-'+d0+'/'+s,d0+'*'+s,'-'+d0+'*'+s]){const w=A.spotCheck(P(c),d1,C).v;if(w==='same'){v='same';break}if(w==='unknown')v='unknown'}}
   else{v=A.spotCheck(r,o.res,C).v;if(v==='unknown'&&ops.size)v=matSame(r,o.res,ops)}
   if(v==='same')same++;else if(v==='unknown'){unknown++;if(process.argv.includes('--unknown'))console.log('UNJUDGED',src,'|',o.n,'|',A.str(o.res))}
   else{bad++;console.log('DIFFERS',src,'|',A.str(A.get(r,sp)),'->',A.str(A.get(r,dp)),side,'|',o.n,'|',A.str(o.res))}}}}
console.log(`${lines} lines, ${drags} drags of ${kinds.size} kinds: ${same} agree numerically, ${unknown} could not be judged, ${bad} wrong`);
if(process.argv.includes('--kinds'))console.log([...kinds].sort().map(([k,v])=>String(v).padStart(5)+'  '+k).join('\n'));
console.log(bad?'SOUNDNESS FAILED':'ALL OK soundness');process.exit(bad?1:0);
