const D=require('path').join(__dirname,'../src/');require(D+'alg-core.js');require(D+'alg-rules.js');require(D+'alg-matrix.js');
const A=globalThis.ALG;
function run(title,start,assume,defs,steps){let C={assume:JSON.parse(JSON.stringify(assume||{})),dim:3};let root=A.parse(start,C);const eqs=(defs||[]).map((d,i)=>({label:'definition '+(i+1),e:A.parse(d,C)}));
 console.log('\n== '+title+'\n   '+A.str(root));
 for(const st of steps){const[name,ans,pick]=Array.isArray(st)?st:[st];let done=false;const paths=[];(function go(e,p){paths.push(p);if(e.a)e.a.forEach((x,i)=>go(x,p.concat([i])))})(root,[]);
  let seen=0;for(const p of paths){let opts;try{opts=A.options(root,p,{C,eqs})}catch(e){console.log('  THROW',e.message);continue}let o=opts.find(o=>o.n.startsWith(name));if(!o)continue;if(pick&&seen++<pick)continue;
   if(o.ask){o=o.make(ans);if(!o)continue}root=o.res;if(o.assume)Object.assign(C.assume,o.assume);console.log('  '+(o.n||name)+(o.cond&&o.cond.length?'  {'+o.cond.join('; ')+'}':'')+'\n   '+A.str(root));done=true;break}
  if(!done){console.log('  !! STUCK at "'+name+'"');return false}}return true}
let ok=true;
ok&=run('functional derivative','fdiff(int(f(x)^2, x, -oo, oo), f(y))',{},[],['Definition as a limit','Distribute','Linearity: split','Tidy up','Constant factor out','Constant factor out','Split the fraction','Cancel common','Cancel common','Limit by direct','Sifting']);
ok&=run('eps-eps','eps_{ijk} a_j eps_{klm} b_l c_m',{},[],['ε–ε','Distribute','Contract','Contract','Contract','Contract']);
ok&=run('grad r','D_i(sqrt(x_j x_j))',{},[],['Power rule, then chain','Product rule','∂x_j','∂x_j','Contract','Contract','Tidy up']);
ok&=run('commutator','[x*p, p]',{x:{field:'operator'},p:{field:'operator'}},['[x,p] = I*hbar'],['Commutator with a product: [AB,C]','The two commute','Substitute definition 1']);
ok&=run('diffusion FT','pdiff(u(x,t), t) = kappa*pdiff(pdiff(u(x,t), x), x)',{kappa:{field:'positive'}},[],[['Fourier transform both',"x, k"],'A derivative in another','Constant factor out of the transform','Derivative rule','Derivative rule']);
ok&=run('implicit','x^2 + y^2 = R^2',{y:{dep:['x']},R:{field:'constant'}},[],[['Differentiate both sides','x'],'Linearity of the derivative','Power rule','Power rule, then chain','Derivative of a constant']);
ok&=run('spectral','exp(-beta*H)',{H:{field:'hermitian'},beta:{field:'positive'}},[],['Spectral theorem']);
ok&=run('taylor','(sqrt(1 + epsilon) - 1)/epsilon',{epsilon:{field:'infinitesimal'}},[],[['Taylor expansion','epsilon, 0, 2'],'Split the fraction','Cancel common']);
ok&=run('fubini','int(int(exp(-x*y), y, 0, oo), x, 1, 2)',{},[],['Fubini','Antiderivative']);
ok&=run('gaussian','int(exp(-a*x^2 + b*x), x, -oo, oo)',{a:{field:'positive'}},[],['Gaussian integral']);
ok&=run('by parts','int(x*cos(x), x, 0, pi)',{},[],['Integrate by parts with u = x','Antiderivative','Evaluate at the limits','Evaluate at the limits']);
ok&=run('complete square','a*x^2 + b*x + c = 0',{},[],['Complete the square in x']);
console.log(ok?'\nALL SCRIPTS RAN':'\nSOME STUCK');
