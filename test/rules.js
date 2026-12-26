const D=require('path').join(__dirname,'../src/');require(D+'alg-core.js');require(D+'alg-rules.js');try{require(D+'alg-matrix.js')}catch(e){}
const A=globalThis.ALG;let C={assume:{A:{field:'operator'},B:{field:'operator'},H:{field:'hermitian'},M:{field:'matrix'},P:{field:'matrix'},epsilon:{field:'infinitesimal'},a:{field:'positive'}},dim:3};
const K=()=>({C,eqs:[]});let fails=0;
// find path of first subterm matching string (by key), or root
function pathOf(root,sub){if(!sub)return[];const k=A.key(A.parse(sub,C));let res=null;(function go(e,p){if(res)return;if(A.key(e)===k){res=p;return}if(e.a)e.a.forEach((x,i)=>go(x,p.concat([i])))})(root,[]);if(!res)throw new Error('no subterm '+sub);return res}
function R(src,sub,name,want,ans){const root=A.parse(src,C),opts=A.options(root,pathOf(root,sub),K());let o=opts.find(o=>o.n.startsWith(name));
 if(!o){fails++;console.log('MISSING',src,'|',name,'| have:',opts.map(o=>o.n).join('; ').slice(0,300));return}
 if(o.ask){o=o.make(ans);if(!o){fails++;console.log('ASKFAIL',src,name);return}}
 const got=A.str(o.res);if(want!==undefined&&got!==want){fails++;console.log('DIFF',src,'|',name,'\n   got ',got,'\n   want',want)}else console.log('ok',name,'::',got,o.cond&&o.cond.length?'  {'+o.cond.join(' ; ')+'}':'');return o}
function Dg(src,s,d,side,name,want){const root=A.parse(src,C),o=A.drag(root,pathOf(root,s),pathOf(root,d),side,K()),x=o.find(q=>q.n.startsWith(name));
 if(!x){fails++;console.log('DRAG MISSING',src,name,'| have',o.map(q=>q.n+' => '+A.str(q.res)).join(' ; '));return}const got=A.str(x.res);if(want!==undefined&&got!==want){fails++;console.log('DRAG DIFF',src,name,'\n   got ',got,'\n   want',want)}else console.log('ok drag',name,'::',got,x.cond.length?'{'+x.cond.join(';')+'}':'')}
R('a*b + a*c','','Factor out the common','a*(b + c)');
R('6x^2y + 9x y^2','','Factor out the common','3*x*y*(2*x + 3*y)');
R('A B + A A','','Factor out the common','A*(B + A)');
R('(a+b)(c+d)','','Distribute','a*c + a*d + b*c + b*d');
R('(x+y)^2','','Distribute','x^2 + 2*x*y + y^2');
R('x^2 - 9','','Difference of squares','(x - 3)*(x + 3)');
R('x^2 - 5x + 6','','Factor the quadratic');
R('x^2 + b x + c','','Complete the square in x');
R('1/x + 1/y','','Combine into one fraction','(y + x)/(x*y)');
R('1/(x+1) + 2/(x+1)^2','','Combine into one fraction');
R('(x^2 y)/(x y^3)','','Cancel common factors');
R('(x^2 + x y)/(x z)','','Cancel common factors');
R('(a+b)/c','','Split the fraction','a/c + b/c');
R('1/(x^2-1)','','Partial fractions');
R('log(x y)','','Logarithm','log(x) + log(y)');
R('sin(x)^2 + cos(x)^2 + 3','','Pythagorean','4');
R('exp(I x)','','Euler','cos(x) + I*sin(x)');
R('[A, B*A]','','Commutator with a product');
R('[A,B]','','Write out the commutator','A*B - B*A');
R('dag(A*B)','','Adjoint of a product','dag(B)*dag(A)');
R('dag(H)','','Self-adjoint','H');
R('H','','Spectral theorem');
R('M','','Jordan');
R('exp(P*M*inv(P))','','Function of a similarity');
R('delta_ij a_j b_i','','Contract the Kronecker','a_{i}*b_{i}');
R('eps_ijk eps_ilm a_j b_k','','ε–ε');
R('eps_ijk a_j a_k','','Symmetric times','0');
R('D_i(x_j x_j)','','Product rule');
R('D_i(x_j x_j)','','Differentiate completely','2*x_{i}');
R('diff(x^2 sin(x),x)','','Product rule');
R('diff(sin(x^2),x)','','Chain rule');
R('int(x exp(x),x)','','Integrate by parts with u = x');
R('int(x^2 + cos(x),x,0,1)','','Antiderivative');
R('int(int(f(x,y),x,0,1),y,0,2)','','Fubini');
R('int(f(x) dirac(x-a),x,-oo,oo)','','Sifting','f(a)');
R('int(exp(-a x^2),x,-oo,oo)','','Gaussian');
R('int(2x cos(x^2),x)','','Substitution',undefined,'u = x^2');
R('sqrt(1+x)','','Taylor',undefined,'x, 0, 2');
R('f(x+epsilon)','','Expand to first order');
R('a + b epsilon + c epsilon^2','','Keep terms up to order 1');
R('lim((x^2 + 2 x h + h^2 - x^2)/h, h, 0)','','Limit by');
const o=R('fdiff(int(f(x)^2,x),f(y))','','Definition as a limit');
R('fdiff(int(f(x)^2,x),f(y))','','Functional derivative passes');
R('FT(diff(f(x),x))','','Derivative rule');
R('FT(x f(x))','','Multiplication by x');
R('FT(dirac(x-a))','','Transform of a delta');
R('FT(exp(-a x^2))','','Transform of a Gaussian');
R('FT(f(x))','','Write out the definition');
R('x^2 + y^2 = 1','','Differentiate both sides',undefined,'x; y');
R('a x + b = c','x','Solve for');
R('a x + b = c','b','Subtract from both','a*x = c - b');
R('d(x^2 y)','','Total differential');
R('A*B','A','Move right past');
Dg('a*b + a*c','a','a*b + a*c','L','Factor out','a*(b + c)');
Dg('x (y + z)','x','y','L','Distribute','x*y + x*z');
Dg('(y + z) A','A','y','L','Distribute','y*A + z*A');
Dg('a x + b = c','b','c','L','Subtract','a*x = c - b');
Dg('a x = c','a','c','L','Divide','x = c/a');
Dg('(x y)/(x z)','x','z','L','Cancel');
Dg('2x + 3x + y','2x','3x','L','Combine like','5*x + y');
Dg('1/x + 1/y','1/x','1/y','L','Combine the two','(y + x)/(x*y)');
Dg('A*B','A','B','L','Swap non-commuting');
Dg('delta_ij a_j','delta_ij','a_j','L','Contract','a_{i}');
Dg('int(a f(x),x)','a','int(a f(x),x)','L','Take the constant','a*int(f(x), x)');
Dg('diff(x^2 sin(x),x)','diff(x^2 sin(x),x)','sin(x)','L','Product rule');
console.log(fails?fails+' FAILURES':'ALL OK','rules:',A.catalogue().length);
console.log('--- matrices');
for(const m of ['[[2,1],[1,2]]','[[1,1],[0,1]]','[[2,1],[1,1]]','[[0,-I],[I,0]]','[[0,1],[-1,0]]','[[2,0,0],[0,3,1],[0,0,3]]','[[1,2],[3,4]]','[[5,4,2,1],[0,1,-1,-1],[-1,-1,3,0],[1,1,-1,2]]','[[2,1,0],[1,2,1],[0,1,2]]','[[4,1],[2,3]]']){
 const root=A.parse(m,C),o=A.options(root,[],K()).find(o=>o.g==='Matrices'&&/Diagonalize|Jordan/.test(o.n));
 if(!o){console.log('NO DECOMP',m);continue}
 // verify numerically by multiplying out
 let r=o.res;for(let k=0;k<2;k++){const q=A.options(r,[],K()).find(o=>o.n.startsWith('Multiply the matrices'));r=q.res}
 const back=A.tidy(A.expandAll(r,C),C);const same=A.str(A.tidy(back,C));
 console.log(o.n.slice(0,40),'|',A.str(o.res).slice(0,150),'| product:',same.slice(0,80))}
R('det([[a,b],[c,d]])','','Determinant');R('inv([[1,2],[3,4]])','','Inverse');R('[[1,2],[3,4]]*[[x],[y]]','','Multiply the matrices');R('exp([[a,0],[0,b]])','','Exponential');R('dag([[1,I],[2,3]])','','Adjoint');
