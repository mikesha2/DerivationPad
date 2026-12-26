const D=require('path').join(__dirname,'../src/');for(const f of ['core','rules','matrix','check','latex'])require(D+'alg-'+f+'.js');
const A=globalThis.ALG,C={assume:{},dim:4};let fails=0;
const same=(tex,plain)=>{try{const a=A.parse(tex,C),b=A.parse(plain,C);if(A.key(a)!==A.key(b)){fails++;console.log('FAIL',tex,'read as',A.str(a),'wanted',A.str(b))}}catch(e){fails++;console.log('FAIL',tex,e.message)}};
const B=String.raw;
same(B`\frac{a b + a c}{a d} + \frac{1}{d}`,'(a*b + a*c)/(a*d) + 1/d');same(B`\sqrt{1-\frac{V^2}{c^2}}`,'sqrt(1 - V^2/c^2)');
same(B`\frac{\partial L}{\partial q}`,'pdiff(L, q)');same(B`\frac{d}{dt}\left(m v\right)`,'diff(m*v, t)');same(B`\frac{\mathrm{d}x}{\mathrm{d}t}`,'diff(x, t)');
same(B`\frac{d^2 x}{dt^2} + \omega^2 x = 0`,'diff(diff(x,t),t) + omega^2*x = 0');same(B`\int_0^\infty e^{-a x^2} \, dx`,'int(exp(-a*x^2), x, 0, oo)');
same(B`\int f(x)\,\mathrm{d}x`,'int(f(x), x)');same(B`\sum_{n=0}^{\infty} \frac{x^n}{n!}`,'sum(x^n/n!, n, 0, oo)');same(B`\lim_{x \to 0} \frac{\sin x}{x}`,'lim(sin(x)/x, x, 0)');
same(B`\sin^2\theta + \cos^2 \theta`,'sin(theta)^2 + cos(theta)^2');same(B`\ln(1+x)`,'log(1+x)');same(B`g_{\mu\nu} A^{\nu}`,'g_{mu nu}*A^nu');
same(B`\delta_{ij} x_j`,'delta_{ij}*x_j');same(B`\varepsilon_{ijk} a_j b_k`,'eps_{ijk}*a_j*b_k');same(B`\Gamma^{\lambda}{}_{\mu\nu}`,'Gamma^lambda_{mu nu}');
same(B`\hat{H}\psi = E\psi`,'hat(H)*psi = E*psi');same(B`\left(\frac{\partial S}{\partial V}\right)_{T}`,'pdiff(S, V, T)');same(B`\binom{n}{k}`,'binom(n,k)');
same(B`\left|x\right|`,'abs(x)');same(B`\partial_\mu A^\mu`,'D_mu(A^mu)');same(B`\dot{x}^2`,'diff(x,t)^2');same(B`\delta(x-a)`,'dirac(x - a)');
same(B`[x, p] = \mathrm{i}\hbar`,'[x, p] = I*hbar');same(B`\frac{\delta F}{\delta f}`,'fdiff(F, f)');
/* the pad reads its own LaTeX output back */
for(const x of ['(a*b + a*c)/(a*d) + 1/d','m*diff(diff(x,t),t) + k*x = 0','int(exp(-a*x^2 + b*x), x, -oo, oo)','sum(x^n/n!, n, 0, oo)','sqrt(1 - V^2/c^2)','pdiff(S, V, T)','binom(n,k)*a^k','eps_{ijk}*eps_{imn}','g_{^mu ^nu}*A_{nu}','hat(H)*psi','lim(sin(x)/x, x, 0)','diff(f(x)*g(x), x)','D_mu(A_{^mu})','exp(-beta*H)','abs(x)^2','x^(1/3)','[A, B]*C','dirac(x - a)*f(x)','n!/(k!*(n-k)!)','Gamma_{^lambda mu nu}','R_{^rho sigma mu nu}'])same(A.tex(A.parse(x,C),C,true),x);
for(const bad of [B`x \pm y`,B`\nabla f`,B`\int f(x)`]){let threw=false;try{A.parse(bad,C)}catch(e){threw=true}if(!threw){fails++;console.log('FAIL should be refused:',bad)}}
console.log(fails?fails+' FAILED':'ALL OK latex');process.exit(fails?1:0);
