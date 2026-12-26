/* Hand-derivation algebra: expression trees, parser, LaTeX printer, light simplifier, calculus helpers.
   Nothing here decides a derivation; rules (alg-rules.js) are applied one at a time by the reader. */
(function(G){'use strict';
const A=G.ALG={};
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a||1};
const N=(n,d=1)=>{if(d<0){n=-n;d=-d}const g=gcd(n,d);return{t:'num',n:n/g,d:d/g}};
const S=name=>({t:'sym',name}),X=(name,...ix)=>({t:'idx',name,ix});
const mk=(t,...a)=>({t,a}),add=(...a)=>mk('add',...a),mul=(...a)=>mk('mul',...a),pow=(b,e)=>mk('pow',b,e),frac=(a,b)=>mk('frac',a,b),eq=(a,b)=>mk('eq',a,b),par=a=>mk('par',a);
const fn=(name,...a)=>({t:'fn',name,a}),neg=x=>mul(N(-1),x),ZERO=N(0),ONE=N(1),HALF=N(1,2),I=S('I'),OO=S('oo');
const isNum=(e,v)=>e.t==='num'&&(v===undefined||(e.n===v&&e.d===1));
const isInt=e=>e.t==='num'&&e.d===1;
const nadd=(x,y)=>N(x.n*y.d+y.n*x.d,x.d*y.d),nmul=(x,y)=>N(x.n*y.n,x.d*y.d),ninv=x=>N(x.d,x.n);
const npow=(x,k)=>{let r=ONE;const b=k<0?ninv(x):x;for(let i=0;i<Math.abs(k);i++)r=nmul(r,b);return r};
const key=e=>e.t==='num'?e.n+'/'+e.d:e.t==='sym'?'$'+e.name:e.t==='idx'?'$'+e.name+'_'+e.ix.map((x,k)=>(e.u&&e.u[k]?'^':'')+x).join(','):e.t+(e.name?':'+e.name:'')+(e.d?"'"+e.d:'')+(e.p?'p':'')+(e.h?'|'+e.h.map(key).join(',')+'|':'')+(e.t==='mat'?e.r+'x'+e.c:'')+'('+e.a.map(key).join(',')+')';
const get=(e,p)=>{for(const i of p)e=e.a[i];return e};
const put=(e,p,x,i=0)=>i===p.length?x:{...e,a:e.a.map((c,j)=>j===p[i]?put(c,p,x,i+1):c)};
const map=(e,f)=>e.a?{...e,a:e.a.map(f)}:e;
const any=(e,f)=>f(e)||(e.a?e.a.some(x=>any(x,f)):false);
const BIND={der:1,int:1,sum:1,lim:1};
function subs(e,from,to){const k=key(from),go=e=>{if(key(e)===k)return to;if(!e.a)return e;const b=BIND[e.t];return{...e,a:e.a.map((c,i)=>b&&i===1?c:go(c))}};return go(e)}
const syms=(e,out=new Set())=>{if(e.t==='sym')out.add(e.name);else if(e.t==='idx'&&e.name!=='delta'&&e.name!=='eps')out.add(e.name);if(e.t==='fn'&&e.user)out.add(e.name);if(e.a)e.a.forEach(x=>syms(x,out));return out};
const facs=e=>e.t==='mul'?e.a:[e],terms=e=>e.t==='add'?e.a:[e];
const negc=e=>e.t==='num'?e.n<0:e.t==='mul'&&e.a[0].t==='num'&&e.a[0].n<0;

/* ---- assumptions ---- */
const OPF=new Set(['operator','matrix','hermitian','unitary','diagonal']);
const CONSTS=new Set(['I','pi','oo','hbar']);
const fld=(C,n)=>(C.assume[n]&&C.assume[n].field)||'real';
const deps=(C,n,seen=new Set())=>{const d=(C.assume[n]&&C.assume[n].dep)||[];let out=[...d];for(const x of d)if(!seen.has(x)){seen.add(x);out=out.concat(deps(C,x,seen))}return out};
const SCALARFN=new Set(['det','tr']);
function isOp(e,C){if(e.t==='mat')return true;if(e.t==='sym'||e.t==='idx')return OPF.has(fld(C,e.name));if(e.t==='fn'&&SCALARFN.has(e.name))return false;return e.a?e.a.some(x=>isOp(x,C)):false}
const baseOf=f=>f.t==='pow'?f.a[0]:f.t==='fn'&&(f.name==='inv'||f.name==='exp')?f.a[0]:f;
function commute(a,b,C){if(!isOp(a,C)||!isOp(b,C))return true;const x=baseOf(a),y=baseOf(b);if(key(x)===key(y))return true;
 const diag=z=>z.t==='sym'&&fld(C,z.name)==='diagonal';return diag(x)&&diag(y)}
function depends(e,v,C){if(e.t==='num')return false;
 /* differentiating with respect to a velocity or a function value: it is an independent variable, present only where it literally occurs */
 if(v.t!=='sym'&&v.t!=='idx'){const k=key(v);return any(e,x=>key(x)===k)}
 /* with respect to a coordinate q(t): its own derivatives q', q'' count as independent of it */
 if(e.t==='der'&&v.t==='sym'&&deps(C,v.name).length){let b=e;while(b.t==='der')b=b.a[0];if(key(b)===key(v))return false}
 if(e.t==='sym')return(v.t==='sym'&&e.name===v.name)||deps(C,e.name).includes(v.name);
 if(e.t==='idx'){if(e.name==='delta'||e.name==='eps')return false;return(v.t==='idx'&&e.name===v.name)||(v.t==='sym'&&e.name===v.name)||deps(C,e.name).includes(v.name)}
 if((e.t==='int'||e.t==='sum')&&e.a.length>2&&key(e.a[1])===key(v))return depends(e.a[2],v,C)||depends(e.a[3],v,C);
 if(e.t==='fn'&&e.user&&deps(C,e.name).includes(v.name))return true;
 return e.a.some(x=>depends(x,v,C))}
function positive(e,C){if(e.t==='num')return e.n>0;if(e.t==='sym')return fld(C,e.name)==='positive'||e.name==='pi'||e.name==='hbar';
 if(e.t==='fn')return e.name==='exp'&&real(e.a[0],C)||(e.name==='abs'&&false);
 if(e.t==='pow')return positive(e.a[0],C)||(isInt(e.a[1])&&e.a[1].n%2===0&&real(e.a[0],C)&&false);
 if(e.t==='mul'||e.t==='add'||e.t==='frac')return e.a.every(x=>positive(x,C));return false}
function real(e,C){return!any(e,x=>(x.t==='sym'&&(x.name==='I'||fld(C,x.name)==='complex'||OPF.has(fld(C,x.name))))||(x.t==='idx'&&fld(C,x.name)==='complex')||x.t==='mat')}

/* ---- parser ---- */
const GREEK='alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa lambda mu nu xi rho sigma tau upsilon phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega hbar ell'.split(' ');
const FN1='sin cos tan exp log ln sqrt sinh cosh tanh abs atan asin acos dirac step det tr inv transpose dag conj O d Re Im eye factorial binom'.split(' ');
const FORMS='diff pdiff int sum lim fdiff FT IFT comm D'.split(' ');
const ACC='hat bar tilde vec check'.split(' ');
/* accented symbols: the accent is part of the name (x~hat); these helpers split and rebuild it */
const unacc=name=>{const p=name.split('_'),[b,...ac]=p[0].split('~');return[[b,...p.slice(1)].join('_'),ac]},accName=(name,a)=>{const p=name.split('_');p[0]+='~'+a;return p.join('_')},accStr=(name,tail='')=>{const[b,ac]=unacc(name);return ac.reduce((x,a)=>a+'('+x+')',b+tail)};
const USERFN='f g h F G psi phi Psi Phi u'.split(' ');
function lex(s,C){const names=[...new Set([...GREEK,...FN1,...FORMS,...ACC,'oo','pi','eps','dag',...Object.keys(C.assume||{}).filter(n=>/^[A-Za-z]+$/.test(n))])].sort((a,b)=>b.length-a.length);
 s=s.replace(/[−–]/g,'-').replace(/[·×]/g,'*').replace(/†/g,'^dag').replace(/\*\*/g,'^').replace(/\\/g,'');const out=[];let i=0;
 while(i<s.length){const c=s[i],sp=i>0&&/\s/.test(s[i-1]);if(/\s/.test(c)){i++;continue}
  if(/[0-9.]/.test(c)){let j=i;while(j<s.length&&/[0-9.]/.test(s[j]))j++;out.push({k:'num',v:s.slice(i,j),sp});i=j;continue}
  if(/[A-Za-z]/.test(c)){let j=i;while(j<s.length&&/[A-Za-z]/.test(s[j]))j++;let run=s.slice(i,j),first=true;
   while(run){/* an accent name counts only when written as a call: hat(x) */const m=names.find(n=>run.startsWith(n)&&(!ACC.includes(n)||(run===n&&s[j]==='(')))||run[0];out.push({k:'id',v:m,sp:first&&sp});first=false;run=run.slice(m.length)}i=j;continue}
  out.push({k:c,v:c,sp});i++}
 return out}
function parse(src,C){C=C||{assume:{}};const tk=lex(src,C);let i=0;
 /* names written somewhere in this line with an index list: for them ^mu is an index, not a power */
 const IDXN=new Set();for(let j=0;j+2<tk.length;j++)if(tk[j].k==='id'&&tk[j+1].k==='_'&&(tk[j+2].k==='{'||/^(?:[ijkl]|alpha|beta|gamma|mu|nu|lambda|sigma|rho|kappa|tau)$/.test(tk[j+2].v)))IDXN.add(tk[j].v);
 /* Greek letters used as an index somewhere in this line: after ^ they are an upper index */
 const UPX=new Set();for(let j=0;j+1<tk.length;j++)if(tk[j].k==='^'&&!(j>0&&tk[j-1].k==='id'&&tk[j-1].v==='e')){const o=[];if(tk[j+1].k==='{'){for(let q=j+2;tk[q]&&tk[q].k!=='}';q++)if(tk[q].k!==',')o.push(tk[q])}else o.push(tk[j+1]);if(o.length&&o.every(x=>x.k==='id'&&(x.v==='kappa'||x.v==='tau')))o.forEach(x=>UPX.add(x.v))}
 const IXS=new Set();for(let j=0;j+1<tk.length;j++)if(tk[j].k==='_'){if(tk[j+1].k==='{'){for(let q=j+2;tk[q]&&tk[q].k!=='}';q++)if(tk[q].k==='id')IXS.add(tk[q].v)}else if(tk[j+1].k==='id')IXS.add(tk[j+1].v)}
 const pk=()=>tk[i],at=k=>tk[i]&&tk[i].k===k,eat=k=>{if(!at(k))throw new Error('Expected "'+k+'" '+(tk[i]?'before "'+tk[i].v+'"':'at the end'));return tk[i++]};
 const isFn=n=>FN1.includes(n)||FORMS.includes(n)||USERFN.includes(n)||fld(C,n)==='function';
 const args=()=>{eat('(');const a=[];if(!at(')'))do a.push(expr());while(at(',')&&i++);eat(')');return a};
 const need=(a,n,name)=>{if(a.length<n)throw new Error(name+' needs '+n+' arguments');return a};
 function expr(){const l=sum();if(at('=')){i++;return eq(l,sum())}return l}
 function sum(){let a=[term()];while(at('+')||at('-')){const m=tk[i++].k==='-';const t=term();a.push(m?neg(t):t)}return a.length>1?add(...a):a[0]}
 const startsAtom=()=>tk[i]&&(at('num')||at('id')||at('(')||at('[')||at('{'));
 function term(){let l=unary();for(;;){if(at('*')){i++;l=mul(l,unary())}else if(at('/')){i++;l=frac(l,unary())}else if(startsAtom())l=mul(l,power());else return l}}
 function unary(){if(at('-')){i++;return neg(unary())}if(at('+')){i++;return unary()}return power()}
 function power(){let b=atom();while(at('!')){i++;b=fn('factorial',b)}while(at('^')){i++;
   if(at('id')&&pk().v==='dag'){i++;b=fn('dag',b)}else if(at('*')){i++;b=fn('conj',b)}else if(at('id')&&pk().v==='T'&&!at('(')){i++;b=fn('transpose',b)}
   else{const x=at('-')?(i++,neg(atom())):atom();b=b.t==='sym'&&b.name==='e'?fn('exp',x):pow(b,x)}}return b}
 function index(){eat('_');const ix=[];if(at('{')){i++;while(!at('}')){if(!tk[i])throw new Error('Unclosed {');if(at('^')){i++;if(!tk[i]||at('}'))throw new Error('Index missing after ^');ix.push('^'+tk[i].v)}else if(!at(','))ix.push(tk[i].v);i++}i++}else{if(!tk[i])throw new Error('Index missing');ix.push(tk[i++].v)}return ix}
 function atom(){const t=tk[i];if(!t)throw new Error('The expression ends too early');
  if(t.k==='num'){i++;const[a,b='']=t.v.split('.');return N(parseInt((a||'0')+b,10),Math.pow(10,b.length))}
  if(t.k==='('||t.k==='{'){i++;const e=expr();eat(t.k==='('?')':'}');return e}
  if(t.k==='['){i++;if(at('[')){const rows=[];do{eat('[');const r=[];do r.push(expr());while(at(',')&&i++);eat(']');rows.push(r)}while(at(',')&&i++);eat(']');
     if(rows.some(r=>r.length!==rows[0].length))throw new Error('Matrix rows have different lengths');return{t:'mat',r:rows.length,c:rows[0].length,a:rows.flat()}}
    const a=expr();eat(',');const b=expr();eat(']');return mk('comm',a,b)}
  if(t.k!=='id')throw new Error('Unexpected "'+t.v+'"');
  i++;const n=t.v;let d=0;
  if(ACC.includes(n)&&at('(')){i++;const x=atom();eat(')');if(x.t!=='sym'&&x.t!=='idx')throw new Error(n+'( ) takes a single symbol, e.g. '+n+'(x) or '+n+'(x_i)');return{...x,name:accName(x.name,n)}}
  if(n==='D'&&at('_')){const ix=index();const a=args(),up=ix[0][0]==='^';return{t:'der',a:[need(a,1,'D_i')[0],up?{...X('x',ix[0].slice(1)),u:[1]}:X('x',...ix)],p:1}}
  let name=n,ix=null,up=null,k=null;
  /* A^mu, A^{mu nu}: Greek upper indices, read as such only where a power is not meant: on delta, eps, the metric g or eta,
     a symbol declared a tensor, or a symbol that already carries indices. A_{^mu nu} is the explicit form and works everywhere. */
  const UPL=/^(?:alpha|beta|gamma|mu|nu|lambda|sigma|rho|kappa|tau)$/,upOK=()=>k!==null||IDXN.has(n)||n==='delta'||n==='eps'||n==='g'||n==='eta'||fld(C,n)==='tensor';
  const upGroup=()=>{if(!at('^')||n==='e')return null;/* e^tau is always the exponential */const t1=tk[i+1];if(!t1)return null;const ok=upOK();if(t1.k==='id'&&UPL.test(t1.v)&&(ok||IXS.has(t1.v)||(tk[i+2]&&tk[i+2].k==='_'))){i+=2;return['^'+t1.v]}
   if(t1.k==='{'){let j=i+2;const o=[];while(tk[j]&&tk[j].k!=='}'){if(tk[j].k!==','){if(tk[j].k!=='id'||!UPL.test(tk[j].v))return null;o.push('^'+tk[j].v)}j++}if(!tk[j]||!o.length||!(ok||o.some(x=>IXS.has(x.slice(1)))||(tk[j+1]&&tk[j+1].k==='_')))return null;i=j+1;return o}return null};
  if(at('_')){k=index();if((n==='delta'||n==='eps')&&k.length===1&&!at('(')){const want=n==='delta'?2:3;while(k.length<want&&at('id')&&!pk().sp)k.push(tk[i++].v)}}
  for(;;){const g=k!==null&&at('_')?index():upGroup();if(!g)break;k=(k||[]).concat(g)}
  if(k){const anyUp=k.some(x=>x[0]==='^');
   const IXL=/^(?:[ijklmnab]|alpha|beta|gamma|mu|nu|lambda|sigma|rho)$/,tens=n==='delta'||n==='eps';/* kappa and tau are indices when the same letter stands as an upper index in the line */const label=!anyUp&&k.length===1&&!tens&&!UPX.has(k[0])&&(/^[0-9]+$/.test(k[0])||/^[A-Z]$/.test(k[0])||!IXL.test(k[0])||!!(C.assume&&C.assume[n+'_'+k[0]])||(k[0].length>1&&!GREEK.includes(k[0])));if(label)name=n+'_'+k[0];else{ix=k.map(x=>x.replace(/^\^/,''));if(anyUp)up=k.map(x=>x[0]==='^'?1:0)}}
  while(at("'")){i++;d++}
  if(at('(')&&!ix&&isFn(name)){const a=args();switch(name){
   case'sqrt':return pow(need(a,1,name)[0],HALF);case'ln':return fn('log',a[0]);
   case'diff':case'pdiff':{need(a,2,name);if(name==='pdiff'&&a[2]&&!isInt(a[2]))return{t:'der',a:[a[0],a[1]],p:1,h:a.slice(2)};let e=a[0];const k=a[2]&&isInt(a[2])?a[2].n:1;for(let j=0;j<k;j++)e={t:'der',a:[e,a[1]],...(name==='pdiff'?{p:1}:{})};return e}
   case'int':need(a,2,name);return{t:'int',a:a.length>=4?a.slice(0,4):a.slice(0,2)};
   case'sum':return{t:'sum',a:need(a,4,name).slice(0,4)};case'lim':return{t:'lim',a:need(a,3,name).slice(0,3)};
   case'fdiff':return{t:'fder',a:need(a,2,name).slice(0,2)};
   case'FT':return fn('FT',a[0],a[1]||S('x'),a[2]||S('k'));case'IFT':return fn('IFT',a[0],a[1]||S('k'),a[2]||S('x'));
   case'comm':return mk('comm',...need(a,2,name).slice(0,2));
   case'eye':{const k=isInt(a[0]||ZERO)?a[0].n:0;if(k<1||k>8)throw new Error('eye(n) needs a size from 1 to 8');return{t:'mat',r:k,c:k,a:Array.from({length:k*k},(_,q)=>Math.floor(q/k)===q%k?ONE:ZERO)}}
   case'binom':return{t:'fn',name,a:need(a,2,name).slice(0,2)};
   default:if(FN1.includes(name))return{t:'fn',name,a:[need(a,1,name)[0]],...(d?{d}:{})};return{t:'fn',name,a,user:1,...(d?{d}:{})}}}
  if(d)throw new Error("A prime must be followed by an argument, as in f'(x)");
  return ix?(up?{t:'idx',name:n,ix,u:up}:{t:'idx',name:n,ix}):S(name)}
 const e=expr();if(i<tk.length)throw new Error('Unexpected "'+tk[i].v+'"');return simp(e,C)}

/* ---- printers ---- */
const gk=x=>GREEK.includes(x)?'\\'+x:x.length>1?'\\mathrm{'+x+'}':x;
function symTex(name,C){const[b0,...s]=name.split('_'),[b,...ac]=b0.split('~');let t=b==='I'&&!s.length?'\\mathrm{i}':b==='oo'?'{\\infty}':b==='pi'?'{\\pi}':GREEK.includes(b)?'{\\'+b+'}':gk(b);
 for(const a of ac)t='\\'+a+'{'+t+'}';const f=fld(C,name);if(f==='operator'&&!ac.includes('hat'))t='\\hat{'+t+'}';else if(OPF.has(f))t='\\boldsymbol{'+t+'}';return s.length?t+'_{'+s.map(gk).join('')+'}':t}
const STD={sin:'\\sin',cos:'\\cos',tan:'\\tan',log:'\\ln',sinh:'\\sinh',cosh:'\\cosh',tanh:'\\tanh',atan:'\\arctan',asin:'\\arcsin',acos:'\\arccos',det:'\\det',tr:'\\operatorname{tr}',Re:'\\operatorname{Re}',Im:'\\operatorname{Im}',step:'\\theta'};
/* number of dots a derivative node is written with: it must carry the flag, and be an ordinary derivative (up to the third) of a plain symbol */
A.metric1=(g,o,C)=>metric1(g,o,C);A.isMetric=e=>isMetric(e);
A.dotOrder=e=>{if(e.t!=='der'||e.p||e.a[1].t!=='sym')return 0;let k=0,b=e;const v=e.a[1].name;while(b.t==='der'&&!b.p&&b.a[1].t==='sym'&&b.a[1].name===v){b=b.a[0];k++}return k<=3&&(b.t==='sym'||b.t==='idx')?k:0};
A.dotCount=e=>e.t==='der'&&e.dot?A.dotOrder(e):0;
const SUP={dag:'\\dagger',conj:'*',transpose:'\\mathsf{T}',inv:'-1'};
const DD='\\mathop{}\\!\\mathrm{d}';
function tex(root,C,plain){C=C||{assume:{}};
 const W=plain?(p,s)=>s:(p,s)=>'\\htmlData{p='+p+'}{'+s+'}',lr=s=>'\\left('+s+'\\right)';
 /* Newton's notation: a derivative the reader has rewritten with dots (flag dot on the node) is printed as such */
 const dotK=e=>A.dotCount(e);
 const atomic=e=>dotK(e)>0||e.t==='sym'||(e.t==='idx'&&!(e.u&&e.u.some(Boolean)))||(e.t==='num'&&e.n>=0&&e.d===1)||(e.t==='fn'&&!SUP[e.name]&&e.name!=='exp'&&e.name!=='d')||e.t==='par'||e.t==='mat'||e.t==='comm';
 const go=(e,p,o={})=>{let s=body(e,p,o.abs);if(o.wrap)s=lr(s);return W(p,(o.pre||'')+s)};
 const big=e=>e.t==='add'||e.t==='mul'||negc(e)||e.t==='eq';
 function body(e,p,abs){const ch=(j,o)=>go(e.a[j],p+'.'+j,o);
  switch(e.t){
  case'num':{const n=abs?Math.abs(e.n):e.n;return e.d===1?''+n:(n<0?'-':'')+'\\frac{'+Math.abs(n)+'}{'+e.d+'}'}
  case'sym':return symTex(e.name,C);
  case'idx':{let o=e.name==='delta'?'\\delta':e.name==='eps'?'\\varepsilon':symTex(e.name,C);if(!e.u)return o+'_{'+e.ix.map(gk).join(' ')+'}';
   /* upper and lower indices keep their order: T^{\mu}{}_{\nu} */for(let k=0,first=true;k<e.ix.length;first=false){let j=k;while(j<e.ix.length&&!e.u[j]===!e.u[k])j++;o+=(first?'':'{}')+(e.u[k]?'^':'_')+'{'+e.ix.slice(k,j).map(gk).join(' ')+'}';k=j}return o}
  case'add':return e.a.map((x,j)=>{const ng=negc(x);return ch(j,{abs:ng,pre:j?(plain?(ng?'-':'+'):(ng?'{}-{}':'{}+{}')):(ng?'-':''),wrap:x.t==='eq'})}).join('');
  case'mul':{let s='',fs=e.a.map((x,j)=>j),absFirst=false;const c=e.a[0];
   if(c.t==='num'&&c.n<0){if(!abs)s='-';if(c.n===-1&&c.d===1&&e.a.length>1)fs.shift();else absFirst=true}
   fs.forEach((j,k)=>{const x=e.a[j],last=k===fs.length-1,prev=k?e.a[fs[k-1]]:null;
    const wrap=x.t==='add'||x.t==='eq'||(negc(x)&&j>0)||((x.t==='int'||x.t==='sum'||x.t==='lim')&&!last)||(x.t==='der'&&!last&&big(x.a[0]));
    if(prev){const dig=x.t==='num'||(x.t==='pow'&&x.a[0].t==='num')||(x.t==='frac'&&prev.t==='num');if(dig||(prev.t==='num'&&x.t==='num'))s+='\\cdot ';else if(x.t==='fn'&&x.name==='d')s+='\\,';else if(prev.t==='fn'&&STD[prev.name]&&!wrap)s+='\\,'}
    s+=ch(j,{wrap,abs:j===0&&absFirst})});return s}
  case'pow':{const[b,x]=e.a;if(x.t==='num'&&x.n===1&&x.d===2)return'\\sqrt{'+ch(0)+'}';return ch(0,{wrap:!atomic(b)})+'^{'+ch(1)+'}'}
  case'frac':return'\\frac{'+ch(0)+'}{'+ch(1)+'}';
  case'par':return lr(ch(0));
  case'eq':return ch(0)+'='+ch(1);
  case'comm':return'\\left['+ch(0)+','+ch(1)+'\\right]';
  case'mat':{const rows=[];for(let r=0;r<e.r;r++)rows.push(Array.from({length:e.c},(_,c)=>ch(r*e.c+c)).join(' & '));return'\\begin{pmatrix}'+rows.join(' \\\\ ')+'\\end{pmatrix}'}
  case'der':{const[b,v]=e.a,w=big(b)||b.t==='frac';{const k=dotK(e);if(k){let x=e,q=p;for(let i=0;i<k;i++){x=x.a[0];q+='.0'}return['\\dot','\\ddot','\\dddot'][k-1]+'{'+body(x,q)+'}'}}if(v.t==='idx'&&v.name==='x'&&v.ix.length===1)return'\\partial'+(v.u&&v.u[0]?'^':'_')+'{'+gk(v.ix[0])+'}'+ch(0,{wrap:big(b)});
   if(e.h)return'\\left(\\frac{\\partial '+ch(0,{wrap:big(b)})+'}{\\partial '+ch(1)+'}\\right)_{'+e.h.map((x,k)=>body(x,p+'.h'+k)).join(',')+'}';
   const d=e.p||v.t==='idx'?'\\partial ':DD,simple=b.t==='sym'||b.t==='idx'||(b.t==='fn'&&b.user);
   return simple?'\\frac{'+d+ch(0)+'}{'+d+ch(1)+'}':'\\frac{'+d.trim()+'}{'+d+ch(1)+'}'+ch(0,{wrap:w})}
  case'int':return'\\int'+(e.a.length>2?'_{'+ch(2)+'}^{'+ch(3)+'}':'')+' '+ch(0,{wrap:e.a[0].t==='add'||negc(e.a[0])})+'\\,'+DD+ch(1);
  case'sum':return'\\sum_{'+ch(1)+'='+ch(2)+'}^{'+ch(3)+'}'+ch(0,{wrap:e.a[0].t==='add'});
  case'lim':return'\\lim_{'+ch(1)+'\\to '+ch(2)+'}'+ch(0,{wrap:e.a[0].t==='add'});
  case'fder':{const F=e.a[0],simple=F.t==='sym'||(F.t==='fn'&&F.user);return simple?'\\frac{\\delta '+ch(0)+'}{\\delta '+ch(1)+'}':'\\frac{\\delta}{\\delta '+ch(1)+'}'+ch(0,{wrap:true})}
  case'fn':{const pr="'".repeat(e.d||0),a0=e.a[0];
   if(SUP[e.name])return ch(0,{wrap:!atomic(a0)})+'^{'+SUP[e.name]+'}';
   switch(e.name){case'exp':return'e^{'+ch(0)+'}';case'abs':return'\\left|'+ch(0)+'\\right|';case'd':return DD+ch(0,{wrap:!atomic(a0)});
    case'factorial':return ch(0,{wrap:!atomic(a0)})+'!';case'binom':return'\\binom{'+ch(0)+'}{'+(e.a[1]?ch(1):'')+'}';
    case'O':return'\\mathcal{O}'+lr(ch(0));case'dirac':return'\\delta'+pr+lr(ch(0));
    case'eval':return'\\left['+ch(0)+'\\right]_{'+ch(1)+'='+ch(2)+'}^{'+ch(1)+'='+ch(3)+'}';
    case'FT':return'\\mathcal{F}_{'+ch(1)+'\\to '+ch(2)+'}\\left['+ch(0)+'\\right]';case'IFT':return'\\mathcal{F}^{-1}_{'+ch(1)+'\\to '+ch(2)+'}\\left['+ch(0)+'\\right]'}
   return(STD[e.name]||symTex(e.name,C))+pr+lr(e.a.map((_,j)=>ch(j)).join(','))}}
  return'?'}
 return go(root,'r')}
function str(e){const P=(x,need)=>need?'('+str(x)+')':str(x),at=x=>x.t==='sym'||x.t==='idx'||x.t==='fn'||(x.t==='num'&&x.n>=0&&x.d===1)||x.t==='mat'||x.t==='comm'||x.t==='par';
 switch(e.t){case'num':return e.d===1?''+e.n:e.n+'/'+e.d;case'sym':return accStr(e.name);case'idx':return accStr(e.name,'_{'+e.ix.map((x,k)=>(e.u&&e.u[k]?'^':'')+x).join(' ')+'}');
 case'add':return e.a.map((x,i)=>{const s=str(x);return!i?s:s[0]==='-'?'- '+s.slice(1):'+ '+s}).join(' ');
 case'mul':{const m1=isNum(e.a[0],-1)&&e.a.length>1,a=m1?e.a.slice(1):e.a;return(m1?'-':'')+a.map((x,i)=>P(x,x.t==='add'||x.t==='eq'||x.t==='frac'||((i>0||m1)&&negc(x))||(x.t==='num'&&x.d!==1))).join('*')}
 case'pow':return P(e.a[0],!at(e.a[0]))+'^'+P(e.a[1],!at(e.a[1])||(e.a[1].t==='sym'&&/^(?:alpha|beta|gamma|mu|nu|lambda|sigma|rho|kappa|tau)$/.test(e.a[1].name)&&!(e.a[0].t==='sym'&&e.a[0].name==='e'))/* a Greek exponent is bracketed so that it is never read back as an upper index */);
 case'frac':return P(e.a[0],!at(e.a[0]))+'/'+P(e.a[1],!at(e.a[1]));
 case'par':return'('+str(e.a[0])+')';case'eq':return str(e.a[0])+' = '+str(e.a[1]);case'comm':return'['+str(e.a[0])+', '+str(e.a[1])+']';
 case'mat':{const r=[];for(let i=0;i<e.r;i++)r.push('['+e.a.slice(i*e.c,(i+1)*e.c).map(str).join(', ')+']');return'['+r.join(', ')+']'}
 case'der':{const[b,v]=e.a;return v.t==='idx'&&v.name==='x'&&v.ix.length===1?'D_{'+(v.u&&v.u[0]?'^':'')+v.ix[0]+'}('+str(b)+')':(e.p?'pdiff':'diff')+'('+str(b)+', '+str(v)+(e.h?', '+e.h.map(str).join(', '):'')+')'}
 case'fder':return'fdiff('+e.a.map(str).join(', ')+')';
 case'fn':return e.name+"'".repeat(e.d||0)+'('+e.a.map(str).join(', ')+')';
 default:return e.t+'('+e.a.map(str).join(', ')+')'}}

/* ---- light simplifier: arithmetic and structure only, never reorders or combines symbols ---- */
function simp(e,C){if(!e.a)return e;let a=e.a.map(x=>simp(x,C));
 const un=keep=>a=a.map(x=>x.t==='par'&&!keep(x.a[0])?x.a[0]:x);
 switch(e.t){
 case'add':{un(x=>x.t==='add');const out=[];let c=ZERO,ci=-1;for(const x of a)for(const y of x.t==='add'?x.a:[x]){if(y.t==='num'){if(ci<0)ci=out.length;c=nadd(c,y)}else out.push(y)}
  if(!isNum(c,0))out.splice(ci,0,c);return out.length>1?{t:'add',a:out}:out.length?out[0]:ZERO}
 case'mul':{un(x=>x.t==='mul');let c=ONE,ni=0,ip=-1;const out=[];for(const x of a)for(const y of x.t==='mul'?x.a:[x]){if(y.t==='num')c=nmul(c,y);else if(y.t==='sym'&&y.name==='I'){if(ip<0)ip=out.length;ni++}else out.push(y)}
  if(ni>1&&(ni>>1)%2)c=nmul(c,N(-1));if(ni%2)out.splice(ip,0,I);if(c.n===0)return ZERO;if(!isNum(c,1))out.unshift(c);return out.length>1?{t:'mul',a:out}:out.length?out[0]:ONE}
 case'pow':{un(()=>false);const[b,x]=a;if(isNum(x,1))return b;if(isNum(x,0))return ONE;if(isNum(b,1))return ONE;
  if(b.t==='num'&&isInt(x)&&Math.abs(x.n)<=40&&!(b.n===0&&x.n<0)){const r=npow(b,x.n);if(Number.isSafeInteger(r.n)&&Number.isSafeInteger(r.d))return r}
  if(b.t==='num'&&x.t==='num'&&x.d===2&&x.n===1&&b.n>=0){const p=Math.round(Math.sqrt(b.n)),q=Math.round(Math.sqrt(b.d));if(p*p===b.n&&q*q===b.d)return N(p,q)}
  if(b.t==='sym'&&b.name==='I'&&isInt(x)){const k=((x.n%4)+4)%4;return[ONE,I,N(-1),simp(neg(I),C)][k]}
  if(b.t==='pow'&&isInt(x)&&isInt(b.a[1]))return simp(pow(b.a[0],N(x.n*b.a[1].n)),C);
  return{t:'pow',a}}
 case'frac':{un(()=>false);const[n,d]=a;if(isNum(d,1))return n;if(n.t==='num'&&d.t==='num'&&d.n!==0)return nmul(n,ninv(d));if(isNum(n,0)&&!isNum(d,0))return ZERO;
  if(d.t==='num'&&d.n<0)return simp(frac(neg(n),N(-d.n,d.d)),C);return{t:'frac',a}}
 case'par':return a[0].t==='par'||!a[0].a||a[0].t==='fn'||a[0].t==='frac'||a[0].t==='pow'?a[0]:{t:'par',a};
 case'der':un(()=>false);if(a[0].t==='num')return ZERO;return{...e,a};
 case'fn':{un(()=>false);const x=a[0],z=isNum(x,0);
  if(e.name==='exp'&&z)return ONE;if(e.name==='log'&&isNum(x,1))return ZERO;if((e.name==='sin'||e.name==='tan'||e.name==='sinh'||e.name==='atan'||e.name==='d')&&z)return ZERO;if((e.name==='cos'||e.name==='cosh')&&z)return ONE;
  if(e.name==='sin'||e.name==='cos'){const q=x.t==='sym'&&x.name==='pi'?ONE:x.t==='mul'&&x.a.length===2&&x.a[0].t==='num'&&x.a[1].t==='sym'&&x.a[1].name==='pi'?x.a[0]:x.t==='frac'&&x.a[0].t==='sym'&&x.a[0].name==='pi'&&isInt(x.a[1])?N(1,x.a[1].n):null;
   if(q&&q.d<=2){const k=((q.n%(2*q.d))+2*q.d)%(2*q.d);if(e.name==='sin')return q.d===1?ZERO:N(k===1?1:-1);return q.d===2?ZERO:N(k===0?1:-1)}}
  if(e.name==='abs'&&x.t==='num')return N(Math.abs(x.n),x.d);if((e.name==='conj'||e.name==='dag'||e.name==='transpose'||e.name==='Re')&&x.t==='num')return x;if(e.name==='d'&&x.t==='num')return ZERO;
  return{...e,a}}
 default:un(()=>false);return{...e,a}}}
const simpRoot=(e,C)=>{e=simp(e,C);return e.t==='par'?e.a[0]:e};

/* ---- canonical key: equal up to commutativity of + and of commuting factors ---- */
function ck(e,C){if(e.t==='idx'&&e.name==='delta')return'$delta_'+[...e.ix].sort().join(',');if(!e.a)return key(e);if(e.t==='par')return ck(e.a[0],C);const ks=e.a.map(x=>ck(x,C));
 if(e.t==='add')ks.sort();else if(e.t==='mul'){const s=[],o=[];e.a.forEach((x,i)=>(isOp(x,C)?o:s).push(ks[i]));s.sort();return'mul('+s.concat('|',o).join(',')+')'}
 return e.t+(e.name?':'+e.name:'')+(e.d?"'"+e.d:'')+'('+ks.join(',')+')'}

/* ---- tidy: what a person does without comment (collect numbers, like terms, equal bases) ---- */
const EXPB=S('\u0001e');
const be=f=>f.t==='pow'?[f.a[0],f.a[1]]:f.t==='fn'&&f.name==='exp'?[EXPB,f.a[0]]:[f,ONE];
const split=t=>t.t==='num'?[t,ONE]:t.t==='mul'&&t.a[0].t==='num'?[t.a[0],t.a.length===2?t.a[1]:{t:'mul',a:t.a.slice(1)}]:[ONE,t];
function tidy(e,C){if(!e.a)return e;e=simp(map(e,x=>tidy(x,C)),C);if(!e.a)return e;
 if(e.t==='mul'){const out=[];let c=ONE;
  for(const f of e.a){if(f.t==='num'){c=nmul(c,f);continue}const[b,x]=be(f),kb=key(b),op=isOp(f,C);let j=-1;if(any(f,z=>z.t==='idx')){out.push({kb:'\u0004'+out.length,b,x,f});continue}
   for(let i=out.length-1;i>=0;i--){if(out[i].kb===kb){j=i;break}if(op&&isOp(out[i].f,C))break}
   if(j>=0&&(!op||!out.slice(j+1).some(o=>isOp(o.f,C)))){out[j].x=add(out[j].x,x);out[j].m=1}else out.push({kb,b,x,f})}
  let fl=out.map(o=>{if(!o.m)return o.f;const x=tidy(o.x,C);return o.b===EXPB?fn('exp',x):pow(o.b,x)});const fi=fl.findIndex(f=>f.t==='frac');
  if(fi>=0&&!isNum(c,1)){const[cn,n]=split(fl[fi].a[0]),[cd,d]=split(fl[fi].a[1]);if(cd.n){const q=nmul(nmul(c,cn),ninv(cd));if(c.d!==1||!isNum(cd,1)){fl[fi]=frac(mul(N(Math.abs(q.n)),n),mul(N(q.d),d));c=N(q.n<0?-1:1)}}}
  e=simp(mul(c,...fl),C);if(!e.a)return e}
 if(e.t==='pow'&&isInt(e.a[1])){const b=e.a[0];if(b.t==='frac'&&!isOp(b,C))return tidy(frac(pow(b.a[0],e.a[1]),pow(b.a[1],e.a[1])),C);if(b.t==='pow'&&b.a[1].t==='num'&&b.a[0].t==='num'&&b.a[0].n>0)return simp(pow(b.a[0],nmul(b.a[1],e.a[1])),C);
  if(b.t==='mul'&&!b.a.some(f=>isOp(f,C)||any(f,z=>z.t==='idx')))return tidy(mul(...b.a.map(f=>pow(f,e.a[1]))),C)}
 if(e.t==='add'){const out=[];for(const t of e.a){const[c,r]=split(t),k=ck(r,C),o=out.find(o=>o.k===k);if(o){o.c=nadd(o.c,c);o.m=1}else out.push({k,c,r,t})}
  e=simp(add(...out.map(o=>o.m?mul(o.c,o.r):o.t)),C);if(!e.a)return e}
 if(e.t==='frac'){const[cn,n]=split(e.a[0]),[cd,d]=split(e.a[1]);if(!(isNum(cn,1)&&isNum(cd,1))&&cd.n!==0){const q=nmul(cn,ninv(cd));if(q.n!==cn.n||q.d!==cd.n||cd.d!==1||cn.d!==1||q.n<0!==cn.n<0)e=simp(frac(mul(N(q.n),n),mul(N(q.d),d)),C)}}
 return e}
function expand1(e,C){
 if(e.t==='mul'){let acc=[[]];for(const f of e.a){const g=f.t==='par'?f.a[0]:f,ts=g.t==='add'?g.a:[f],nx=[];for(const p of acc)for(const t of ts)nx.push(p.concat([t]));acc=nx}
  return acc.length===1?e:simp(add(...acc.map(p=>mul(...p))),C)}
 if(e.t==='pow'&&e.a[0].t==='add'&&isInt(e.a[1])&&e.a[1].n>=2&&e.a[1].n<=6)return tidy(expand1(mul(...Array(e.a[1].n).fill(e.a[0])),C),C);
 return e}
function expandAll(e,C){e=simp(map(e,x=>expandAll(x,C)),C);if(e.t==='mul'||e.t==='pow')e=expand1(e,C);return e}

/* ---- calculus helpers ---- */
const FD={sin:u=>fn('cos',u),cos:u=>neg(fn('sin',u)),tan:u=>frac(ONE,pow(fn('cos',u),N(2))),exp:u=>fn('exp',u),log:u=>frac(ONE,u),sinh:u=>fn('cosh',u),cosh:u=>fn('sinh',u),tanh:u=>frac(ONE,pow(fn('cosh',u),N(2))),
 atan:u=>frac(ONE,add(ONE,pow(u,N(2)))),asin:u=>frac(ONE,pow(add(ONE,neg(pow(u,N(2)))),HALF)),acos:u=>neg(frac(ONE,pow(add(ONE,neg(pow(u,N(2)))),HALF))),abs:u=>frac(u,fn('abs',u)),step:u=>fn('dirac',u)};
const LINFN=new Set(['dag','conj','tr','transpose','Re','Im']);
function fprime(e){const u=e.a[0];if(FD[e.name])return FD[e.name](u);if(e.name==='dirac'||(e.user&&e.a.length===1))return{...e,d:(e.d||0)+1};return null}
function diff(e,v,C){const D=x=>diff(x,v,C),dep=x=>depends(x,v,C),leave=()=>({t:'der',a:[e,v],...(v.t==='idx'?{p:1}:{})});
 if(key(e)===key(v))return ONE;if(!dep(e))return ZERO;
 switch(e.t){
 case'sym':return leave();
 case'idx':return v.t==='idx'&&e.name===v.name&&e.ix.length===1&&v.ix.length===1?X('delta',e.ix[0],v.ix[0]):leave();
 case'add':return add(...e.a.map(D));
 case'mul':return add(...e.a.map((x,i)=>dep(x)?mul(...e.a.map((y,j)=>j===i?D(x):y)):ZERO));
 case'pow':{const[b,x]=e.a;if(!dep(x))return mul(x,pow(b,add(x,N(-1))),D(b));if(!dep(b))return mul(e,fn('log',b),D(x));return mul(e,add(mul(D(x),fn('log',b)),frac(mul(x,D(b)),b)))}
 case'frac':{const[n,d]=e.a;if(!dep(d))return frac(D(n),d);return frac(add(mul(D(n),d),neg(mul(n,D(d)))),pow(d,N(2)))}
 case'par':return D(e.a[0]);
 case'comm':return add(mk('comm',D(e.a[0]),e.a[1]),mk('comm',e.a[0],D(e.a[1])));
 case'mat':return map(e,D);
 case'int':case'sum':return e.a.length<3||(!dep(e.a[2])&&!dep(e.a[3]))?{...e,a:[D(e.a[0]),...e.a.slice(1)]}:leave();
 case'fn':{if(LINFN.has(e.name))return fn(e.name,D(e.a[0]));if(e.a.length===1){const f=fprime(e);if(f)return mul(f,D(e.a[0]))}return leave()}
 default:return leave()}}
function linear(u,x,C){const a=tidy(diff(u,x,C),C);return!isNum(a,0)&&!depends(a,x,C)?a:null}
function antider(e,x,C){const dep=y=>depends(y,x,C),I=y=>antider(y,x,C);if(!dep(e))return mul(e,x);if(key(e)===key(x))return frac(pow(x,N(2)),N(2));
 if(e.t==='add'){const r=e.a.map(I);return r.every(Boolean)?add(...r):null}
 if(e.t==='mul'){const c=e.a.filter(y=>!dep(y)),r=e.a.filter(dep);if(c.length){const J=I(r.length===1?r[0]:mul(...r));return J&&mul(...c,J)}const t=tidy(e,C);return key(t)!==key(e)?I(t):null}
 if(e.t==='frac'){const[n,d]=e.a;if(!dep(d)){const J=I(n);return J&&frac(J,d)}if(!dep(n)){const L=linear(d,x,C);if(L)return mul(frac(n,L),fn('log',fn('abs',d)));if(d.t==='pow'&&!dep(d.a[1]))return I(mul(n,pow(d.a[0],simp(neg(d.a[1]),C))))}return null}
 if(e.t==='pow'){const[b,k]=e.a,L=linear(b,x,C);if(L&&!dep(k)){if(isNum(k,-1))return frac(fn('log',fn('abs',b)),L);const k1=tidy(add(k,ONE),C);return frac(pow(b,k1),mul(k1,L))}
  if(!dep(b)){const L2=linear(k,x,C);if(L2)return frac(e,mul(L2,fn('log',b)))}return null}
 if(e.t==='fn'&&e.a.length===1&&!e.d){const u=e.a[0],L=linear(u,x,C);if(!L)return null;const T={exp:fn('exp',u),sin:neg(fn('cos',u)),cos:fn('sin',u),sinh:fn('cosh',u),cosh:fn('sinh',u)};return T[e.name]?frac(T[e.name],L):null}
 return null}
const bad=e=>any(e,x=>(x.t==='frac'&&isNum(x.a[1],0))||(x.t==='fn'&&x.name==='log'&&isNum(x.a[0],0))||(x.t==='pow'&&isNum(x.a[0],0)&&negc(x.a[1])));
function taylor(e,v,a,n,C){let d=e,f=1;const out=[],h=isNum(a,0)?v:add(v,neg(a));
 for(let k=0;k<=n;k++){if(k){d=tidy(diff(d,v,C),C);f*=k}const c=tidy(subs(d,v,a),C);if(bad(c))return null;if(!isNum(c,0))out.push(k?mul(N(1,f),c,pow(h,N(k))):c)}
 out.push(fn('O',pow(h,N(n+1))));return tidy(add(...out),C)}

/* ---- indices ---- */
const indices=(e,out=[])=>{if(e.t==='idx')out.push(...e.ix);if(e.a)e.a.forEach(x=>indices(x,out));return out};
const reidx=(e,f,t)=>e.t==='idx'?{...e,ix:e.ix.map(i=>i===f?t:i)}:map(e,x=>reidx(x,f,t));
function contract1(m,C){const fs=facs(m);for(let i=0;i<fs.length;i++){const d=fs[i];if(d.t!=='idx'||d.name!=='delta'||d.ix.length!==2)continue;const[a,b]=d.ix;
  if(a===b)return simp(mul(...fs.map((f,j)=>j===i?N(C.dim||3):f)),C);
  const rest=fs.filter((_,j)=>j!==i),cnt=x=>rest.reduce((n,f)=>n+indices(f).filter(y=>y===x).length,0),ca=cnt(a),cb=cnt(b);if(!ca&&!cb)continue;
  const[f,t]=cb&&(cb===1||!ca)?[b,a]:[a,b];return simp(mul(...rest.map(x=>reidx(x,f,t))),C)}return null}
const isMetric=e=>e.t==='idx'&&(e.name==='g'||e.name==='eta')&&e.ix.length===2&&e.ix[0]!==e.ix[1];
/* the metric g (or eta) meets a factor carrying one of its indices in the opposite position: the index is raised or lowered */
function metric1(g,o,C){if(!isMetric(g))return null;const gu=g.u||[0,0];for(const[k,r]of[[0,1],[1,0]]){const f=g.ix[k],t=g.ix[r];let hit=false;
  const go=e=>{if(e.t==='idx'&&!hit){const q=e.ix.indexOf(f);if(q>=0&&e.ix.lastIndexOf(f)===q&&!!(e.u&&e.u[q])!==!!gu[k]){hit=true;const u=(e.u||e.ix.map(()=>0)).slice();u[q]=gu[r];const ix=e.ix.slice();ix[q]=t;
     if(isMetric(e)&&!!u[0]!==!!u[1])return{t:'idx',name:'delta',ix,u};return u.some(Boolean)?{...e,ix,u}:(({u:_,...x})=>({...x,ix}))(e)}}return e.a?{...e,a:e.a.map(go)}:e};
  const res=go(o);if(hit)return res}return null}
function contractAll(e,C){e=map(e,x=>contractAll(x,C));for(let k=0;k<20;k++){const r=(e.t==='mul'||e.t==='idx')&&contract1(e,C);if(!r)break;e=r}return e}
function epsEps(a,b,C){const pos=i=>{let k=a.ix.indexOf(i);if(k>=0)return a.u?a.u[k]:0;k=b.ix.indexOf(i);return b.u?b.u[k]:0},dl=(i,j)=>a.u||b.u?{...X('delta',i,j),u:[pos(i),pos(j)]}:X('delta',i,j),sh=a.ix.find(i=>b.ix.includes(i));
 if(!sh){const[i,j,k]=a.ix,q=b.ix,P=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[2,1,0,-1],[1,0,2,-1]];return add(...P.map(([x,y,z,s])=>mul(N(s),dl(i,q[x]),dl(j,q[y]),dl(k,q[z]))))}
 const rot=(ix,s)=>{const p=ix.indexOf(s);return[ix[(p+1)%3],ix[(p+2)%3]]},[j,k]=rot(a.ix,sh),[m,n]=rot(b.ix,sh);
 return tidy(contractAll(add(mul(dl(j,m),dl(k,n)),neg(mul(dl(j,n),dl(k,m)))),C),C)}

Object.assign(A,{N,S,X,mk,add,mul,pow,frac,eq,par,fn,neg,ZERO,ONE,HALF,I,OO,isNum,isInt,nadd,nmul,ninv,npow,gcd,key,get,put,map,any,subs,syms,facs,terms,negc,fld,deps,isOp,commute,depends,positive,real,OPF,CONSTS,
 parse,tex,str,symTex,simp,simpRoot,ck,tidy,split,be,EXPB,expand1,expandAll,diff,fprime,linear,antider,bad,taylor,indices,reidx,contract1,contractAll,epsEps,GREEK,DD});
})(typeof window!=='undefined'?window:globalThis);
