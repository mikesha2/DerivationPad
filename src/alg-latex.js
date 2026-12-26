/* LaTeX input for the derivation pad: A.fromLatex(src) rewrites a LaTeX expression in the pad's own typing syntax,
   which A.parse then reads. A.parse calls it by itself when the text contains a LaTeX command (a backslash and a letter).
   It covers what a derivation normally contains: fractions, roots, powers and indices, Greek letters, derivatives written as
   fractions, integrals with their differential, sums, limits, the standard functions, accents, binomials, |x|, and the pad's
   own LaTeX output. Layout commands (\left, \right, spacing, \displaystyle) are ignored. Anything else is reported by name. */
(function(){const A=globalThis.ALG;
const GREEK='alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa lambda mu nu xi rho sigma tau upsilon phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega hbar ell'.split(' ');
const FN={sin:'sin',cos:'cos',tan:'tan',ln:'log',log:'log',exp:'exp',sinh:'sinh',cosh:'cosh',tanh:'tanh',arctan:'atan',arcsin:'asin',arccos:'acos',det:'det',tr:'tr',Re:'Re',Im:'Im'};
const ACC={hat:'hat',widehat:'hat',bar:'bar',overline:'bar',tilde:'tilde',widetilde:'tilde',vec:'vec',check:'check'};
const SKIP=new Set(['left','right','big','Big','bigg','Bigg','bigl','bigr','Bigl','Bigr','displaystyle','textstyle','scriptstyle','limits','nolimits',',',';',':','!',' ','quad','qquad','nonumber','mathop']);
const WRAP=new Set(['mathrm','mathbf','boldsymbol','mathit','mathsf','text','textrm','operatorname','mathcal','mathbb','bm']);
const IDXG=/^(?:alpha|beta|gamma|mu|nu|lambda|sigma|rho|kappa|tau)$/;
function lex(s){const t=[];for(let i=0;i<s.length;){const c=s[i];
  if(c==='\\'){let j=i+1;if(/[A-Za-z]/.test(s[j]||'')){while(j<s.length&&/[A-Za-z]/.test(s[j]))j++;t.push({k:'cmd',v:s.slice(i+1,j)});i=j}else{t.push({k:'cmd',v:s[j]||''});i=j+1}continue}
  if(/\s/.test(c)||c==='~'||c==='&'){i++;continue}
  if(/[0-9.]/.test(c)){let j=i;while(j<s.length&&/[0-9.]/.test(s[j]))j++;t.push({k:'num',v:s.slice(i,j)});i=j;continue}
  t.push({k:c,v:c});i++}return t}
A.fromLatex=function(src){const tk=lex(String(src).replace(/\\\\/g,' ').replace(/\$/g,''));let i=0;
 const at=(k,v)=>tk[i]&&tk[i].k===k&&(v===undefined||tk[i].v===v),cmd=v=>at('cmd',v),fail=m=>{throw new Error('LaTeX: '+m)};
 const skip=()=>{while(tk[i]&&tk[i].k==='cmd'&&SKIP.has(tk[i].v)){const v=tk[i].v;i++;if(v==='mathop'&&at('{')){group()}}};
 /* the tokens of a {group}, or the single next token */
 function span(){skip();if(!tk[i])fail('something is missing at the end');if(at('{')){let d=0,j=i;do{if(tk[j].k==='{')d++;else if(tk[j].k==='}')d--;j++;if(j>tk.length)fail('unclosed {')}while(d>0);const r=tk.slice(i+1,j-1);i=j;return r}return[tk[i++]]}
 const sub=(toks)=>{const s=tk.splice(0,tk.length,...toks),p=i;i=0;try{return seq()}finally{tk.splice(0,tk.length,...s);i=p}};
 function group(){return sub(span())}
 /* is the token list a differential d or ∂ (alone or followed by more)? returns {p, rest} */
 function diffHead(toks){let j=0;const sk=()=>{while(toks[j]&&toks[j].k==='cmd'&&SKIP.has(toks[j].v)){j++;if(toks[j-1].v==='mathop'&&toks[j]&&toks[j].k==='{'){while(toks[j]&&toks[j].k!=='}')j++;j++}}};sk();const t=toks[j];if(!t)return null;
  if(t.k==='cmd'&&t.v==='partial')return{p:1,rest:toks.slice(j+1)};if(t.k==='cmd'&&t.v==='delta'&&toks.length>j+1)return{f:1,rest:toks.slice(j+1)};
  if(t.k==='d')return{p:0,rest:toks.slice(j+1)};if(t.k==='cmd'&&t.v==='mathrm'&&toks[j+1]&&toks[j+1].k==='{'&&toks[j+2]&&toks[j+2].k==='d'&&toks[j+3]&&toks[j+3].k==='}')return{p:0,rest:toks.slice(j+4)};return null}
 /* index list inside _{...} or ^{...}: names separated by spaces */
 function names(toks,up){const o=[];for(let j=0;j<toks.length;j++){const t=toks[j];if(t.k==='cmd'&&SKIP.has(t.v))continue;if(t.k===',')continue;if(t.k==='cmd'&&GREEK.includes(t.v))o.push((up?'^':'')+t.v);else if(/^[A-Za-z]$/.test(t.k)||t.k==='num')o.push((up?'^':'')+t.v);else return null}return o}
 const greekOnly=toks=>toks.length>0&&toks.every(t=>(t.k==='cmd'&&(IDXG.test(t.v)||SKIP.has(t.v))));
 /* a run of factors up to the next + − = , or the end: the operand of a sum, limit or operator */
 function run(){let o='';for(;;){skip();if(!tk[i]||at('+')||at('-')||at('=')||at(',')||at('}')||at(')')||at(']'))break;o+=' '+item()}if(!o)fail('an operand is missing');return'('+o.trim()+')'}
 function scripts(base){for(;;){skip();/* an empty group, as in T^{a}{}_{b}, only spaces the indices */if(at('{')&&tk[i+1]&&tk[i+1].k==='}'){i+=2;continue}
   if(at('_')){i++;const t=span(),n=names(t,false);if(!n)fail('cannot read the index '+t.map(x=>x.v).join(''));base+='_{'+n.join(' ')+'}';continue}
   if(at('^')){i++;const t=span();if(t.length===1&&(t[0].k==='*'))base+='^*';else if(t.length===1&&t[0].k==='cmd'&&t[0].v==='dagger')base+='^dag';else if(t.length&&t.every(x=>x.k==='cmd'&&x.v==='prime'))base+="'".repeat(t.length);
    else if(greekOnly(t))base+='^{'+names(t,false).join(' ')+'}';else base+='^('+sub(t)+')';continue}
   if(at("'")){i++;base+="'";continue}if(at('!')){i++;base+='!';continue}return base}}
 function fnArg(){skip();if(at('(')){i++;const r=seq(')');i++;return r}if(at('{'))return group();return item()}
 function item(){skip();const t=tk[i];if(!t)fail('something is missing at the end');
  if(t.k==='{'){const r=group();/* {\Gamma} is just the symbol */return scripts(/^[A-Za-z]+$/.test(r.trim())?' '+r.trim():'('+r+')')}
  if(t.k==='('||t.k==='['){i++;const close=t.k==='('?')':']',r=seq(close);if(!at(close))fail('unclosed '+t.k);i++;
   if(t.k==='('){const m=/^pdiff\((.*)\)$/.exec(r);skip();if(m&&at('_')){i++;const h=names(span(),false);if(h)return'pdiff('+m[1]+', '+h.join(', ')+')'}}return scripts(t.k+r+close)}
  if(t.k==='|'){i++;const r=seq('|');if(!at('|'))fail('unclosed |');i++;return scripts('abs('+r+')')}
  if(t.k==='num'){i++;return scripts(t.v)}
  if(t.k!=='cmd'){i++;return scripts(t.v)}
  const c=t.v;i++;
  if(c==='frac'||c==='dfrac'||c==='tfrac'){const a=span(),b=span(),da=diffHead(a),db=diffHead(b);
   if(da&&db&&!!da.f===!!db.f&&db.rest.length){const v=sub(db.rest),f=da.f?'fdiff':da.p?'pdiff':'diff';if(da.f&&!da.rest.length)fail('a functional derivative needs its functional');
    /* d^2 f/dx^2 */let ord=1,ra=da.rest;if(ra[0]&&ra[0].k==='^'){const q=ra[1]&&ra[1].k==='{'?ra[2]:ra[1];ord=+q.v||1;ra=ra.slice(ra[1].k==='{'?4:2)}
    const vv=ord>1?v.replace(/\^\(?\d+\)?$/,''):v,body=ra.length?sub(ra):run(),wrap=x=>{for(let k=0;k<ord;k++)x=f+'('+x+', '+vv+')';return x};return scripts(wrap(body))}
   return scripts('(('+sub(a)+')/('+sub(b)+'))')}
  if(c==='binom'||c==='dbinom'||c==='tbinom'){const a=group(),b=group();return scripts('binom('+a+', '+b+')')}
  if(c==='sqrt'){if(at('[')){i++;const n=seq(']');i++;return scripts('(('+group()+')^(1/('+n+')))')}return scripts('sqrt('+group()+')')}
  if(ACC[c])return scripts(ACC[c]+'('+group()+')');
  if(c==='dot'||c==='ddot'||c==='dddot'){let x=group();for(let k=0;k<(c==='dot'?1:c==='ddot'?2:3);k++)x='diff('+x+', t)';return scripts(x)}
  if(WRAP.has(c)){const g=span();if(g.length===1&&g[0].k==='d'&&c==='mathrm')return scripts('d');if(g.length===1&&g[0].k==='i'&&c==='mathrm')return scripts('I');if(g.length===1&&g[0].k==='e'&&c==='mathrm')return scripts('e');
   if(c==='operatorname'||c==='text'||c==='textrm'||c==='mathrm'){const w=g.map(x=>x.v).join('');if(FN[w]){let p='';skip();if(at('^')){i++;p='^('+sub(span())+')'}return scripts(FN[w]+'('+fnArg()+')'+p)}}
   if(c==='mathcal'&&g.length===1&&g[0].k==='F'){skip();if(at('^')){fail('write the inverse transform as IFT(f, k, x)')}return scripts('FT('+fnArg()+')')}
   return scripts(sub(g))}
  if(FN[c]){let p='';skip();if(at('^')){i++;p='^('+sub(span())+')'}return scripts(FN[c]+'('+fnArg()+')'+p)}
  if(c==='int'||c==='oint'){let lo=null,hi=null;for(;;){skip();if(at('_')){i++;lo=sub(span())}else if(at('^')){i++;hi=sub(span())}else break}
   /* the integrand runs up to the differential d x at this level */let d=0,j=i,e=-1,vEnd=-1;for(;j<tk.length;j++){const q=tk[j];if(q.k==='{'||q.k==='(')d++;else if(q.k==='}'||q.k===')'){if(d===0)break;d--}
    else if(d===0){const isD=(q.k==='d'&&(j===i||tk[j-1].k!=='cmd'||SKIP.has(tk[j-1].v)||true)&&tk[j+1]&&(/^[A-Za-z]$/.test(tk[j+1].k)||(tk[j+1].k==='cmd'&&GREEK.includes(tk[j+1].v))))&&(j+2>=tk.length||!/^[A-Za-z(]$/.test(tk[j+2].k)||true);
     const isMd=q.k==='cmd'&&q.v==='mathrm'&&tk[j+1]&&tk[j+1].k==='{'&&tk[j+2]&&tk[j+2].k==='d'&&tk[j+3]&&tk[j+3].k==='}';if(isMd){e=j;vEnd=j+4;break}if(isD)e=j,vEnd=j+1}}
   if(e<0)fail('the integral has no differential (write \\int f \\, dx)');const body=tk.slice(i,e),hasBody=body.some(x=>!(x.k==='cmd'&&SKIP.has(x.v)));i=vEnd;skip();const v=item();
   const f=hasBody?sub(body):run();return scripts('int('+f+', '+v+(lo!==null&&hi!==null?', '+lo+', '+hi:'')+')')}
  if(c==='sum'){let n=null,lo=null,hi=null;for(;;){skip();if(at('_')){i++;const s=span(),k=s.findIndex(x=>x.k==='=');if(k<0)fail('the sum needs a lower limit n=a');n=sub(s.slice(0,k));lo=sub(s.slice(k+1))}else if(at('^')){i++;hi=sub(span())}else break}
   if(n===null||hi===null)fail('the sum needs both limits');return'sum('+run()+', '+n+', '+lo+', '+hi+')'}
  if(c==='lim'){skip();if(!at('_'))fail('the limit needs x \\to a');i++;const s=span(),k=s.findIndex(x=>x.k==='cmd'&&(x.v==='to'||x.v==='rightarrow'));if(k<0)fail('the limit needs x \\to a');return'lim('+run()+', '+sub(s.slice(0,k))+', '+sub(s.slice(k+1))+')'}
  if(c==='partial'){skip();if(at('_')){i++;const n=names(span(),false);return'D_{'+n.join(' ')+'}('+fnArg()+')'}if(at('^')){i++;const n=names(span(),true);return'D_{'+n.join(' ')+'}('+fnArg()+')'}fail('a bare \\partial: write \\frac{\\partial f}{\\partial x} or \\partial_\\mu f')}
  if(c==='delta'){skip();if(at('(')){i++;const r=seq(')');i++;return scripts('dirac('+r+')')}return scripts(' delta')}
  if(c==='epsilon'||c==='varepsilon'){skip();return scripts(at('_')||at('^')?' eps':' epsilon')}
  if(c==='infty')return' oo';if(c==='cdot'||c==='times'||c==='ast')return'*';if(c==='pm'||c==='mp')fail('\\'+c+' is not supported: write the two cases separately');
  if(c==='dagger')return'dag';if(c==='prime')return"'";if(c==='lvert'||c==='rvert'||c==='vert'){tk.splice(--i,1,{k:'|',v:'|'});return item()}
  if(c==='{'||c==='}')fail('set braces are not supported');if(c==='langle'||c==='rangle')fail('bra-ket notation is not supported');
  if(GREEK.includes(c))return scripts(' '+c);
  fail('\\'+c+' is not supported')}
 function seq(stop){let o='';for(;;){skip();if(!tk[i])break;if(stop&&at(stop))break;if(at('}'))break;const t=tk[i];
   if(t.k==='+'||t.k==='-'||t.k==='='||t.k===','||t.k==='/'||t.k==='*'){o+=' '+t.v+' ';i++;continue}o+=' '+item()}return o.replace(/\s+/g,' ').trim()}
 const out=seq();if(i<tk.length)fail('unexpected '+tk[i].v);return out};
/* A.parse reads LaTeX by itself when the text has a LaTeX command in it */
const parse0=A.parse;A.parse=function(src,C){if(typeof src==='string'&&/\\[A-Za-z]/.test(src))src=A.fromLatex(src);return parse0(src,C)};A.isLatex=s=>/\\[A-Za-z]/.test(s);
})();
