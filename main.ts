import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const V={e:'#VALUE!'},D={e:'#DIV/0!'},R={e:'#REF!'},N={e:'#NAME?'},A={e:'#N/A'},U={e:'#NUM!'},C={e:'#CIRC!'};
const E=v=>v&&v.e,F=Math.floor,Mn=Math.min,Mx=Math.max;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const T=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const X=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const th=v=>{throw v;};
const n=v=>typeof v==='number'?v:v===null?0:E(v)?th(v):typeof v==='boolean'?v?1:0:((m=X.exec(v))=>m?m[2]?+m[1]/100:+m[1]:th(V))();
const t=v=>typeof v==='string'?v:v===null?'':E(v)?th(v):typeof v==='boolean'?v?'TRUE':'FALSE':v===0?'0':String(Number(v.toPrecision(15)));
const b=v=>typeof v==='boolean'?v:E(v)?th(v):v===null?false:typeof v==='number'?v!==0:((u=v.toUpperCase())=>u==='TRUE'?true:u==='FALSE'?false:th(V))();
const k=v=>v===+v?0:typeof v==='string'?1:2;
const z=v=>v===+v?0:typeof v==='string'?'':false;
const o=(a,b)=>{if(a===null)a=b===null?0:z(b);if(b===null)b=z(a);const x=k(a),y=k(b);if(x!==y)return x<y?-1:1;if(x===1){a=a.toLowerCase();b=b.toLowerCase();}return a<b?-1:a>b?1:0;};
const fi=x=>isFinite(x)?x:U;
const E0=Date.UTC(1899,11,30);
const DS=(y,m,d)=>(Date.UTC(y,m-1,d)-E0)/864e5;
const SD=n=>{const d=new Date(E0+n*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()];};
function P(S){
const ts=[];let m;T.lastIndex=0;while(T.lastIndex<S.length&&(m=T.exec(S)))ts.push(m);let i=0;
const op=v=>ts[i]&&ts[i][5]===v;
const bin=(nx,ops)=>()=>{let a=nx();while(ts[i]&&ops.includes(ts[i][5]))a=['b',ts[i++][5],a,nx()];return a;};
const pr=()=>{const t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const[p,q=p]=t[3].replaceAll('$','').split(':').map(at);return['g',[Mn(p[0],q[0]),Mn(p[1],q[1]),Mx(p[0],q[0]),Mx(p[1],q[1])],p===q];}
if(t[4]){const w=t[4].toUpperCase();
if(op('(')){const a=[];for(i++;!op(')');op(',')&&i++)a.push(cm());i++;return['f',w,a];}
return w==='TRUE'||w==='FALSE'?['l',w==='TRUE']:['m'];}
const e=cm();i++;return e;};
const un=()=>op('-')||op('+')?['n',ts[i++][5],un()]:pr();
const pc=()=>{let a=un();while(op('%')){i++;a=['p',a];}return a;};
const cm=bin(bin(bin(bin(bin(pc,'^'),'*/'),'+-'),'&'),'=|<>|<|>|<=|>=');
return cm();
}
function W(S){
const cells=new Map(),order=[];
for(const L of S.split('\n')){
if(!L)continue;
const j=L.indexOf('\t'),r=L.slice(0,j),s=L.slice(j+1),[c,R]=at(r),x={c,r:R};
if(s[0]==='='){x.a=P(s.slice(1));order.push(r);}
else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
cells.set(R*32+c,x);
}
const Fm=[...cells.values()].filter(x=>x.a);
const ds=(e,O=new Set())=>{const K=e[0];
if(K==='g'){const q=e[1];
if(e[2]){const g=cells.get(q[1]*32+q[0]);g&&g.a&&O.add(g);}
else for(const g of Fm)if(g.c>=q[0]&&g.c<=q[2]&&g.r>=q[1]&&g.r<=q[3])O.add(g);
}
else if(K==='b'){ds(e[2],O);ds(e[3],O);}
else if(K==='n')ds(e[2],O);
else if(K==='p')ds(e[1],O);
else if(K==='f')e[2].forEach(a=>ds(a,O));
return O;};
const dep=new Map();
for(const f of Fm)dep.set(f,[...ds(f.a)]);
const circ=new Set();
for(const f of Fm){
const seen=new Set(),st=[...dep.get(f)];
while(st.length){
const g=st.pop();
if(g===f){circ.add(f);break;}
if(seen.has(g))continue;
seen.add(g);
for(const h of dep.get(g))st.push(h);
}
}
function g(c,r){
const x=cells.get(r*32+c);
if(!x)return null;
if(!x.a)return x.v;
if(circ.has(x))return C;
if(x.v===undefined)try{x.v=ev(x.a)??0;}catch(e){x.v=e;}
return x.v;
}
const rc=e=>e[0]==='g'?e[1]:null;
const co=q=>{const O=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)O.push(g(c,r));return O;};
const nb=a=>{const O=[];for(const x of a){const q=rc(x);if(q)for(const v of co(q)){E(v)&&th(v);if(v===+v)O.push(v);}else O.push(n(ev(x)));}return O;};
const lk=(v,l,T)=>{let f=-1,K=0;for(const x of l){if(x!==null&&!E(x)&&k(x)===k(v)){const O=o(x,v);if(T===0){if(O===0)return K;}else if(T===1?O<=0:O>=0)f=K;else break;}K++;}return f;};
const Z=x=>Math.trunc(n(ev(x)));
const cn=(a,lo,hi)=>a.length>=lo&&a.length<=hi;
const sm=x=>x.reduce((S,v)=>S+v,0);
const pk=(q,r,c)=>r<1||c<1?V:r>q[3]-q[1]+1||c>q[2]-q[0]+1?R:g(q[0]+c-1,q[1]+r-1);
const pt=(a,K)=>{if(!cn(a,1,1))return V;const e=F(n(ev(a[0])));return e<61||e>2958465?U:SD(e)[K];};
const sd=([x,w],L,T=t(ev(x)),K=w?Z(w):1)=>K<0?V:L?T.slice(0,K):K===0?'':T.slice(-K);
const ar=f=>(a,b)=>f(n(a),n(b));
const cp=f=>(a,b)=>f(o(a,b));
const B={
'+':ar((x,y)=>fi(x+y)),'-':ar((x,y)=>fi(x-y)),'*':ar((x,y)=>fi(x*y)),'/':ar((x,y)=>y===0?D:fi(x/y)),
'^':ar((x,y)=>x===0?(y===0?U:y<0?D:0):x**y!==x**y?U:fi(x**y)),
'&':(a,b)=>t(a)+t(b),
'=':cp(z=>z===0),'<>':cp(z=>z!==0),'<':cp(z=>z<0),'>':cp(z=>z>0),'<=':cp(z=>z<=0),'>=':cp(z=>z>=0),
};
const G={
SUM:a=>fi(sm(nb(a))),
AVERAGE:a=>{const x=nb(a);return x.length?fi(sm(x)/x.length):D;},
MIN:a=>{const x=nb(a);return x.length?Mn(...x):0;},
MAX:a=>{const x=nb(a);return x.length?Mx(...x):0;},
COUNT:a=>{let e=0;for(const x of a){const q=rc(x);if(q){for(const v of co(q))if(v===+v)e++;continue;}try{const v=ev(x);if(v===+v||v===true||v===false||(typeof v==='string'&&X.test(v)))e++;}catch(_){}}return e;},
IF:a=>{if(!cn(a,2,3))return V;return b(ev(a[0]))?ev(a[1]):a[2]?ev(a[2]):false;},
VLOOKUP:a=>{if(!cn(a,3,4))return V;const v=ev(a[0]);if(v===null)return A;const q=rc(a[1]);if(!q)return V;const c=Z(a[2]);const ap=a[3]?b(ev(a[3])):1;if(c<1)return V;if(c>q[2]-q[0]+1)return R;const K=lk(v,co([q[0],q[1],q[0],q[3]]),ap?1:0);if(K<0)return A;return g(q[0]+c-1,q[1]+K);},
INDEX:a=>{if(!cn(a,2,3))return V;const q=rc(a[0]);if(!q)return V;let r=Z(a[1]);let c=1;if(a[2])c=Z(a[2]);else if(q[1]===q[3]&&q[2]>q[0])c=r,r=1;return pk(q,r,c);},
MATCH:a=>{if(!cn(a,2,3))return V;const v=ev(a[0]);if(v===null)return A;const q=rc(a[1]);if(!q)return V;const T=a[2]?Math.sign(Z(a[2])):1;if(q[1]!==q[3]&&q[0]!==q[2])return A;const K=lk(v,co(q),T);return K<0?A:K+1;},
CONCAT:a=>{let S='';for(const x of a){const q=rc(x);for(const v of q?co(q):[ev(x)])S+=t(v);}return S;},
LEFT:a=>cn(a,1,2)?sd(a,1):V,
RIGHT:a=>cn(a,1,2)?sd(a,0):V,
LEN:a=>cn(a,1,1)?t(ev(a[0])).length:V,
DATE:a=>{if(!cn(a,3,3))return V;const[Y,M,D]=a.map(Z);if(Y<1900||Y>9999)return U;const S=DS(Y,M,D);return S<61||S>2958465?U:S;},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2),
};
function ev(e){
const[K,a,b,c]=e;
if(K==='l')return a;
if(K==='g'){if(!b)return V;const v=g(a[0],a[1]);return E(v)?th(v):v;}
if(K==='m')return N;
if(K==='n'){const v=ev(b);return a==='+'?v:-n(v)||0;}
if(K==='p')return n(ev(a))/100;
if(K==='f')return G[a]?G[a](b):N;
return B[a](ev(b),ev(c));
}
const fm=v=>E(v)?v.e:typeof v==='boolean'?(v?'TRUE':'FALSE'):typeof v==='string'?JSON.stringify(v):v===null?'0':String(v||0);
return order.map(r=>`${r}\t${fm(g(...at(r)))}\n`).join('');
}
for(const d of readdirSync(I)){
mkdirSync(O+'/'+d,{recursive:true});
writeFileSync(O+'/'+d+'/values.txt',W(readFileSync(I+'/'+d+'/workbook.txt','utf8')));
}
