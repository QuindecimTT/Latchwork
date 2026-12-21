{
/* ======================= UTIL ======================= */
const $=(s,r=document)=>r.querySelector(s);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const uid=()=>Math.random().toString(36).slice(2,10);
const clone=o=>JSON.parse(JSON.stringify(o));
const rg=n=>[...Array(Math.max(0,n|0)).keys()];
const fmtN=v=>Number.isInteger(v)?String(v):String(+v.toFixed(4));
const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
const hex2=n=>clamp(Math.round(n),0,255).toString(16).padStart(2,'0');
const rgbHex=(r,g,b)=>'#'+hex2(r)+hex2(g)+hex2(b);
const hexRgb=h=>{const m=/^#?([0-9a-f]{6})$/i.exec(h||'');const n=m?parseInt(m[1],16):0;return[n>>16&255,n>>8&255,n&255];};
const list=s=>String(s??'').split(',').map(x=>x.trim());

/* ======================= TYPES ======================= */
const TYPES={trig:'trigger',bool:'on/off',num:'number',text:'text',color:'colour',ui:'UI parent',any:'any value'};
const CNAME={red:'#ff4d3f',orange:'#ff9442',yellow:'#ffd84a',green:'#8fe35a',lime:'#b8ff4a',teal:'#2fd6c4',cyan:'#43d9ea',blue:'#4a8cff',purple:'#a46bff',violet:'#a46bff',pink:'#ff6fb5',magenta:'#ff4dd8',white:'#ffffff',black:'#000000',grey:'#808a8e',gray:'#808a8e',brown:'#8a5a3a'};
function co(v,t){switch(t){
 case'num':{if(typeof v==='number')return isFinite(v)?v:0;if(typeof v==='boolean')return v?1:0;const x=parseFloat(v);return isNaN(x)?0:x;}
 case'bool':return typeof v==='string'?!(v===''||v==='0'||v.toLowerCase()==='false'||v.toLowerCase()==='off'):!!v;
 case'text':return typeof v==='number'?fmtN(v):typeof v==='boolean'?(v?'true':'false'):v==null?'':String(v);
 case'color':if(typeof v==='string'){const x=v.trim().toLowerCase();if(/^#[0-9a-f]{6}$/.test(x))return x;if(/^#[0-9a-f]{3}$/.test(x))return'#'+x[1]+x[1]+x[2]+x[2]+x[3]+x[3];if(CNAME[x])return CNAME[x];}if(typeof v==='number'){const g=clamp(v,0,255);return rgbHex(g,g,g);}if(typeof v==='boolean')return v?'#ffffff':'#000000';return'#000000';
 case'ui':return v==null?'':String(v);
 default:return v;}}
const okLink=(a,b)=>a===b||(a!=='trig'&&b!=='trig'&&a!=='ui'&&b!=='ui');
const show=(v,t)=>{if(t==='trig')return'';if(v===undefined)return'';if(t==='bool'||typeof v==='boolean')return co(v,'bool')?'on':'off';if(t==='text'||typeof v==='string'){const s=String(v);return t==='color'?s:'"'+(s.length>14?s.slice(0,13)+'…':s).replace(/\n/g,' ')+'"';}if(typeof v==='number')return fmtN(v);return'';};

/* ======================= SCRIPT LANGUAGE ======================= */
const KW=new Set(['print','clear','let','out','emit','store','if','else','end','repeat','while','and','or','not']);
const stripC=l=>l.replace(/^((?:[^"#]|"(?:[^"\\]|\\.)*")*)#.*$/,'$1');
function lex(s){const re=/\s*(?:(\d+(?:\.\d+)?)|"((?:[^"\\]|\\.)*)"|([A-Za-z_]\w*)|(==|!=|<=|>=|[-+*/%<>()=,]))/y,t=[];re.lastIndex=0;
 while(re.lastIndex<s.length){const p=re.lastIndex,m=re.exec(s);if(!m){if(/^\s*$/.test(s.slice(p)))break;throw Error('cannot read "'+s.slice(p).trim().slice(0,8)+'"');}
  if(m[1]!=null)t.push({k:'n',v:+m[1]});else if(m[2]!=null)t.push({k:'s',v:m[2].replace(/\\n/g,'\n').replace(/\\(.)/g,'$1')});else if(m[3]!=null)t.push({k:'i',v:m[3]});else if(m[4])t.push({k:'o',v:m[4]});}
 return t;}
function pexpr(t){let i=0;const pk=v=>t[i]&&t[i].v===v&&t[i].k!=='s',nx=()=>t[i++];
 const prim=()=>{const x=nx();if(!x)throw Error('expression ends early');
  if(x.k==='n'||x.k==='s')return{c:x.v};
  if(x.v==='('){const e=or();if(!pk(')'))throw Error('missing )');i++;return e;}
  if(x.v==='-')return{u:'-',a:prim()};
  if(x.v==='not')return{u:'!',a:cmp()};
  if(x.k==='i'){if(pk('(')){i++;const a=[];if(!pk(')')){a.push(or());while(pk(',')){i++;a.push(or());}}if(!pk(')'))throw Error('missing )');i++;return{f:x.v,a};}return{v:x.v};}
  throw Error('unexpected "'+x.v+'"');};
 const bin=(sub,ops)=>()=>{let l=sub();while(t[i]&&t[i].k!=='s'&&ops.includes(t[i].v)){const o=nx().v;l={o,l,r:sub()};}return l;};
 const mul=bin(prim,['*','/','%']),add=bin(mul,['+','-']),cmp=bin(add,['==','!=','<','>','<=','>=']),and=bin(cmp,['and']),or=bin(and,['or']);
 const e=or();if(i<t.length)throw Error('unexpected "'+t[i].v+'"');return e;}
function parseScript(src){const root=[],stack=[{b:root}];src.split('\n').forEach((raw,ln)=>{const line=stripC(raw).trim();if(!line)return;
 try{const t=lex(line);const w=t[0].v,cur=stack[stack.length-1].b,rest=()=>pexpr(t.slice(1));
  if(w==='end'){if(stack.length<2)throw Error('end without block');stack.pop();return;}
  if(w==='else'){const top=stack[stack.length-1];if(!top.ifn)throw Error('else without if');top.ifn.e=[];top.b=top.ifn.e;return;}
  if(w==='if'||w==='while'||w==='repeat'){const n={k:w,x:rest(),b:[],ln};cur.push(n);stack.push({b:n.b,ifn:w==='if'?n:null});return;}
  if(w==='print'||w==='out'){cur.push({k:w,x:t.length>1?rest():{c:''},ln});return;}
  if(w==='clear'||w==='emit'){cur.push({k:w,ln});return;}
  if(w==='store'){if(!t[1]||t[1].k!=='i'||!t[2]||t[2].v!=='=')throw Error('use: store name = value');cur.push({k:'store',n:t[1].v,x:pexpr(t.slice(3)),ln});return;}
  if(w==='let')t.shift();
  if(t[0]&&t[0].k==='i'&&t[1]&&t[1].v==='='){cur.push({k:'set',n:t[0].v,x:pexpr(t.slice(2)),ln});return;}
  throw Error('unknown command "'+w+'"');
 }catch(e){throw Error('line '+(ln+1)+': '+e.message);}});
 if(stack.length>1)throw Error('missing end');return root;}
function runScript(prog,env){let steps=0;const F={len:a=>String(a).length,str:a=>String(a),num:a=>parseFloat(a)||0,rand:a=>Math.floor(Math.random()*(+a||100)),chr:a=>String.fromCharCode(a),code:a=>String(a).charCodeAt(0)||0,upper:a=>String(a).toUpperCase(),lower:a=>String(a).toLowerCase(),min:Math.min,max:Math.max,abs:Math.abs,floor:Math.floor,round:Math.round,sqrt:Math.sqrt,time:()=>Math.round(performance.now())};
 const ev=e=>{if('c' in e)return e.c;if(e.v!==undefined){if(e.v in env.vars)return env.vars[e.v];const io={a:env.a,b:env.b,t:env.t,runs:env.runs,true:1,false:0};if(e.v in io)return io[e.v];if(e.v in W.vars)return W.vars[e.v];throw Error('unknown name '+e.v);}
  if(e.u)return e.u==='-'?-ev(e.a):(ev(e.a)?0:1);
  if(e.f){if(!F[e.f])throw Error('unknown function '+e.f);return F[e.f](...e.a.map(ev));}
  const l=ev(e.l);if(e.o==='and')return l?ev(e.r):l;if(e.o==='or')return l?l:ev(e.r);const r=ev(e.r);
  switch(e.o){case'+':return(typeof l==='string'||typeof r==='string')?String(l)+String(r):l+r;case'-':return l-r;case'*':return l*r;case'/':if(!r)throw Error('divide by zero');return l/r;case'%':return r?l%r:0;case'==':return+(l==r);case'!=':return+(l!=r);case'<':return+(l<r);case'>':return+(l>r);case'<=':return+(l<=r);case'>=':return+(l>=r);}};
 const ex=list=>{for(const s of list){if(++steps>50000)throw Error('step limit hit (endless loop?)');
  try{switch(s.k){case'print':env.txt+=(env.txt?'\n':'')+co(ev(s.x),'text');break;case'clear':env.txt='';break;case'out':env.num=co(ev(s.x),'num');break;case'set':env.vars[s.n]=ev(s.x);break;
   case'emit':env.emit();break;case'store':setVar(s.n,ev(s.x));break;
   case'if':if(ev(s.x))ex(s.b);else if(s.e)ex(s.e);break;case'while':while(ev(s.x))ex(s.b);break;case'repeat':{const n=ev(s.x)|0;for(let k=0;k<n;k++){env.vars.i=k;ex(s.b);}break;}}}
  catch(e){if(e.line)throw e;const x=Error('line '+(s.ln+1)+': '+e.message);x.line=1;throw x;}}};
 ex(prog);}

/* ======================= NODE LIBRARY ======================= */
const CATS={ev:'Events & timing',game:'Game kit',world:'World',motion:'Motion',logic:'Logic',math:'Math',text:'Text',data:'Variables & memory',color:'Colour',ui:'UI',dev:'Devices',comp:'Computer',chip:'Chips',misc:'Notes'};
const D={};
const S=(k,t,d,o)=>({k,t,d:d===undefined?({trig:undefined,bool:false,num:0,text:'',color:'#ffffff',ui:'',any:''})[t]:d,o:o||{}});
const norm=a=>(a||[]).map(x=>Array.isArray(x)?S(...x):x);
function def(id,o){o.id=id;o.cat=o.cat||'misc';o.w=o.w||168;o.ins=norm(o.ins);o.outs=norm(o.outs);o.cfg=norm(o.cfg);o.val=o.val||{};o.on=o.on||{};D[id]=o;}
const opt=(...s)=>({s});
const UNITS={ms:1,s:1000,min:60000};
const UNIT=['unit','text','ms',opt('ms','s','min')];
const UIC=[['parent','ui','',{h:'Wire a UI Composer here to place this inside it.'}]];
const XY=(x,y)=>[['x','num',x],['y','num',y]];
const VIS=['visible','bool',true];

// ---------- events & timing
def('START',{n:'On Start',cat:'ev',w:130,outs:[['go','trig']],desc:'Fires once when the machine starts or is reset.'});
def('PULSE',{n:'Pulse Button',cat:'ev',w:160,ins:[['hold','num',0.2,{l:'On time (s)',h:'How long the On output stays on after a click, in seconds.'}]],outs:[['go','trig',undefined,{l:'Fire'}],['on','bool',undefined,{l:'On',h:'An on/off signal: on while FIRE is held down, and for On time after each click. Wire it into gates like AND.'}],['latched','bool',undefined,{l:'Toggled',h:'Flips on/off each click, like a light switch.'}]],x:{h:34,html:()=>`<button class="pulse" data-pulse>FIRE</button>`},desc:'Click FIRE on the node to send a trigger (the triangle output). It also has on/off outputs (circles) that work with gates: On is on while you hold it, and Toggled flips each click.',
 val:{on:c=>!!c.st.h||W.now<(c.st.until||0),latched:c=>!!c.st.l},frame:c=>{}});
def('CLOCK',{n:'Clock',cat:'ev',ins:[['enabled','bool',true],['interval','num',500],UNIT,['reset','trig']],outs:[['tick','trig'],['count','num'],['state','bool']],
 desc:'Fires Tick every interval. State flips on each tick, Count adds one.',
 on:{reset:c=>{c.st.acc=0;c.st.n=0;c.st.s=false;}},
 val:{count:c=>c.st.n|0,state:c=>!!c.st.s},
 frame:(c,dt)=>{if(!c.get('enabled'))return;const per=Math.max(5,c.get('interval')*(UNITS[c.get('unit')]||1));c.st.acc=(c.st.acc||0)+dt;let k=0;while(c.st.acc>=per&&k<20){c.st.acc-=per;k++;c.st.n=(c.st.n|0)+1;c.st.s=!c.st.s;c.fire('tick');}if(k>=20)c.st.acc=0;}});
def('PUSH',{n:'Push Button',cat:'ev',w:190,ins:[['press','trig',undefined,{h:'Pressing from a wire, same as clicking.'}],['hold','num',0.4,{l:'Hold (s)',h:'How long On stays on after a press, in seconds. 0.4 = four tenths of a second.'}]],
 outs:[['on','bool',undefined,{l:'On'}],['pressed','trig'],['released','trig']],x:{h:34,html:()=>`<button class="nsw push" data-push data-live="on"><i></i><span>PUSH</span></button>`},
 desc:'Click PUSH on the node: On stays on for the Hold time (default 0.4 s), then turns off. Pressed fires at the start, Released at the end.',
 on:{press:c=>{const was=c.st.t>0;c.st.t=Math.max(0,c.get('hold'))*1000;if(!was){c.fire('pressed');if(c.st.t<=0)c.fire('released');}else c.fire('pressed');}},
 val:{on:c=>c.st.t>0},frame:(c,dt)=>{if(c.st.t>0){c.st.t-=dt;if(c.st.t<=0){c.st.t=0;c.fire('released');}}}});
def('DELAY',{n:'Delay',cat:'ev',ins:[['in','trig'],['time','num',500],UNIT,['cancel','trig']],outs:[['out','trig'],['waiting','bool']],desc:'Fires Out after the set time. Each trigger in schedules one trigger out.',
 on:{in:c=>{c.st.p=(c.st.p|0)+1;W.q.push({t:W.now+c.get('time')*(UNITS[c.get('unit')]||1),r:c.r,k:'out',dec:1});},cancel:c=>{W.q=W.q.filter(q=>q.r!==c.r);c.st.p=0;}},
 val:{waiting:c=>(c.st.p|0)>0}});
def('KEY',{n:'On Key',cat:'ev',ins:[['key','text','Space',{h:'A key name like A, Space, Enter, ArrowUp.'}]],outs:[['pressed','trig'],['released','trig'],['held','bool']],desc:'Listens to the keyboard while the display has keys turned on.',val:{held:c=>!!c.st.h}});
def('CHANGE',{n:'On Change',cat:'ev',ins:[['value','any']],outs:[['changed','trig'],['rose','trig'],['fell','trig'],['value','any']],desc:'Watches a value and fires when it changes. Rose and Fell fire when it turns on or off.',
 val:{value:c=>c.get('value')},
 frame:c=>{const v=c.get('value');if(!c.st.i){c.st.i=1;c.st.v=v;return;}if(v!==c.st.v){const was=co(c.st.v,'bool'),now=co(v,'bool');c.st.v=v;c.fire('changed');if(now&&!was)c.fire('rose');if(!now&&was)c.fire('fell');}}});
def('EDGE',{n:'Edge Detect',cat:'ev',ins:[['in','bool']],outs:[['rise','trig'],['fall','trig']],desc:'Turns an on/off signal into triggers when it switches.',
 frame:c=>{const v=c.get('in');if(v&&!c.st.v)c.fire('rise');if(!v&&c.st.v)c.fire('fall');c.st.v=v;}});
def('BRANCH',{n:'Branch',cat:'ev',ins:[['in','trig'],['cond','bool']],outs:[['yes','trig'],['no','trig']],desc:'Sends the trigger to Yes when Cond is on, else to No.',on:{in:c=>c.fire(c.get('cond')?'yes':'no')}});
def('GATE',{n:'Trigger Gate',cat:'ev',ins:[['in','trig'],['open','bool',true],['toggle','trig']],outs:[['out','trig']],desc:'Lets triggers through only while Open is on.',on:{in:c=>{if(c.wired('open')?c.get('open'):(c.st.o??c.get('open')))c.fire('out');},toggle:c=>{c.st.o=!(c.st.o??c.get('open'));}}});
def('ANY',{n:'Any Trigger',cat:'ev',w:140,ins:[['a','trig'],['b','trig'],['c','trig'],['d','trig']],outs:[['out','trig']],desc:'Fires Out when any input fires.',on:{a:c=>c.fire('out'),b:c=>c.fire('out'),c:c=>c.fire('out'),d:c=>c.fire('out')}});
def('REPEAT',{n:'Repeat',cat:'ev',ins:[['go','trig'],['times','num',3]],outs:[['each','trig'],['index','num'],['done','trig']],desc:'Fires Each several times in a row, with Index counting from 0.',
 on:{go:c=>{const n=clamp(c.get('times')|0,0,1000);for(let k=0;k<n;k++){c.st.i=k;c.fire('each');}c.fire('done');}},val:{index:c=>c.st.i|0}});
def('SEQ',{n:'Sequencer',cat:'ev',w:180,ins:[['next','trig'],['prev','trig'],['reset','trig'],['jump','trig'],['to','num',0],['values','text','red,green,blue,white',{h:'Comma-separated value for each step.'}],['loop','bool',true]],
 cfg:[['steps','num',4,{h:'How many steps (1 to 16). Each step gets its own trigger output.'}]],
 io:n=>{const k=clamp((n.p.steps??4)|0,1,16);return{outs:norm([['step','num'],['value','text'],['onStep','trig'],...rg(k).map(i=>['s'+(i+1),'trig',undefined,{l:'Step '+(i+1)}])])};},
 desc:'Steps through a list. Each Next moves one step and fires that step\'s output.',
 on:{next:c=>sqGo(c,1),prev:c=>sqGo(c,-1),reset:c=>{c.st.i=0;sqFire(c);},jump:c=>{c.st.i=clamp(c.get('to')|0,0,sqN(c)-1);sqFire(c);}},
 val:{step:c=>c.st.i|0,value:c=>list(c.get('values'))[c.st.i|0]??''}});
const srN=n=>clamp(((n.p&&n.p.lanes)??4)|0,2,16);
function srGo(c,lane){const n=srN(c.n);let i=lane;if(c.get('loop'))i=((i%n)+n)%n;else i=clamp(i,0,n-1);if(i===(c.st.i|0)&&c.st.i!==undefined)return;c.st.i=i;c.fire('stepped');}
def('STEPR',{n:'Step Router',cat:'ev',w:190,cfg:[['lanes','num',4,{h:'How many inputs and outputs, 2 to 16.'}]],
 io:n=>{const N=srN(n);return{ins:norm([['next','trig'],['prev','trig'],['reset','trig',undefined,{h:'Goes back to lane 1.'}],['jump','trig',undefined,{l:'Jump to',h:'Goes to the lane number in Lane.'}],['to','num',1,{l:'Lane',h:'Lane number used by Jump to (1, 2, 3…).'}],['loop','bool',true,{h:'After the last lane, Next goes back to lane 1.'}],['idle','any',0,{l:'Idle value',h:'What the outputs that are not active send.'}],...rg(N).map(i=>['in'+(i+1),'any',0,{l:'In '+(i+1)}])]),
  outs:norm([...rg(N).map(i=>['out'+(i+1),'any',undefined,{l:'Out '+(i+1)}]),['value','any',undefined,{l:'Value',h:'The value of the active lane.'}],['lane','num',undefined,{l:'Active',h:'Which lane is active (1, 2, 3…).'}],['stepped','trig',undefined,{h:'Fires whenever the active lane changes.'}]])};},
 desc:'Like a sequencer for data. Only the active lane passes its input to its output; the others send the Idle value. Each Next moves to the next lane.',
 init:c=>{c.st.i=0;},on:{next:c=>srGo(c,(c.st.i|0)+1),prev:c=>srGo(c,(c.st.i|0)-1),reset:c=>srGo(c,0),jump:c=>srGo(c,(c.get('to')|0)-1)},
 val:{value:c=>c.get('in'+((c.st.i|0)+1)),lane:c=>(c.st.i|0)+1,...Object.fromEntries(rg(16).map(i=>['out'+(i+1),c=>(c.st.i|0)===i?c.get('in'+(i+1)):c.get('idle')]))}});
const sqN=c=>clamp((c.n.p.steps??4)|0,1,16);
function sqGo(c,d){const n=sqN(c);let i=(c.st.i|0)+d;if(c.get('loop'))i=(i+n)%n;else i=clamp(i,0,n-1);c.st.i=i;sqFire(c);}
function sqFire(c){c.fire('onStep');c.fire('s'+((c.st.i|0)+1));}
def('COUNTER',{n:'Counter',cat:'ev',ins:[['inc','trig'],['dec','trig'],['reset','trig'],['set','trig'],['setTo','num',0,{l:'Set to'}],['step','num',1],['min','num',0],['max','num',100],['wrap','bool',false],['start','num',0]],outs:[['value','num'],['hitMax','trig'],['hitMin','trig']],
 desc:'Counts up and down between Min and Max.',init:c=>{c.st.v=c.get('start');},
 on:{inc:c=>ctr(c,c.get('step')),dec:c=>ctr(c,-c.get('step')),reset:c=>{c.st.v=c.get('start');},set:c=>{c.st.v=c.get('setTo');}},val:{value:c=>c.st.v??c.get('start')}});
function ctr(c,d){const a=c.get('min'),b=c.get('max');let v=(c.st.v??c.get('start'))+d;if(v>b){v=c.get('wrap')?a:b;c.fire('hitMax');}else if(v<a){v=c.get('wrap')?b:a;c.fire('hitMin');}c.st.v=v;if(v===b&&d>0)c.fire('hitMax');if(v===a&&d<0)c.fire('hitMin');}
def('RANDOM',{n:'Random',cat:'ev',ins:[['roll','trig'],['min','num',0],['max','num',100],['whole','bool',true]],outs:[['value','num'],['rolled','trig']],desc:'Picks a new random number each time Roll fires.',
 init:c=>rnd(c),on:{roll:c=>{rnd(c);c.fire('rolled');}},val:{value:c=>c.st.v??0}});
function rnd(c){const a=c.get('min'),b=c.get('max');let v=a+Math.random()*(b-a+(c.get('whole')?1:0));c.st.v=c.get('whole')?Math.min(b,Math.floor(v)):v;}
def('TIMER',{n:'Stopwatch',cat:'ev',ins:[['start','trig'],['stop','trig'],['reset','trig']],outs:[['ms','num'],['seconds','num'],['running','bool']],desc:'Measures time between Start and Stop.',
 on:{start:c=>{c.st.r=1;},stop:c=>{c.st.r=0;},reset:c=>{c.st.t=0;}},frame:(c,dt)=>{if(c.st.r)c.st.t=(c.st.t||0)+dt;},val:{ms:c=>Math.round(c.st.t||0),seconds:c=>+((c.st.t||0)/1000).toFixed(2),running:c=>!!c.st.r}});

// ---------- logic
const BUSM=['any on','all on','sum','max','min','latest'];
const busN=n=>clamp(((n.p&&n.p.inputs)??4)|0,2,16),busTrig=n=>(n.p&&n.p.kind)==='triggers';
const busOn={};for(let i=1;i<=16;i++)busOn['in'+i]=c=>{if(!busTrig(c.n))return;c.st.w=i;c.fire('out'+i);c.fire('any');};
def('BUS',{n:'Bus',cat:'logic',w:170,cfg:[['inputs','num',4,{h:'Number of lanes, 2 to 16.'}],['kind','text','values',opt('values','triggers'),{h:'Values carries on/off, numbers, text and colours. Triggers carries trigger pulses.'}]],
 io:n=>{const N=busN(n),T=busTrig(n);return T?{ins:norm(rg(N).map(i=>['in'+(i+1),'trig',undefined,{l:'In '+(i+1)}])),outs:norm([...rg(N).map(i=>['out'+(i+1),'trig',undefined,{l:'Out '+(i+1)}]),['any','trig',undefined,{l:'Any fired',h:'Fires whenever any input fires.'}],['which','num',undefined,{l:'Last fired',h:'Which lane fired most recently (1, 2, 3…).'}]])}
  :{ins:norm([...rg(N).map(i=>['in'+(i+1),'any',0,{l:'In '+(i+1)}]),['mode','text','any on',opt(...BUSM),{h:'How Combined merges the lanes.'}]]),outs:norm([...rg(N).map(i=>['out'+(i+1),'any',undefined,{l:'Out '+(i+1)}]),['anyOn','bool',undefined,{l:'Any on',h:'On while any input is on.'}],['changed','trig',undefined,{l:'Any changed',h:'Fires whenever any input changes.'}],['which','num',undefined,{l:'Last changed',h:'Which lane changed most recently (1, 2, 3…).'}],['out','any',undefined,{l:'Combined',h:'All lanes merged using Mode.'}]])};},
 desc:'A wire nexus. Each lane passes its input straight to the matching output, and extra outputs tell you if any lane is on, changed or fired. Set Kind to triggers to route trigger pulses instead.',
 on:busOn,val:{out:c=>busOut(c),which:c=>c.st.w|0,anyOn:c=>rg(busN(c.n)).some(i=>co(c.get('in'+(i+1)),'bool')),...Object.fromEntries(rg(16).map(i=>['out'+(i+1),c=>c.get('in'+(i+1))]))},
 frame:c=>{if(busTrig(c.n))return;const n=busN(c.n);c.st.p=c.st.p||[];let ch=false;for(let i=0;i<n;i++){const v=c.get('in'+(i+1));if(c.st.i&&v!==c.st.p[i]){c.st.w=i+1;c.st.lv=v;ch=true;}c.st.p[i]=v;}c.st.i=1;if(ch)c.fire('changed');}});
function busOut(c){const n=busN(c.n),v=rg(n).map(i=>c.get('in'+(i+1))),m=c.get('mode');
 if(m==='all on')return v.every(x=>co(x,'bool'));if(m==='sum')return v.reduce((a,x)=>a+co(x,'num'),0);if(m==='max')return Math.max(...v.map(x=>co(x,'num')));if(m==='min')return Math.min(...v.map(x=>co(x,'num')));
 if(m==='latest')return c.st.w?c.st.lv:v[0];return v.some(x=>co(x,'bool'));}
const gateIO=n=>({ins:norm(rg(clamp((n.p.inputs??2)|0,2,8)).map(i=>[String.fromCharCode(97+i),'bool']))});
const gate=(id,desc,f)=>def(id,{n:id,cat:'logic',w:120,cfg:[['inputs','num',2,{h:'Number of inputs, 2 to 8.'}]],io:gateIO,outs:[['out','bool']],desc,val:{out:c=>{const v=rg(clamp((c.n.p.inputs??2)|0,2,8)).map(i=>c.get(String.fromCharCode(97+i)));return f(v);}}});
gate('AND','On only when every input is on.',v=>v.every(Boolean));
gate('OR','On when any input is on.',v=>v.some(Boolean));
gate('NAND','Off only when every input is on.',v=>!v.every(Boolean));
gate('NOR','On only when every input is off.',v=>!v.some(Boolean));
gate('XOR','On when an odd number of inputs are on.',v=>v.filter(Boolean).length%2===1);
gate('XNOR','On when an even number of inputs are on.',v=>v.filter(Boolean).length%2===0);
def('NOT',{n:'NOT',cat:'logic',w:110,ins:[['in','bool']],outs:[['out','bool']],desc:'The opposite of the input.',val:{out:c=>!c.get('in')}});
def('BUF',{n:'Buffer',cat:'logic',w:110,ins:[['in','bool']],outs:[['out','bool']],desc:'Passes the input straight through.',val:{out:c=>c.get('in')}});
def('SWITCH',{n:'Switch',cat:'logic',w:196,ins:[['toggle','trig'],['on','trig',undefined,{l:'Turn on'}],['off','trig',undefined,{l:'Turn off'}],['set','trig'],['setTo','bool',true,{l:'Set to'}]],cfg:[['initial','bool',false]],
 outs:[['on','bool',undefined,{l:'On'}],['off','bool',undefined,{l:'Off'}],['turnedOn','trig',undefined,{l:'Turned on'}],['turnedOff','trig',undefined,{l:'Turned off'}],['changed','trig']],
 x:{h:34,html:()=>`<button class="nsw" data-tog data-live="on"><i></i><span>OFF</span></button>`},desc:'Remembers on or off. Click the switch on the node to flip it, or wire triggers in. Has an On output and its opposite Off output.',init:c=>{c.st.s=!!c.n.p.initial;},
 on:{toggle:c=>swSet(c,!c.st.s),on:c=>swSet(c,true),off:c=>swSet(c,false),set:c=>swSet(c,c.get('setTo'))},val:{on:c=>!!c.st.s,off:c=>!c.st.s}});
function swSet(c,v){if(!!c.st.s===!!v)return;c.st.s=!!v;c.fire(v?'turnedOn':'turnedOff');c.fire('changed');}
def('SRL',{n:'SR Latch',cat:'logic',w:130,ins:[['set','trig'],['reset','trig']],outs:[['q','bool',undefined,{l:'Q'}],['nq','bool',undefined,{l:'Not Q'}]],desc:'Set turns Q on, Reset turns it off. Q holds in between.',on:{set:c=>{c.st.q=1;},reset:c=>{c.st.q=0;}},val:{q:c=>!!c.st.q,nq:c=>!c.st.q}});
def('DFF',{n:'D Flip-Flop',cat:'logic',w:140,ins:[['d','bool',false,{l:'D'}],['clock','trig']],outs:[['q','bool',undefined,{l:'Q'}],['nq','bool',undefined,{l:'Not Q'}]],desc:'Copies D into Q each time Clock fires.',on:{clock:c=>{c.st.q=c.get('d');}},val:{q:c=>!!c.st.q,nq:c=>!c.st.q}});
def('TFF',{n:'T Flip-Flop',cat:'logic',w:130,ins:[['t','trig',undefined,{l:'Toggle'}]],outs:[['q','bool',undefined,{l:'Q'}]],desc:'Flips Q every time it is triggered.',on:{t:c=>{c.st.q=!c.st.q;}},val:{q:c=>!!c.st.q}});
def('COMPARE',{n:'Compare',cat:'logic',w:140,ins:[['a','num'],['op','text','=',opt('=','≠','<','>','≤','≥')],['b','num']],outs:[['out','bool']],desc:'Compares two numbers.',
 val:{out:c=>{const a=c.get('a'),b=c.get('b');return({'=':a===b,'≠':a!==b,'<':a<b,'>':a>b,'≤':a<=b,'≥':a>=b})[c.get('op')]??false;}}});
def('CHOOSE',{n:'Select',cat:'logic',w:150,ins:[['cond','bool'],['ifOff','any','',{l:'If off'}],['ifOn','any','',{l:'If on'}]],outs:[['out','any']],desc:'Outputs one of two values depending on Cond.',val:{out:c=>c.get(c.get('cond')?'ifOn':'ifOff')}});

// ---------- math
def('NUM',{n:'Number',cat:'math',w:130,ins:[['value','num',0]],outs:[['out','num']],desc:'A number you set.',val:{out:c=>c.get('value')}});
def('MATH',{n:'Math',cat:'math',w:140,ins:[['a','num'],['op','text','+',opt('+','−','×','÷','mod','power','min','max')],['b','num']],outs:[['out','num']],desc:'Does arithmetic on A and B.',
 val:{out:c=>{const a=c.get('a'),b=c.get('b');switch(c.get('op')){case'+':return a+b;case'−':case'-':return a-b;case'×':case'*':return a*b;case'÷':case'/':return b?a/b:0;case'mod':return b?a%b:0;case'power':return Math.pow(a,b);case'min':return Math.min(a,b);case'max':return Math.max(a,b);}return 0;}}});
const FN={abs:Math.abs,floor:Math.floor,ceil:Math.ceil,round:Math.round,sqrt:x=>Math.sqrt(Math.max(0,x)),sin:x=>Math.sin(x*Math.PI/180),cos:x=>Math.cos(x*Math.PI/180),tan:x=>Math.tan(x*Math.PI/180),negate:x=>-x,log:x=>x>0?Math.log10(x):0,exp:Math.exp,sign:Math.sign};
def('FUNC',{n:'Function',cat:'math',w:140,ins:[['x','num'],['fn','text','round',opt(...Object.keys(FN))]],outs:[['out','num']],desc:'Applies a function to X. Angles are in degrees.',val:{out:c=>(FN[c.get('fn')]||(x=>x))(c.get('x'))}});
def('CLAMP',{n:'Clamp',cat:'math',w:130,ins:[['x','num'],['min','num',0],['max','num',100]],outs:[['out','num']],desc:'Keeps X between Min and Max.',val:{out:c=>clamp(c.get('x'),c.get('min'),c.get('max'))}});
def('MAP',{n:'Map Range',cat:'math',ins:[['x','num'],['inMin','num',0,{l:'From min'}],['inMax','num',1,{l:'From max'}],['outMin','num',0,{l:'To min'}],['outMax','num',100,{l:'To max'}],['clamp','bool',true]],outs:[['out','num']],desc:'Rescales X from one range to another.',
 val:{out:c=>{const a=c.get('inMin'),b=c.get('inMax');let t=b===a?0:(c.get('x')-a)/(b-a);if(c.get('clamp'))t=clamp(t,0,1);return c.get('outMin')+t*(c.get('outMax')-c.get('outMin'));}}});
def('LERP',{n:'Blend',cat:'math',w:130,ins:[['a','num'],['b','num',1],['t','num',0.5]],outs:[['out','num']],desc:'Blends from A (t=0) to B (t=1).',val:{out:c=>c.get('a')+(c.get('b')-c.get('a'))*c.get('t')}});
def('BITW',{n:'Bitwise',cat:'math',w:140,ins:[['a','num'],['op','text','AND',opt('AND','OR','XOR','SHL','SHR','NOT')],['b','num']],outs:[['out','num']],desc:'Works on whole numbers bit by bit.',
 val:{out:c=>{const a=c.get('a')|0,b=c.get('b')|0;return({AND:a&b,OR:a|b,XOR:a^b,SHL:a<<b,SHR:a>>>b,NOT:~a})[c.get('op')]??0;}}});
def('TOBITS',{n:'Number to Bits',cat:'math',w:150,ins:[['n','num']],outs:rg(8).map(i=>['b'+i,'bool',undefined,{l:'Bit '+i+' ('+(1<<i)+')'}]),desc:'Splits a number 0 to 255 into 8 on/off bits.',val:Object.fromEntries(rg(8).map(i=>['b'+i,c=>!!((c.get('n')|0)>>i&1)]))});
def('FROMBITS',{n:'Bits to Number',cat:'math',w:150,ins:rg(8).map(i=>['b'+i,'bool',false,{l:'Bit '+i+' ('+(1<<i)+')'}]),outs:[['n','num']],desc:'Joins 8 on/off bits into a number.',val:{n:c=>rg(8).reduce((s,i)=>s|(c.get('b'+i)?1<<i:0),0)}});

// ---------- text
def('TEXT',{n:'Text',cat:'text',w:150,ins:[['value','text','Hello']],outs:[['out','text']],desc:'A piece of text you set.',val:{out:c=>c.get('value')}});
def('JOIN',{n:'Join Text',cat:'text',w:140,ins:[['a','text'],['b','text'],['sep','text','',{l:'Between'}]],outs:[['out','text']],desc:'A, then the separator, then B.',val:{out:c=>c.get('a')+c.get('sep')+c.get('b')}});
def('FORMAT',{n:'Format Text',cat:'text',w:170,ins:[['template','text','{a} / {b}'],['a','any'],['b','any'],['c','any'],['d','any']],outs:[['out','text']],desc:'Fills {a} {b} {c} {d} in the template with the inputs.',
 val:{out:c=>c.get('template').replace(/\{([abcd])\}/g,(_,k)=>co(c.get(k),'text'))}});
def('TOTEXT',{n:'Number to Text',cat:'text',w:150,ins:[['n','num'],['decimals','num',0],['pad','num',0,{h:'Pad with zeros to this many digits.'}]],outs:[['out','text']],desc:'Writes a number as text.',val:{out:c=>{const s=c.get('n').toFixed(clamp(c.get('decimals')|0,0,8));return s.padStart(c.get('pad')|0,'0');}}});
def('TONUM',{n:'Text to Number',cat:'text',w:150,ins:[['text','text','42']],outs:[['n','num'],['valid','bool']],desc:'Reads a number from text.',val:{n:c=>parseFloat(c.get('text'))||0,valid:c=>!isNaN(parseFloat(c.get('text')))}});
def('LEN',{n:'Length',cat:'text',w:120,ins:[['text','text']],outs:[['n','num']],desc:'How many characters the text has.',val:{n:c=>c.get('text').length}});
def('SLICE',{n:'Substring',cat:'text',w:140,ins:[['text','text'],['start','num',0],['length','num',5]],outs:[['out','text']],desc:'Part of the text, from Start, Length characters long.',val:{out:c=>c.get('text').substr(c.get('start')|0,Math.max(0,c.get('length')|0))}});
def('CONTAINS',{n:'Contains',cat:'text',w:140,ins:[['text','text'],['find','text']],outs:[['found','bool'],['index','num']],desc:'Looks for Find inside Text.',val:{found:c=>c.get('text').includes(c.get('find')),index:c=>c.get('text').indexOf(c.get('find'))}});
def('REPLACE',{n:'Replace',cat:'text',w:140,ins:[['text','text'],['find','text'],['with','text']],outs:[['out','text']],desc:'Replaces every Find with With.',val:{out:c=>c.get('find')?c.get('text').split(c.get('find')).join(c.get('with')):c.get('text')}});
def('CASE',{n:'Change Case',cat:'text',w:140,ins:[['text','text'],['mode','text','upper',opt('upper','lower','title')]],outs:[['out','text']],desc:'UPPER, lower or Title case.',val:{out:c=>{const t=c.get('text'),m=c.get('mode');return m==='upper'?t.toUpperCase():m==='lower'?t.toLowerCase():t.replace(/\b\w/g,x=>x.toUpperCase());}}});
def('TEQ',{n:'Text Equals',cat:'text',w:140,ins:[['a','text'],['b','text'],['ignoreCase','bool',true,{l:'Ignore case'}]],outs:[['out','bool']],desc:'On when both texts match.',val:{out:c=>c.get('ignoreCase')?c.get('a').toLowerCase()===c.get('b').toLowerCase():c.get('a')===c.get('b')}});
def('SPLITT',{n:'Split Text',cat:'text',w:140,ins:[['text','text','a,b,c'],['sep','text',','],['index','num',0]],outs:[['item','text'],['count','num']],desc:'Splits text into pieces and picks one by Index.',val:{item:c=>c.get('text').split(c.get('sep')||',')[c.get('index')|0]??'',count:c=>c.get('text').split(c.get('sep')||',').length}});

// ---------- pass / fail: every comparison can also fire Pass or Fail
function addPF(id,key){const d=D[id];d.ins.push(...norm([['check','trig',undefined,{h:'Tests the condition now and fires Pass or Fail.'}]]));d.outs.push(...norm([['pass','trig',undefined,{h:'Fires when the result becomes true, or on Check if it is true.'}],['fail','trig',undefined,{h:'Fires when the result becomes false, or on Check if it is false.'}]]));
 const res=c=>!!co(D[id].val[key](c),'bool');d.on=Object.assign({},d.on,{check:c=>c.fire(res(c)?'pass':'fail')});const f0=d.frame;
 d.frame=(c,dt)=>{if(f0)f0(c,dt);const v=res(c);if(c.st.pf!==undefined&&v!==c.st.pf)c.fire(v?'pass':'fail');c.st.pf=v;};}
const CONDOPS=['=','≠','<','>','≤','≥','between','contains','starts with','ends with','is empty','is not empty','is on','is off','expression'];
function condEval(c){const op=c.get('op'),a=c.get('a'),b=c.get('b'),x=c.get('c');const n=v=>co(v,'num'),t=v=>co(v,'text');
 const num=v=>v!==''&&v!==null&&!isNaN(+v);const eq=num(a)&&num(b)?n(a)===n(b):t(a)===t(b);
 switch(op){case'=':return eq;case'≠':return!eq;case'<':return n(a)<n(b);case'>':return n(a)>n(b);case'≤':return n(a)<=n(b);case'≥':return n(a)>=n(b);
  case'between':return n(a)>=Math.min(n(b),n(x))&&n(a)<=Math.max(n(b),n(x));case'contains':return t(a).includes(t(b));case'starts with':return t(a).startsWith(t(b));case'ends with':return t(a).endsWith(t(b));
  case'is empty':return t(a)==='';case'is not empty':return t(a)!=='';case'is on':return co(a,'bool');case'is off':return!co(a,'bool');
  case'expression':{const src=c.get('expr');try{if(c.st.es!==src){c.st.ep=parseScript('out ('+src+')');c.st.es=src;}const env={vars:{c:x},a,b,t:x,runs:0,txt:'',num:0,emit:()=>{}};runScript(c.st.ep,env);c.st.err='';return!!env.num;}catch(e){c.st.err=e.message;c.st.es=null;return false;}}}
 return false;}
def('COND',{n:'Condition',cat:'logic',w:190,ins:[['a','any',1,{l:'A'}],['op','text','=',opt(...CONDOPS),{l:'Test'}],['b','any',1,{l:'B'}],['c','any',10,{l:'C',h:'Used by between (A between B and C) and by expressions.'}],['expr','text','a > b and a < c',{l:'Expression',h:'For the expression test, e.g. a > b and a < c, or a + b == 10. Names: a, b, c.'}]],
 outs:[['result','bool'],['error','text',undefined,{h:'What went wrong in the expression, if anything.'}]],desc:'Tests A against B with the test you pick (or your own expression), and fires Pass or Fail.',
 val:{result:c=>condEval(c),error:c=>{condEval(c);return c.st.err||'';}}});
def('PASSFAIL',{n:'Pass / Fail',cat:'logic',w:190,ins:[['in','any',false,{l:'Result',h:'Wire a condition here: anything on, true, non-zero or non-empty counts as a pass.'}],['passText','text','PASS',{l:'Pass text'}],['failText','text','FAIL',{l:'Fail text'}],['check','trig',undefined,{h:'Tests Result now and fires Pass or Fail.'}]],
 outs:[['text','text',undefined,{h:'Pass text or Fail text, matching the current result.'}],['passed','bool'],['pass','trig'],['fail','trig']],
 desc:'Turns a result into a Pass or a Fail: fires the matching trigger and outputs your Pass or Fail text.',
 val:{passed:c=>!!co(c.get('in'),'bool'),text:c=>co(c.get('in'),'bool')?c.get('passText'):c.get('failText')},
 on:{check:c=>c.fire(co(c.get('in'),'bool')?'pass':'fail')},frame:c=>{const v=!!co(c.get('in'),'bool');if(c.st.v!==undefined&&v!==c.st.v)c.fire(v?'pass':'fail');c.st.v=v;}});
def('SENDTXT',{n:'Send Text',cat:'text',w:170,ins:[['text','text','Hello',{h:'The text to send. Wire any text source here.'}],['send','trig',undefined,{h:'Copies Text to the output.'}],['clear','trig']],
 outs:[['out','text',undefined,{h:'The text from the last Send. It holds until the next one.'}],['sent','trig']],desc:'Holds text until told to send it: on Send, Text is copied to Out and Sent fires.',
 init:c=>{c.st.o='';},on:{send:c=>{c.st.o=c.get('text');c.fire('sent');},clear:c=>{c.st.o='';}},val:{out:c=>c.st.o??''}});
def('SENDVAL',{n:'Send Value',cat:'data',w:170,ins:[['value','any',0,{h:'The value to send. Wire anything here.'}],['send','trig'],['clear','trig']],outs:[['out','any'],['sent','trig']],desc:'Like Send Text for any kind of value: holds what it got on the last Send.',
 init:c=>{c.st.o=0;},on:{send:c=>{c.st.o=c.get('value');c.fire('sent');},clear:c=>{c.st.o=0;}},val:{out:c=>c.st.o??0}});
[['COMPARE','out'],['TEQ','out'],['CONTAINS','found'],['COND','result']].forEach(([i,k])=>addPF(i,k));

// ---------- variables & memory
const VT={number:'num',text:'text',bool:'bool',color:'color'};
def('VAR',{n:'Variable',cat:'data',ins:[['name','text','score'],['initial','any',0]],cfg:[['type','text','number',opt('number','text','bool','color')]],
 io:n=>({outs:norm([['value',VT[n.p.type||'number']||'any'],['changed','trig']])}),
 desc:'Reads a shared variable by name. Any Variable Writer with the same name changes it everywhere.',
 val:{value:c=>{const nm=c.get('name');return co(nm in W.vars?W.vars[nm]:c.get('initial'),VT[c.n.p.type||'number']);}}});
def('VARW',{n:'Variable Writer',cat:'data',ins:[['write','trig'],['name','text','score'],['value','any',1],['mode','text','set',opt('set','add','subtract','toggle','append')]],outs:[['done','trig']],
 desc:'When Write fires, changes the named variable: set it, add to it, toggle it or append text.',
 on:{write:c=>{const nm=c.get('name'),v=c.get('value'),cur=nm in W.vars?W.vars[nm]:varInit(nm);let x;switch(c.get('mode')){case'add':x=co(cur,'num')+co(v,'num');break;case'subtract':x=co(cur,'num')-co(v,'num');break;case'toggle':x=!co(cur,'bool');break;case'append':x=co(cur,'text')+co(v,'text');break;default:x=v;}setVar(nm,x);c.fire('done');}}});
def('LIST',{n:'List',cat:'data',ins:[['name','text','items'],['index','num',0],['value','any'],['push','trig',undefined,{l:'Add to end'}],['set','trig',undefined,{l:'Set at index'}],['insert','trig',undefined,{l:'Insert at index'}],['removeAt','trig',undefined,{l:'Remove at index'}],['pop','trig',undefined,{l:'Remove last'}],['clear','trig']],
 outs:[['item','any',undefined,{l:'Item at index'}],['length','num'],['joined','text'],['changed','trig']],desc:'A shared list of values, by name.',
 on:{push:c=>lst(c,a=>a.push(c.get('value'))),set:c=>lst(c,a=>{a[c.get('index')|0]=c.get('value');}),insert:c=>lst(c,a=>a.splice(c.get('index')|0,0,c.get('value'))),removeAt:c=>lst(c,a=>a.splice(c.get('index')|0,1)),pop:c=>lst(c,a=>a.pop()),clear:c=>lst(c,a=>a.splice(0))},
 val:{item:c=>(W.lists[c.get('name')]||[])[c.get('index')|0]??'',length:c=>(W.lists[c.get('name')]||[]).length,joined:c=>(W.lists[c.get('name')]||[]).map(x=>co(x,'text')).join(', ')}});
function lst(c,f){const nm=c.get('name');const a=W.lists[nm]||(W.lists[nm]=[]);f(a);bump();root.each(r=>{if(r.d.id==='LIST'&&get(r,'name')===nm)fire(r,'changed');});}
def('RAM',{n:'Memory',cat:'data',ins:[['address','num',0],['data','num',0],['write','trig'],['clear','trig']],cfg:[['size','num',256,{h:'Number of cells.'}]],outs:[['out','num',undefined,{l:'Value at address'}],['written','trig']],
 desc:'A block of numbered memory cells. Write stores Data at Address; Out always reads Address.',
 on:{write:c=>{const n=clamp((c.n.p.size??256)|0,1,65536);c.st.m=c.st.m||[];c.st.m[((c.get('address')|0)%n+n)%n]=c.get('data');c.fire('written');},clear:c=>{c.st.m=[];}},
 val:{out:c=>{const n=clamp((c.n.p.size??256)|0,1,65536);return(c.st.m||[])[((c.get('address')|0)%n+n)%n]??0;}}});
def('REG',{n:'Register',cat:'data',w:140,ins:[['data','any'],['store','trig'],['clear','trig']],outs:[['out','any']],desc:'Holds one value. Store copies Data in.',on:{store:c=>{c.st.v=c.get('data');},clear:c=>{c.st.v='';}},val:{out:c=>c.st.v??''}});

// ---------- colour
def('COLOR3',{n:'Color3',cat:'color',w:140,ins:[['r','num',67,{l:'Red'}],['g','num',217,{l:'Green'}],['b','num',234,{l:'Blue'}]],outs:[['color','color'],['hex','text']],desc:'A colour from red, green and blue, each 0 to 255.',val:{color:c=>rgbHex(c.get('r'),c.get('g'),c.get('b')),hex:c=>rgbHex(c.get('r'),c.get('g'),c.get('b'))}});
def('CPICK',{n:'Colour',cat:'color',w:130,ins:[['value','color','#ff4d3f']],outs:[['color','color']],desc:'A colour you pick.',val:{color:c=>c.get('value')}});
def('HSV',{n:'HSV Colour',cat:'color',w:140,ins:[['h','num',190,{l:'Hue 0-360'}],['s','num',80,{l:'Saturation'}],['v','num',90,{l:'Brightness'}]],outs:[['color','color']],desc:'A colour from hue, saturation and brightness.',
 val:{color:c=>{const h=((c.get('h')%360)+360)%360/60,s=clamp(c.get('s'),0,100)/100,v=clamp(c.get('v'),0,100)/100,i=Math.floor(h),f=h-i,p=v*(1-s),q=v*(1-s*f),t=v*(1-s*(1-f));const[r,g,b]=[[v,t,p],[q,v,p],[p,v,t],[p,q,v],[t,p,v],[v,p,q]][i%6];return rgbHex(r*255,g*255,b*255);}}});
def('CMIX',{n:'Mix Colours',cat:'color',w:140,ins:[['a','color','#000000'],['b','color','#ffffff'],['t','num',0.5]],outs:[['color','color']],desc:'Blends from A (t=0) to B (t=1).',val:{color:c=>{const a=hexRgb(c.get('a')),b=hexRgb(c.get('b')),t=clamp(c.get('t'),0,1);return rgbHex(...a.map((x,i)=>x+(b[i]-x)*t));}}});
def('CSPLIT',{n:'Split Colour',cat:'color',w:140,ins:[['color','color']],outs:[['r','num',undefined,{l:'Red'}],['g','num',undefined,{l:'Green'}],['b','num',undefined,{l:'Blue'}]],desc:'Reads red, green and blue from a colour.',val:{r:c=>hexRgb(c.get('color'))[0],g:c=>hexRgb(c.get('color'))[1],b:c=>hexRgb(c.get('color'))[2]}});

// ---------- UI
function sty(el,k,v){if(!el._s)el._s={};if(el._s[k]!==v){el._s[k]=v;if(k[0]==='-')el.style.setProperty(k,v);else el.style[k]=v;}}
function place(c,el,P){if(P.board){sty(el,'position','relative');return;}sty(el,'display',c.get('visible')?'':'none');sty(el,'position',P.flow?'relative':'absolute');sty(el,'left',P.flow?'':c.get('x')+'px');sty(el,'top',P.flow?'':c.get('y')+'px');
 const w=c.get('w'),h=c.get('h');if(w!==undefined)sty(el,'width',w>0?w+'px':'');if(h!==undefined)sty(el,'height',h>0?h+'px':'');}
const RT=id=>root&&root.R.get(id);
def('UIPANEL',{n:'UI Composer',cat:'ui',w:180,ins:[...UIC,['title','text','Panel'],...XY(20,20),['w','num',320],['h','num',220],['bg','color','#11181b',{l:'Background'}],['border','color','#2c393f'],['layout','text','free',opt('free','column','row','grid')],['columns','num',3],['gap','num',8],['padding','num',10],VIS],outs:[['ui','ui',undefined,{l:'Panel'}]],
 desc:'A panel on the display. Wire its Panel output into other UI nodes\' Parent to put them inside. Layout arranges children automatically.',val:{ui:c=>c.n.id},
 ui:{make:id=>{const e=document.createElement('div');e.className='u-panel';e.innerHTML='<div class="u-t"></div><div class="u-box"></div>';e._box=e.lastChild;return e;},
  upd:(c,e,P)=>{place(c,e,P);sty(e,'background',c.get('bg'));sty(e,'borderColor',c.get('border'));const t=c.get('title');const tt=e.firstChild;sty(tt,'display',t?'':'none');if(tt.textContent!==t)tt.textContent=t;
   const b=e._box,L=c.get('layout'),g=c.get('gap')+'px';sty(b,'height',t?'calc(100% - 22px)':'100%');sty(b,'padding',c.get('padding')+'px');sty(b,'gap',g);
   sty(b,'display',L==='free'?'block':L==='grid'?'grid':'flex');sty(b,'flexDirection',L==='row'?'row':'column');sty(b,'flexWrap',L==='row'?'wrap':'nowrap');sty(b,'alignItems','flex-start');sty(b,'gridTemplateColumns',L==='grid'?`repeat(${clamp(c.get('columns')|0,1,24)},minmax(0,1fr))`:'');}}});
def('UIBTN',{n:'UI Button',cat:'ui',ins:[...UIC,['text','text','Button'],...XY(10,10),['w','num',120],['h','num',34],['color','color','#43d9ea'],['textColor','color','#04161a',{l:'Text colour'}],['fontSize','num',14,{l:'Font size'}],['enabled','bool',true],VIS],
 outs:[['pressed','trig'],['released','trig'],['held','bool']],desc:'A clickable button on the display. Every property can be wired.',val:{held:c=>!!c.st.h},
 ui:{make:id=>{const e=document.createElement('button');e.className='u-btn';
   e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run||e.disabled)return;ev.preventDefault();e.setPointerCapture?.(ev.pointerId);r.st.h=1;e.classList.add('dn');bump();fire(r,'pressed');});
   const up=()=>{const r=RT(id);e.classList.remove('dn');if(!r||!r.st.h)return;r.st.h=0;bump();fire(r,'released');};e.addEventListener('pointerup',up);e.addEventListener('pointercancel',up);return e;},
  upd:(c,e,P)=>{place(c,e,P);sty(e,'background',c.get('color'));sty(e,'color',c.get('textColor'));sty(e,'fontSize',c.get('fontSize')+'px');const t=c.get('text');if(e.textContent!==t)e.textContent=t;e.disabled=!c.get('enabled');}}});
def('UILBL',{n:'UI Label',cat:'ui',ins:[...UIC,['text','text','Label'],...XY(10,10),['w','num',0,{h:'0 means fit the text.'}],['size','num',16],['color','color','#d6e4e8'],['align','text','left',opt('left','center','right')],['bold','bool',false],VIS],outs:[],desc:'Text on the display.',
 ui:{make:()=>{const e=document.createElement('div');e.className='u-lbl';return e;},upd:(c,e,P)=>{place(c,e,P);sty(e,'fontSize',c.get('size')+'px');sty(e,'color',c.get('color'));sty(e,'textAlign',c.get('align'));sty(e,'fontWeight',c.get('bold')?'700':'400');const t=c.get('text');if(e.textContent!==t)e.textContent=t;}}});
def('UITOG',{n:'UI Toggle',cat:'ui',ins:[...UIC,['label','text','Power'],...XY(10,10),['color','color','#43d9ea'],['textColor','color','#d6e4e8',{l:'Text colour'}],['set','trig'],['setTo','bool',true,{l:'Set to'}],VIS],cfg:[['initial','bool',false]],
 outs:[['on','bool'],['changed','trig'],['turnedOn','trig',undefined,{l:'Turned on'}],['turnedOff','trig',undefined,{l:'Turned off'}]],desc:'An on/off switch on the display.',init:c=>{c.st.on=!!c.n.p.initial;},
 on:{set:c=>tgSet(c.r,c.get('setTo'))},val:{on:c=>!!c.st.on},
 ui:{make:id=>{const e=document.createElement('div');e.className='u-tg';e.innerHTML='<i></i><span></span>';e.addEventListener('click',()=>{const r=RT(id);if(r&&W.run){bump();tgSet(r,!r.st.on);}});return e;},
  upd:(c,e,P)=>{place(c,e,P);e.classList.toggle('on',!!c.st.on);sty(e,'color',c.get('textColor'));e.style.setProperty('--tc',c.get('color'));const s=e.lastChild,t=c.get('label');if(s.textContent!==t)s.textContent=t;}}});
function tgSet(r,v){if(!!r.st.on===!!v)return;r.st.on=!!v;fire(r,'changed');fire(r,v?'turnedOn':'turnedOff');}
def('UISLD',{n:'UI Slider',cat:'ui',ins:[...UIC,...XY(10,10),['w','num',180],['min','num',0],['max','num',100],['step','num',1],['color','color','#43d9ea'],VIS],cfg:[['initial','num',50]],outs:[['value','num'],['changed','trig']],desc:'A slider on the display.',
 init:c=>{c.st.v=c.n.p.initial??50;},val:{value:c=>c.st.v??0},
 ui:{make:id=>{const e=document.createElement('input');e.type='range';e.className='u-sl';e.addEventListener('input',()=>{const r=RT(id);if(!r)return;r.st.v=+e.value;bump();fire(r,'changed');});return e;},
  upd:(c,e,P)=>{place(c,e,P);e.min=c.get('min');e.max=c.get('max');e.step=c.get('step')||'any';sty(e,'accentColor',c.get('color'));if(e.ownerDocument.activeElement!==e&&+e.value!==c.st.v)e.value=c.st.v;}}});
def('UITB',{n:'UI Text Box',cat:'ui',ins:[...UIC,['setText','text','',{l:'Text to set',h:'Text that Set puts into the box. Wire any text here.'}],['set','trig',undefined,{h:'Puts Text to set into the box.'}],['placeholder','text','Type here'],...XY(10,10),['w','num',200],['h','num',32],['clear','trig'],VIS],outs:[['text','text'],['submitted','trig',undefined,{l:'Enter pressed'}],['changed','trig']],
 desc:'A text field on the display. Enter fires Submitted.',on:{clear:c=>{c.st.t='';c.st.cl=1;},set:c=>{c.st.t=c.get('setText');c.st.sv=1;c.fire('changed');}},val:{text:c=>c.st.t||''},
 ui:{make:id=>{const e=document.createElement('input');e.className='u-tb';e.addEventListener('input',()=>{const r=RT(id);if(!r)return;r.st.t=e.value;bump();fire(r,'changed');});e.addEventListener('keydown',ev=>{ev.stopPropagation();if(ev.key==='Enter'){const r=RT(id);if(r){bump();fire(r,'submitted');}}});return e;},
  upd:(c,e,P)=>{place(c,e,P);e.placeholder=c.get('placeholder');if(c.st.cl){e.value='';c.st.cl=0;}if(c.st.sv){e.value=c.st.t;c.st.sv=0;}}}});
def('UIRECT',{n:'UI Shape',cat:'ui',ins:[...UIC,...XY(10,10),['w','num',60],['h','num',60],['color','color','#ff4d3f'],['radius','num',0,{h:'Corner rounding. Half the size makes a circle.'}],['border','color','#000000'],['borderWidth','num',0,{l:'Border width'}],['glow','bool',false],VIS],outs:[['clicked','trig'],['hover','bool']],
 desc:'A coloured box or circle on the display.',val:{hover:c=>!!c.st.hv},
 ui:{make:id=>{const e=document.createElement('div');e.addEventListener('click',()=>{const r=RT(id);if(r&&W.run){bump();fire(r,'clicked');}});e.addEventListener('pointerenter',()=>{const r=RT(id);if(r)r.st.hv=1;});e.addEventListener('pointerleave',()=>{const r=RT(id);if(r)r.st.hv=0;});return e;},
  upd:(c,e,P)=>{place(c,e,P);const col=c.get('color');sty(e,'background',col);sty(e,'borderRadius',c.get('radius')+'px');sty(e,'border',c.get('borderWidth')+'px solid '+c.get('border'));sty(e,'boxShadow',c.get('glow')?'0 0 18px '+col:'');}}});
def('UIREP',{n:'UI Button Generator',cat:'ui',w:190,ins:[...UIC,['count','num',9],['labels','text','1,2,3,4,5,6,7,8,9',{h:'Comma-separated labels. Missing ones use the button number.'}],['columns','num',3],...XY(10,10),['cellW','num',48,{l:'Button width'}],['cellH','num',40,{l:'Button height'}],['gap','num',6],['color','color','#1f292e'],['textColor','color','#d6e4e8',{l:'Text colour'}],VIS],
 outs:[['pressed','trig'],['index','num'],['label','text']],desc:'Generates a grid of buttons from a count and a list of labels. Pressed tells you which one.',val:{index:c=>c.st.i|0,label:c=>c.st.l||''},
 ui:{make:id=>{const e=document.createElement('div');e.className='u-rep';e.addEventListener('pointerdown',ev=>{const b=ev.target.closest('button');const r=RT(id);if(!b||!r||!W.run)return;ev.preventDefault();r.st.i=+b.dataset.i;r.st.l=b.textContent;bump();fire(r,'pressed');});return e;},
  upd:(c,e,P)=>{place(c,e,P);const n=clamp(c.get('count')|0,0,256),L=list(c.get('labels')),cw=c.get('cellW'),ch=c.get('cellH');sty(e,'gridTemplateColumns',`repeat(${clamp(c.get('columns')|0,1,32)},${cw}px)`);sty(e,'gap',c.get('gap')+'px');
   const key=n+'|'+L.join(',');if(e._k!==key){e._k=key;e.innerHTML=rg(n).map(i=>`<button data-i="${i}">${esc(L[i]!==undefined&&L[i]!==''?L[i]:i+1)}</button>`).join('');}
   const st=`${cw}|${ch}|${c.get('color')}|${c.get('textColor')}`;if(e._st!==st){e._st=st;for(const b of e.children){b.style.width=cw+'px';b.style.height=ch+'px';b.style.background=c.get('color');b.style.color=c.get('textColor');}}}}});
def('UICV',{n:'UI Pixel Canvas',cat:'ui',w:180,ins:[...UIC,...XY(10,10),['cols','num',16,{l:'Columns'}],['rows','num',16],['scale','num',12,{l:'Pixel size'}],['px','num',0,{l:'Pixel X'}],['py','num',0,{l:'Pixel Y'}],['color','color','#43d9ea'],['draw','trig'],['fill','trig'],['clear','trig'],['bg','color','#000000',{l:'Background'}],VIS],
 outs:[['clicked','trig'],['clickX','num',undefined,{l:'Click X'}],['clickY','num',undefined,{l:'Click Y'}],['pixel','color',undefined,{l:'Colour at X,Y'}]],desc:'A grid of pixels. Draw paints Colour at Pixel X, Y. Clicking a pixel fires Clicked with its position.',
 on:{draw:c=>{cvA(c);const x=c.get('px')|0,y=c.get('py')|0;if(x>=0&&y>=0&&x<c.st.w&&y<c.st.h){c.st.p[y*c.st.w+x]=c.get('color');c.st.dirty=1;}},fill:c=>{cvA(c);c.st.p.fill(c.get('color'));c.st.dirty=1;},clear:c=>{cvA(c);c.st.p.fill(null);c.st.dirty=1;}},
 val:{clickX:c=>c.st.cx|0,clickY:c=>c.st.cy|0,pixel:c=>{cvA(c);return c.st.p[(c.get('py')|0)*c.st.w+(c.get('px')|0)]||c.get('bg');}},
 ui:{make:id=>{const e=document.createElement('canvas');e.className='u-cv';e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run)return;const b=e.getBoundingClientRect();r.st.cx=Math.floor((ev.clientX-b.left)/b.width*e.width);r.st.cy=Math.floor((ev.clientY-b.top)/b.height*e.height);bump();fire(r,'clicked');});return e;},
  upd:(c,e,P)=>{cvA(c);place(c,e,P);const s=c.get('scale');sty(e,'width',c.st.w*s+'px');sty(e,'height',c.st.h*s+'px');if(e.width!==c.st.w||e.height!==c.st.h){e.width=c.st.w;e.height=c.st.h;c.st.dirty=1;}
   const bg=c.get('bg');if(c.st.dirty||e._bg!==bg){c.st.dirty=0;e._bg=bg;const x=e.getContext('2d');x.fillStyle=bg;x.fillRect(0,0,e.width,e.height);c.st.p.forEach((p,i)=>{if(p){x.fillStyle=p;x.fillRect(i%c.st.w,Math.floor(i/c.st.w),1,1);}});}}}});
function cvA(c){const w=clamp(c.get('cols')|0,1,256),h=clamp(c.get('rows')|0,1,256);if(!c.st.p||c.st.w!==w||c.st.h!==h){c.st.p=new Array(w*h).fill(null);c.st.w=w;c.st.h=h;c.st.dirty=1;}}

// ---------- DEVICES: interactive gadgets that live on the display and share one little environment
const ENV={temp:20,ambient:20,light:0,wind:0,_h:0,_c:0,_l:0,_w:0};
function envStep(dt){const s=dt/1000;ENV.light=ENV._l;ENV.wind=ENV._w;ENV.temp+=((ENV.ambient-ENV.temp)*0.04+ENV._h-ENV._c*Math.max(0,(ENV.temp-ENV.ambient+6)/12))*s;ENV.temp=clamp(ENV.temp,-40,400);ENV._h=ENV._c=ENV._l=ENV._w=0;}
function envReset(){Object.assign(ENV,{temp:ENV.ambient,light:0,wind:0,_h:0,_c:0,_l:0,_w:0});}
const DEVC=[...UIC];
const dv=(id,o)=>{o.cat='dev';o.ins=(o.ins||[]).filter(x=>!['parent','x','y','visible'].includes(Array.isArray(x)?x[0]:x.k));def(id,o);};
const isBoardDev=d=>d&&(d.cat==='dev'||d.cat==='world'||d.cat==='game')&&d.ui;
const mkEl=(cls,html)=>{const e=document.createElement('div');e.className='dv '+cls;if(html)e.innerHTML=html;return e;};
const txt=(el,t)=>{t=String(t);if(el.textContent!==t)el.textContent=t;};
function dragVal(e,id,fn){e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run)return;ev.preventDefault();ev.stopPropagation();e.setPointerCapture?.(ev.pointerId);fn(r,ev,'down');
 const mv=m=>{const rr=RT(id);if(rr)fn(rr,m,'move');},up=u=>{e.removeEventListener('pointermove',mv);e.removeEventListener('pointerup',up);e.removeEventListener('pointercancel',up);const rr=RT(id);if(rr)fn(rr,u,'up');};
 e.addEventListener('pointermove',mv);e.addEventListener('pointerup',up);e.addEventListener('pointercancel',up);});}
const NOTE_N=['C','C#','D','D#','E','F','F#','G','G#','A','A#','B'];
// ================= v4: THE WORLD =================
// Every gadget on the board has a real body at its spot on the board. Objects (balls and crates)
// fall, roll, get pushed, carried, blown and collected. Lamps light, heaters warm and fans blow the area around them.
const WLD={pts:[],ents:[],objs:[],rects:new Map(),prev:new Map(),S:new Map(),F:{L:[],H:[],Wd:[],M:[]},g:900,ambient:20,drag:.15,show:true,fh:.016,made:0,floor:4000};
const ang=d=>-(+d||0)*Math.PI/180; // gadget angles: degrees, 0 = right, 90 = up
function wBox(k,cx,cy,hw,hh,a,o){return Object.assign({k,cx,cy,hw:Math.max(1,hw),hh:Math.max(1,hh),a:a||0},o||{});}
function wDefaultBox(c,B,S,o){S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,B.w/2,B.h/2,0,o));}
function wSpawn(x,y,o){if(WLD.objs.length>=260){const i=WLD.objs.findIndex(q=>q.kind!=='hero');const z=WLD.objs.splice(Math.max(0,i),1)[0];z.el&&z.el.remove();}const r=clamp(+o.r||10,3,40);
 const ob={id:++WLD.made,x:x+(Math.random()-.5)*2,y,vx:(+o.vx||0)+(Math.random()-.5)*30,vy:+o.vy||0,r,kind:o.kind==='crate'?'crate':'ball',color:co(o.color??'#ffd84a','color'),value:o.value??'',rot:0,m:(r/10)**2*(o.kind==='crate'?1.6:1)};WLD.objs.push(ob);return ob;}
function wFall(t){return t>=1?0:1-t*t;}
function segBox(x1,y1,x2,y2,s){const c=Math.cos(s.a),sn=Math.sin(s.a);const L=(x,y)=>[c*(x-s.cx)+sn*(y-s.cy),-sn*(x-s.cx)+c*(y-s.cy)];const[a1,b1]=L(x1,y1),[a2,b2]=L(x2,y2);let t0=0,t1=1;
 for(const[p,d,h]of[[a1,a2-a1,s.hw],[b1,b2-b1,s.hh]]){if(Math.abs(d)<1e-9){if(p<-h||p>h)return false;continue;}let u=(-h-p)/d,v=(h-p)/d;if(u>v)[u,v]=[v,u];t0=Math.max(t0,u);t1=Math.min(t1,v);if(t0>t1)return false;}return t0<.999&&t1>.001;}
function lightAt(x,y,skip){let v=0;for(const l of WLD.F.L){const d=Math.hypot(x-l.x,y-l.y),f=wFall(d/l.R);if(f<=0)continue;let blk=false;for(const s of WLD.S.values())if(s.opq&&s.k.split(':')[0]!==l.id&&s.k.split(':')[0]!==skip&&segBox(l.x,l.y,x,y,s)){blk=true;break;}if(!blk)v+=l.I*f;}return v;}
function windAt(x,y,out){let mx=0,my=0;for(const w of WLD.F.Wd){const px=x-w.x,py=y-w.y,al=px*w.dx+py*w.dy;if(al<=0||al>=w.len)continue;const pe=Math.abs(px*w.dy-py*w.dx),hw=w.wid/2+al*.3;if(pe>=hw)continue;const s=w.str*(1-al/w.len)*(1-.5*pe/hw);mx+=w.dx*s;my+=w.dy*s;}if(out){out.x=mx;out.y=my;}return Math.hypot(mx,my);}
function heatAt(x,y){let v=0;for(const h of WLD.F.H)v+=h.P*wFall(Math.hypot(x-h.x,y-h.y)/h.R);return v;}
function wCollide(o,s){const dx=o.x-s.cx,dy=o.y-s.cy,c=s.cos,sn=s.sin,lx=c*dx+sn*dy,ly=-sn*dx+c*dy;let qx=clamp(lx,-s.hw,s.hw),qy=clamp(ly,-s.hh,s.hh),nlx,nly,pen;
 if(lx===qx&&ly===qy){const px=s.hw-Math.abs(lx),py=s.hh-Math.abs(ly);if(px<py){nlx=Math.sign(lx)||1;nly=0;pen=px+o.r;qx=nlx*s.hw;}else{nlx=0;nly=Math.sign(ly)||-1;pen=py+o.r;qy=nly*s.hh;}}
 else{const ex=lx-qx,ey=ly-qy,d=Math.hypot(ex,ey);if(d>=o.r)return;nlx=ex/d;nly=ey/d;pen=o.r-d;}
 s.hits.add(o);if(s.solid===false)return;
 const nx=c*nlx-sn*nly,ny=sn*nlx+c*nly;o.x+=nx*pen;o.y+=ny*pen;
 let bvx=0,bvy=0;if(s.p){const wx=s.cx+c*qx-sn*qy,wy=s.cy+sn*qx+c*qy,pc=Math.cos(s.p.a),ps=Math.sin(s.p.a);bvx=clamp((wx-(s.p.cx+pc*qx-ps*qy))/WLD.fh,-1500,1500);bvy=clamp((wy-(s.p.cy+ps*qx+pc*qy))/WLD.fh,-1500,1500);}
 if(s.sv&&nly<-.5){bvx+=c*s.sv;bvy+=sn*s.sv;}
 let rvx=o.vx-bvx,rvy=o.vy-bvy;const vn=rvx*nx+rvy*ny;if(vn<0){const e=o.kind==='hero'?0:s.e??.25;rvx-=(1+e)*vn*nx;rvy-=(1+e)*vn*ny;if(-vn>(s.imp||0))s.imp=-vn;}
 const vt=rvx*-ny+rvy*nx,fr=o.kind==='hero'?0:(s.fr??.06)*(o.kind==='crate'?.35:.12);rvx-=-ny*vt*fr;rvy-=nx*vt*fr;o.vx=bvx+rvx;o.vy=bvy+rvy;if(ny<-.5)o.ground=1;}
function worldStep(dt){const h=Math.min(dt,40)/1000;if(h<=0||!root)return;WLD.fh=h;const S=[],F={L:[],H:[],Wd:[],M:[]};let fl=-1e9;
 root.each(r=>{const d=r.d;if(!isBoardDev(d))return;const B=WLD.rects.get(r.c.n.id);if(!B)return;r.c.B=B;fl=Math.max(fl,B.y+B.h);try{if(d.wb)d.wb(r.c,B,S);else wDefaultBox(r.c,B,S);if(d.wf)d.wf(r.c,B,F);}catch(e){}});
 WLD.floor=fl+1600;for(const s of S){s.hits=new Set();s.imp=0;s.cos=Math.cos(s.a);s.sin=Math.sin(s.a);s.R=Math.hypot(s.hw,s.hh);s.p=WLD.prev.get(s.k)||null;}
 WLD.S=new Map(S.map(s=>[s.k,s]));WLD.F=F;
 const O=WLD.objs,n=4,sh=h/n,wv={x:0,y:0},dr=Math.max(0,1-WLD.drag*h);
 for(const o of O){o.gnd=o.ground;o.ground=0;if(o.kind==='hero'&&!o.hold&&!o.drag)heroCtl(o,h);if(o.hold||o.drag)continue;windAt(o.x,o.y,wv);o.vx+=wv.x/o.m*h;o.vy+=wv.y/o.m*h;
  for(const m of F.M){const dx=m.x-o.x,dy=m.y-o.y,d=Math.hypot(dx,dy);if(d<m.R&&d>1){const a=m.str*(1-d/m.R)/o.m*(m.rep?-1:1);o.vx+=dx/d*a*h;o.vy+=dy/d*a*h;if(!m.rep){const k=Math.max(0,1-4*h*(1-d/m.R));o.vx*=k;o.vy*=k;}if(!m.rep&&d<m.hold+o.r*2){o.vx*=.8;o.vy*=.8;}}}
  o.vx*=dr;o.vy*=dr;}
 for(let it=0;it<n;it++){for(const o of O){
   if(o.hold){o.vx=(o.hold.x-o.x)/sh*.5;o.vy=(o.hold.y-o.y)/sh*.5;o.x+=o.vx*sh;o.y+=o.vy*sh;continue;}
   if(o.drag){o.vx=(o.drag.x-o.x)/sh*.25;o.vy=(o.drag.y-o.y)/sh*.25;}else o.vy+=WLD.g*sh;
   o.x+=o.vx*sh;o.y+=o.vy*sh;
   for(const s of S){if(Math.abs(o.x-s.cx)>s.R+o.r||Math.abs(o.y-s.cy)>s.R+o.r)continue;if(o.hold&&s.k.startsWith(o.hold.id))continue;wCollide(o,s);}}
  for(let i=0;i<O.length;i++){const a=O[i];for(let j=i+1;j<O.length;j++){const b=O[j],dx=b.x-a.x,dy=b.y-a.y,m=a.r+b.r;if(Math.abs(dx)>m||Math.abs(dy)>m)continue;const d=Math.hypot(dx,dy);if(d<=0||d>=m)continue;
   const nx=dx/d,ny=dy/d,o_=(m-d),wa=b.m/(a.m+b.m),wb=a.m/(a.m+b.m);if(!a.hold&&!a.drag){a.x-=nx*o_*wa;a.y-=ny*o_*wa;}if(!b.hold&&!b.drag){b.x+=nx*o_*wb;b.y+=ny*o_*wb;}
   const rv=(b.vx-a.vx)*nx+(b.vy-a.vy)*ny;if(rv<0){const im=-(1.3)*rv/(1/a.m+1/b.m);a.vx-=im*nx/a.m;a.vy-=im*ny/a.m;b.vx+=im*nx/b.m;b.vy+=im*ny/b.m;}if(ny>.5)a.ground=1;}}}
 for(const o of O){if(o.kind==='ball')o.rot+=o.vx*h/o.r;if(o.y>WLD.floor||!isFinite(o.x+o.y)){if(o.kind==='hero'&&isFinite(o.x+o.y))o.kill=1;else o.dead=1;}if(o.sq)o.sq*=Math.max(0,1-10*h);}
 WLD.prev=new Map(S.map(s=>[s.k,{cx:s.cx,cy:s.cy,a:s.a}]));
 WLD.beams=[];WLD.ents=[];root.each(r=>{if(r.d.ws&&r.c.B&&WLD.rects.has(r.c.n.id)){bump();try{r.d.ws(r.c,r.c.B,h);}catch(e){}}});
 ptsStep(h);if(O.some(o=>o.dead)){for(const o of O)if(o.dead&&o.el)o.el.remove();WLD.objs=O.filter(o=>!o.dead);}}
function worldReset(){for(const o of WLD.objs)o.el&&o.el.remove();WLD.objs=[];WLD.pts=[];WLD.ents=[];WLD.prev=new Map();WLD.F={L:[],H:[],Wd:[],M:[]};WLD.S=new Map();}
const SVGN='http://www.w3.org/2000/svg',svgEl=(t,a)=>{const e=document.createElementNS(SVGN,t);for(const k in a)e.setAttribute(k,a[k]);return e;};
function worldRender(){const L=$('#wlayer');if(!L)return;const fx=L.querySelector('#wfx'),ob=L.querySelector('#wobj'),defs=L.querySelector('defs');
 const grad=col=>{const id='lg'+col.replace(/[^0-9a-z]/gi,'');if(!defs.querySelector('#'+id)){const g=svgEl('radialGradient',{id});g.innerHTML=`<stop offset="0" stop-color="${col}" stop-opacity=".55"/><stop offset=".35" stop-color="${col}" stop-opacity=".18"/><stop offset="1" stop-color="${col}" stop-opacity="0"/>`;defs.appendChild(g);}return`url(#${id})`;};
 let h='';const F=WLD.F,show=WLD.show&&!editing;
 if(show){for(const l of F.L)h+=`<circle cx="${l.x}" cy="${l.y}" r="${l.R}" fill="${grad(l.col)}" opacity="${clamp(l.I,0,1.5)}"/>`;
  for(const q of F.H)h+=`<circle cx="${q.x}" cy="${q.y}" r="${q.R}" fill="${grad('#ff5a2a')}" opacity="${clamp(q.P/8,0,.9)}"/>`;
  const t=performance.now()/1000;for(const w of F.Wd){if(w.str<20)continue;const px=-w.dy,py=w.dx,hw0=w.wid/2,hw1=hw0+w.len*.3,ex=w.x+w.dx*w.len,ey=w.y+w.dy*w.len;
   h+=`<polygon points="${w.x+px*hw0},${w.y+py*hw0} ${ex+px*hw1},${ey+py*hw1} ${ex-px*hw1},${ey-py*hw1} ${w.x-px*hw0},${w.y-py*hw0}" fill="#bfefff" opacity="${clamp(w.str/4000,.03,.12)}"/>`;
   for(let i=-2;i<=2;i++){const f=i/2.5;h+=`<line x1="${w.x+px*hw0*f}" y1="${w.y+py*hw0*f}" x2="${ex+px*hw1*f}" y2="${ey+py*hw1*f}" stroke="#d9f6ff" stroke-width="2" stroke-dasharray="10 26" stroke-dashoffset="${-(t*w.str/6)%36}" opacity=".45"/>`;}}
  for(const m of F.M)h+=`<circle cx="${m.x}" cy="${m.y}" r="${m.R}" fill="none" stroke="${m.rep?'#ff6b6b':'#8ab4f8'}" stroke-width="1.5" stroke-dasharray="4 8" opacity=".5"/><circle cx="${m.x}" cy="${m.y}" r="${m.R*.6}" fill="none" stroke="${m.rep?'#ff6b6b':'#8ab4f8'}" stroke-width="1" stroke-dasharray="3 9" opacity=".35"/>`;}
 for(const b of WLD.beams||[])h+=`<line x1="${b.x1}" y1="${b.y1}" x2="${b.x2}" y2="${b.y2}" stroke="${b.col}" stroke-width="6" opacity=".25" stroke-linecap="round"/><line x1="${b.x1}" y1="${b.y1}" x2="${b.x2}" y2="${b.y2}" stroke="${b.col}" stroke-width="2" stroke-linecap="round"/>${b.hit?`<circle cx="${b.x2}" cy="${b.y2}" r="5" fill="${b.col}" opacity=".8"/>`:''}`;
 if(fx._h!==h){fx._h=h;fx.innerHTML=h;}
 renderEnts(L);
 for(const o of WLD.objs){if(!o.el){const g=svgEl('g',{'data-o':o.id,class:'wo'+(o.kind==='hero'?' hero':'')});g.innerHTML=o.kind==='hero'?heroSVG(o):o.kind==='crate'?`<rect x="${-o.r}" y="${-o.r}" width="${2*o.r}" height="${2*o.r}" rx="${o.r*.2}"/><path d="M${-o.r*.7} ${-o.r*.7}L${o.r*.7} ${o.r*.7}M${o.r*.7} ${-o.r*.7}L${-o.r*.7} ${o.r*.7}" class="x"/><text y="${o.r*.32}" font-size="${Math.max(7,o.r*.9)}"></text>`:`<circle r="${o.r}"/><path d="M${-o.r*.75} 0A${o.r*.75} ${o.r*.75} 0 0 1 ${o.r*.75} 0" class="x"/>`;ob.appendChild(g);o.el=g;}
  if(o.el._c!==o.color){o.el._c=o.color;o.el.style.setProperty('--oc',o.color);}if(o.kind==='crate'){const tx=o.el.lastChild,v=String(o.value??'');if(tx.textContent!==v.slice(0,4))tx.textContent=v.slice(0,4);}
  if(o.kind==='hero'){const sq=o.sq||0,st=clamp(-o.vy/2400,-.12,.12)*(o.gnd?0:1),sx=1+sq-st,sy=1-sq+st;o.el.setAttribute('transform',`translate(${o.x.toFixed(1)} ${(o.y+o.r*(1-sy)).toFixed(1)}) scale(${((o.face||1)*sx).toFixed(3)} ${sy.toFixed(3)})`);if(o.el._r!==o.r){o.el._r=o.r;o.el.innerHTML=heroSVG(o);}}else o.el.setAttribute('transform',`translate(${o.x.toFixed(1)} ${o.y.toFixed(1)})${o.kind==='ball'?` rotate(${(o.rot*57.3%360).toFixed(1)})`:''}`);o.el.classList.toggle('held',!!(o.hold||o.drag));}}
// grab objects with the mouse
document.addEventListener('pointerdown',e=>{const g=e.target.closest&&e.target.closest('#wlayer [data-o]');if(!g||!W.run||e.button!==0)return;const o=WLD.objs.find(x=>x.id===+g.dataset.o);if(!o)return;e.preventDefault();e.stopPropagation();
 const p=toWorld(e.clientX,e.clientY);o.drag={x:p.x,y:p.y};const mv=m=>{const q=toWorld(m.clientX,m.clientY);o.drag={x:q.x,y:q.y};};const up=()=>{o.drag=null;window.removeEventListener('pointermove',mv);window.removeEventListener('pointerup',up);};
 window.addEventListener('pointermove',mv);window.addEventListener('pointerup',up);},true);

dv('LAMP',{n:'Lamp',w:170,ins:[...DEVC,...XY(20,20),['on','bool',true,{h:'Lights the lamp.'}],['color','color','#ffd84a'],['brightness','num',1,{h:'0 to 1.'}],['range','num',360,{h:'How far across the board its light reaches. Light Sensors in range see it; doors and platforms cast shadows.'}],['size','num',40],['shape','text','round',opt('round','square','bulb')],VIS],
 outs:[['lit','bool']],desc:'A light that really shines across the board. Light Sensors nearby pick it up, and solid things like doors and platforms block it.',
 val:{lit:c=>!!c.get('on')&&c.get('brightness')>0},
 wf:(c,B,F)=>{const b=clamp(c.get('brightness'),0,2);if(c.get('on')&&b>0)F.L.push({id:c.n.id,x:B.x+B.w/2,y:B.y+B.h/2,I:b,R:Math.max(20,c.get('range')),col:co(c.get('color'),'color')});},
 ui:{make:()=>mkEl('d-lamp','<i></i>'),upd:(c,e,P)=>{place(c,e,P);const s=c.get('size'),on=!!c.get('on'),b=clamp(c.get('brightness'),0,1),col=c.get('color'),sh=c.get('shape');
  sty(e,'width',s+'px');sty(e,'height',(sh==='bulb'?s*1.3:s)+'px');e.dataset.shape=sh;const i=e.firstChild;
  sty(i,'background',on&&b>0?`color-mix(in srgb,${col} ${Math.round(35+65*b)}%,#1a1f22)`:'#1d2428');sty(i,'boxShadow',on&&b>0?`0 0 ${Math.round(s*.25+s*.9*b)}px ${Math.round(s*.12*b)}px ${col}, inset 0 0 ${s/4}px #fff8`:'inset 0 0 6px #000');}}});

dv('KNOB',{n:'Rotary Knob',w:180,ins:[...DEVC,...XY(20,20),['min','num',0],['max','num',100],['step','num',1],['size','num',70],['color','color','#ff9442'],['label','text','KNOB'],['set','trig'],['setTo','num',50,{l:'Set to'}],VIS],cfg:[['initial','num',50]],
 outs:[['value','num'],['amount','num',undefined,{h:'Where the knob is, from 0 to 1.'}],['angle','num'],['changed','trig']],desc:'Drag it round (or scroll over it) to turn it. Value goes from Min to Max.',
 init:c=>{c.st.v=c.n.p.initial??50;},on:{set:c=>{knobSet(c,c.get('setTo'));}},
 val:{value:c=>c.st.v??0,amount:c=>knobT(c),angle:c=>-135+270*knobT(c)},
 ui:{make:id=>{const e=mkEl('d-knob','<div class="kd"><b></b></div><span></span>');
   dragVal(e,id,(r,ev,ph)=>{if(ph==='up')return;const k=e.firstChild.getBoundingClientRect(),cx=k.left+k.width/2,cy=k.top+k.height/2;let a=Math.atan2(ev.clientX-cx,cy-ev.clientY)*180/Math.PI;a=clamp(a,-135,135);
    const mn=get(r,'min'),mx=get(r,'max');bump();knobSet(r.c,mn+(a+135)/270*(mx-mn));});
   e.addEventListener('wheel',ev=>{const r=RT(id);if(!r||!W.run)return;ev.preventDefault();ev.stopPropagation();bump();const st=get(r,'step')||((get(r,'max')-get(r,'min'))/100);knobSet(r.c,(r.st.v??0)+(ev.deltaY<0?st:-st));},{passive:false});return e;},
  upd:(c,e,P)=>{place(c,e,P);const s=c.get('size'),k=e.firstChild;sty(k,'width',s+'px');sty(k,'height',s+'px');sty(e,'--kc',c.get('color'));sty(k,'transform',`rotate(${-135+270*knobT(c)}deg)`);txt(e.lastChild,c.get('label')+' '+fmtN(c.st.v??0));}}});
function knobT(c){const mn=c.get('min'),mx=c.get('max');return mx===mn?0:clamp(((c.st.v??0)-mn)/(mx-mn),0,1);}
function knobSet(c,v){const mn=c.get('min'),mx=c.get('max'),st=c.get('step');v=clamp(v,Math.min(mn,mx),Math.max(mn,mx));if(st>0)v=Math.round((v-mn)/st)*st+mn;v=+v.toFixed(6);if(v!==c.st.v){c.st.v=v;c.fire('changed');}}

dv('FAN',{n:'Fan',w:180,ins:[...DEVC,...XY(20,20),['power','bool',true],['speed','num',2,{l:'Speed (turns/s)'}],['reverse','bool',false],['direction','num',0,{l:'Blows toward (°)',h:'0 blows right, 90 up, 180 left, 270 down.'}],['reach','num',320,{h:'How far the wind travels.'}],['size','num',90],['color','color','#43d9ea'],['blades','num',4],VIS],
 outs:[['spinning','bool'],['rpm','num',undefined,{l:'RPM'}],['angle','num'],['turned','trig',undefined,{l:'Each turn',h:'Fires once per full rotation.'}]],
 desc:'A fan that blows real wind across the board. Wind pushes balls and crates, spins Wind Turbines and cools Thermometers in its path.',
 frame:(c,dt)=>{const tgt=c.get('power')?c.get('speed')*(c.get('reverse')?-1:1):0;c.st.s=(c.st.s||0)+(tgt-(c.st.s||0))*Math.min(1,dt/600);if(Math.abs(c.st.s)<.001&&!tgt)c.st.s=0;
  const a=(c.st.a||0)+c.st.s*360*dt/1000;if(Math.floor(a/360)!==Math.floor((c.st.a||0)/360))c.fire('turned');c.st.a=a;},
 wf:(c,B,F)=>{const s=c.st.s||0;if(Math.abs(s)<.05)return;const a=ang(c.get('direction'))+(s<0?Math.PI:0),dx=Math.cos(a),dy=Math.sin(a),r=Math.min(B.w,B.h)/2;
  F.Wd.push({x:B.x+B.w/2+dx*r,y:B.y+B.h/2+dy*r,dx,dy,len:Math.max(30,c.get('reach')),wid:Math.max(20,c.get('size')),str:Math.abs(s)*420});},
 val:{spinning:c=>Math.abs(c.st.s||0)>.05,rpm:c=>Math.round((c.st.s||0)*60),angle:c=>(((c.st.a||0)%360)+360)%360},
 ui:{make:()=>mkEl('d-fan','<div class="fb"></div><i></i><u></u>'),upd:(c,e,P)=>{place(c,e,P);const s=c.get('size'),n=clamp(c.get('blades')|0,1,12),b=e.firstChild;sty(e,'width',s+'px');sty(e,'height',s+'px');sty(e,'--fc',c.get('color'));
  if(b._n!==n){b._n=n;b.innerHTML=rg(n).map(i=>`<span style="transform:rotate(${i*360/n}deg)"></span>`).join('');}b.style.transform=`rotate(${(c.st.a||0)%360}deg)`;sty(b,'filter',Math.abs(c.st.s||0)>4?'blur(1.5px)':'');
  e.lastChild.style.transform=`rotate(${-(+c.get('direction')||0)+((c.st.s||0)<0?180:0)}deg)`;}}});

dv('HEATER',{n:'Heater',w:170,ins:[...DEVC,...XY(20,20),['power','bool',false],['heat','num',3,{l:'Heat',h:'How hot it gets. Thermometers close by warm up the most.'}],['range','num',300,{h:'How far its warmth reaches.'}],['w','num',90],VIS],outs:[['heating','bool']],
 desc:'Warms the area around it on the board. Thermometers nearby heat up; fans blowing past cool them back down.',val:{heating:c=>!!c.get('power')},
 wf:(c,B,F)=>{if(c.get('power'))F.H.push({x:B.x+B.w/2,y:B.y+B.h/2,P:Math.max(0,c.get('heat')),R:Math.max(20,c.get('range'))});},
 ui:{make:()=>mkEl('d-heat','<i></i><i></i><i></i><i></i><span>HEATER</span>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',c.get('w')+'px');e.classList.toggle('on',!!c.get('power'));}}});

dv('THERMO',{n:'Thermometer',w:170,ins:[...DEVC,...XY(20,20),['min','num',0],['max','num',60],['ambient','num',20,{l:'Room temp',h:'The temperature it drifts back to with no heat nearby.'}],VIS],
 outs:[['temp','num',undefined,{l:'Temperature'}],['hot','bool',undefined,{h:'On above the middle of the scale.'}]],desc:'Reads the temperature right where it sits. Move it closer to a Heater and it reads hotter; wind from a Fan cools it.',
 init:c=>{c.st.t=c.get('ambient');},
 ws:(c,B,h)=>{const x=B.x+B.w/2,y=B.y+B.h/2,amb=c.get('ambient');let tg=amb+heatAt(x,y)*10;const w=windAt(x,y);tg-=Math.min(Math.max(0,tg-amb)+6,w/70);c.st.t=(c.st.t??amb)+(tg-(c.st.t??amb))*Math.min(1,h*.6);},
 val:{temp:c=>Math.round((c.st.t??c.get('ambient'))*10)/10,hot:c=>(c.st.t??0)>(c.get('min')+c.get('max'))/2},
 ui:{make:()=>mkEl('d-thermo','<div class="tt"><i></i></div><b></b><span></span>'),upd:(c,e,P)=>{place(c,e,P);const T=c.st.t??c.get('ambient');const t=(T-c.get('min'))/((c.get('max')-c.get('min'))||1);const i=e.firstChild.firstChild;
  sty(i,'height',clamp(t,0,1)*100+'%');sty(i,'background',`hsl(${clamp(220-240*t,-20,220)} 90% 58%)`);txt(e.children[1],T.toFixed(1)+'°');}}});

dv('LIGHTS',{n:'Light Sensor',w:180,ins:[...DEVC,...XY(20,20),['threshold','num',0.5,{h:'Below this light level the sensor reports Dark.'}],VIS],outs:[['level','num',undefined,{h:'How much lamp light reaches this spot.'}],['dark','bool'],['wentDark','trig',undefined,{l:'Went dark'}],['wentLight','trig',undefined,{l:'Went light'}]],
 desc:'Measures the lamp light reaching its spot on the board. Closer lamps count more, and anything solid in between casts a shadow.',
 ws:c=>{const B=c.B;c.st.lv=lightAt(B.x+B.w/2,B.y+B.h/2,c.n.id);const d=c.st.lv<c.get('threshold');if(c.st.d!==undefined&&d!==c.st.d)c.fire(d?'wentDark':'wentLight');c.st.d=d;},
 val:{level:c=>Math.round((c.st.lv||0)*100)/100,dark:c=>(c.st.lv||0)<c.get('threshold')},
 ui:{make:()=>mkEl('d-ls','<i></i><span></span>'),upd:(c,e,P)=>{place(c,e,P);const lv=c.st.lv||0,l=clamp(lv/1.5,0,1);sty(e.firstChild,'background',`radial-gradient(circle,hsl(50 100% ${20+60*l}%) 0 35%,#0b0f11 37%)`);txt(e.lastChild,'LIGHT '+lv.toFixed(2));}}});

dv('GAUGE',{n:'Gauge',w:170,ins:[...DEVC,...XY(20,20),['value','num',0],['min','num',0],['max','num',100],['label','text','GAUGE'],['size','num',120],['color','color','#ff4d3f'],VIS],outs:[],desc:'An analog dial with a needle. The needle eases toward Value.',
 frame:(c,dt)=>{const mn=c.get('min'),mx=c.get('max');const t=mx===mn?0:clamp((c.get('value')-mn)/(mx-mn),0,1);c.st.t=(c.st.t??t)+(t-(c.st.t??t))*Math.min(1,dt/180);},
 ui:{make:()=>mkEl('d-gauge','<div class="gf"><i></i><b></b></div><span></span>'),upd:(c,e,P)=>{place(c,e,P);const s=c.get('size');sty(e,'width',s+'px');sty(e.firstChild,'height',s/2+10+'px');sty(e,'--gc',c.get('color'));
  e.firstChild.firstChild.style.transform=`rotate(${-90+180*(c.st.t||0)}deg)`;txt(e.lastChild,c.get('label')+' '+fmtN(c.get('value')));}}});

const SEG={'0':'abcdef','1':'bc','2':'abdeg','3':'abcdg','4':'bcfg','5':'acdfg','6':'acdefg','7':'abc','8':'abcdefg','9':'abcdfg','A':'abcefg','B':'cdefg','C':'adef','D':'bcdeg','E':'adefg','F':'aefg','H':'bcefg','L':'def','O':'abcdef','P':'abefg','U':'bcdef','-':'g','_':'d',' ':''};
const TFONTS=[['Sans','system-ui,Segoe UI,Arial,sans-serif'],['Serif','Georgia,Times New Roman,serif'],['Mono',"'JetBrains Mono',Consolas,monospace"],['Tech','Rajdhani,sans-serif'],['Future','Orbitron,sans-serif'],['Pixel','VT323,monospace'],['Rounded','Fredoka,sans-serif'],['Handwriting',"'Comic Sans MS','Segoe Print',cursive"],['Bold Display','Impact,Haettenschweiler,sans-serif'],['Typewriter',"'Courier New',Courier,monospace"]];
function tsVal(c){let v=c.get('text');const dp=c.get('decimals');if(typeof v==='number'&&dp>=0)v=v.toFixed(Math.min(10,dp|0));else if(typeof v==='number')v=fmtN(v);else if(typeof v==='boolean')v=v?'on':'off';else if(v===undefined||v===null)v='';else if(typeof v==='object')v=JSON.stringify(v);return String(c.get('prefix')??'')+v+String(c.get('suffix')??'');}
function mdLite(t){const il=x=>x.replace(/`([^`]+)`/g,'<code>$1</code>').replace(/\*\*([^*]+)\*\*/g,'<b>$1</b>').replace(/__([^_]+)__/g,'<u>$1</u>').replace(/~~([^~]+)~~/g,'<s>$1</s>').replace(/==([^=]+)==/g,'<mark>$1</mark>').replace(/(^|[^*])\*([^*\n]+)\*/g,'$1<i>$2</i>').replace(/\{(#[0-9a-fA-F]{3,6}|[a-z]+)\|([^}]*)\}/g,(m,col,x)=>`<span style="color:${col}">${x}</span>`);
 return esc(t).split('\n').map(l=>{let m;if(m=l.match(/^(#{1,3})\s+(.*)/))return`<div class="h${m[1].length}">${il(m[2])}</div>`;if(m=l.match(/^\s*[-*]\s+(.*)/))return`<div class="li">${il(m[1])}</div>`;if(/^\s*---+\s*$/.test(l))return'<hr>';return`<div>${il(l)||'&nbsp;'}</div>`;}).join('');}
dv('TEXTSCR',{n:'Text Screen',w:360,ins:[...DEVC,...XY(20,20),['text','any','Hello, **world**!',{h:'Anything: text, numbers, on/off, colours. It shows whatever arrives.'}],
 ['font','num',3,{h:'Font number: '+TFONTS.map((f,i)=>(i+1)+' '+f[0]).join(', ')+'.'}],['size','num',22,{l:'Text size'}],['color','color','#7ff8ff',{l:'Text colour'}],['bg','color','#071014',{l:'Background'}],
 ['bold','bool',false],['italic','bool',false],['underline','bool',false],['align','text','left',opt('left','center','right'),{h:'left, center or right.'}],
 ['markdown','bool',true,{h:'Understands **bold**, *italic*, __underline__, ~~strike~~, ==highlight==, `code`, # headings, - lists, --- lines and {red|coloured text}.'}],
 ['width','num',320,{h:'Screen width in pixels.'}],['height','num',0,{h:'Screen height in pixels. 0 grows to fit the text.'}],['padding','num',10],['border','color','#1e3a44',{l:'Border colour'}],['frame','text','framed',opt('framed','borderless','text only'),{l:'Frame',h:'framed has a border, borderless drops the border, text only drops the border and the background so the words float.'}],['glow','bool',true,{h:'Makes the text glow slightly.'}],
 ['decimals','num',-1,{h:'Decimal places for numbers. -1 shows them as they are.'}],['prefix','text',''],['suffix','text',''],VIS],
 outs:[['shown','text',undefined,{l:'Shown text',h:'Exactly what the screen is showing, as plain text.'}]],
 desc:'A wide screen that shows whatever is wired into Text: words, numbers, on/off or any value, live. Font, size, colours and style can all be wired too. Font is a number so logic can change it.',
 val:{shown:c=>tsVal(c)},
 ui:{make:()=>mkEl('d-txs','<div class="tx"></div>'),upd:(c,e,P)=>{place(c,e,P);const f=TFONTS[clamp((c.get('font')|0)-1,0,TFONTS.length-1)][1],h=c.get('height')|0,col=c.get('color');
  sty(e,'width',Math.max(60,c.get('width')|0)+'px');sty(e,'height',h>0?h+'px':'');sty(e,'minHeight',h>0?'':'30px');const fr=c.get('frame');sty(e,'background',fr==='text only'?'transparent':c.get('bg'));sty(e,'borderColor',c.get('border'));sty(e,'borderWidth',fr==='framed'||!fr?'':'0px');sty(e,'padding',Math.max(0,c.get('padding'))+'px');
  const x=e.firstChild;sty(x,'fontFamily',f);sty(x,'fontSize',Math.max(4,c.get('size'))+'px');sty(x,'color',col);sty(x,'fontWeight',c.get('bold')?'700':'400');sty(x,'fontStyle',c.get('italic')?'italic':'normal');sty(x,'textDecoration',c.get('underline')?'underline':'none');
  sty(x,'textAlign',['left','center','right'].includes(c.get('align'))?c.get('align'):'left');sty(x,'textShadow',c.get('glow')?`0 0 8px color-mix(in srgb,${col} 55%,transparent)`:'none');
  const t=tsVal(c),md=!!c.get('markdown'),k=(md?'1':'0')+t;if(x._k!==k){x._k=k;if(md)x.innerHTML=mdLite(t);else x.textContent=t;}}}});
// ================= v3: MOTION =================
const EASE={linear:t=>t,'ease in':t=>t*t*t,'ease out':t=>1-Math.pow(1-t,3),'ease in-out':t=>t<.5?4*t*t*t:1-Math.pow(-2*t+2,3)/2,
 back:t=>{const c1=1.70158,c3=c1+1;return 1+c3*Math.pow(t-1,3)+c1*Math.pow(t-1,2);},
 elastic:t=>t===0||t===1?t:Math.pow(2,-10*t)*Math.sin((t*10-.75)*(2*Math.PI)/3)+1,
 bounce:t=>{const n=7.5625,d=2.75;if(t<1/d)return n*t*t;if(t<2/d)return n*(t-=1.5/d)*t+.75;if(t<2.5/d)return n*(t-=2.25/d)*t+.9375;return n*(t-=2.625/d)*t+.984375;}};
const WAVES={sine:p=>Math.sin(p*2*Math.PI),triangle:p=>1-4*Math.abs(((p+.25)%1)-.5),square:p=>p%1<.5?1:-1,saw:p=>2*(p%1)-1,ramp:p=>p%1,
 noise:(p,c)=>{const i=Math.floor(p),f=p-i,h=k=>{const x=Math.sin((k+(c.st.seed||0))*127.1)*43758.5453;return(x-Math.floor(x))*2-1;};const s=f*f*(3-2*f);return h(i)*(1-s)+h(i+1)*s;}};
def('OSC',{n:'Oscillator',cat:'motion',w:170,ins:[['enabled','bool',true],['wave','text','sine',opt(...Object.keys(WAVES)),{h:'Shape of the motion: sine, triangle, square, saw, ramp (0 to 1) or smooth noise.'}],['freq','num',.5,{l:'Speed (Hz)',h:'Cycles per second.'}],['amp','num',1,{l:'Amount',h:'How far it swings either side.'}],['offset','num',0,{l:'Centre'}],['phase','num',0,{l:'Phase (°)',h:'Shifts the wave, so two oscillators can move out of step.'}],['sync','trig',undefined,{l:'Restart'}]],
 outs:[['value','num'],['pos','num',undefined,{l:'0 to 1',h:'The same wave scaled from 0 to 1.'}],['cycle','trig',undefined,{l:'Each cycle'}],['high','bool',undefined,{l:'Upper half'}]],
 desc:'A wave generator. Makes a number swing smoothly back and forth forever: wire it into angles, positions, colours, sizes, anything.',
 init:c=>{c.st.p=0;c.st.seed=Math.random()*1000;},on:{sync:c=>{c.st.p=0;}},
 frame:(c,dt)=>{if(!c.get('enabled'))return;const p0=c.st.p||0,p=p0+Math.max(0,c.get('freq'))*dt/1000;if(Math.floor(p)!==Math.floor(p0))c.fire('cycle');c.st.p=p%1e6;},
 val:{value:c=>{const w=WAVES[c.get('wave')]||WAVES.sine;return +(c.get('offset')+c.get('amp')*w((c.st.p||0)+c.get('phase')/360,c)).toFixed(5);},pos:c=>{const w=WAVES[c.get('wave')]||WAVES.sine;const v=w((c.st.p||0)+c.get('phase')/360,c);return +(c.get('wave')==='ramp'?v:(v+1)/2).toFixed(5);},high:c=>{const w=WAVES[c.get('wave')]||WAVES.sine;return w((c.st.p||0)+c.get('phase')/360,c)>(c.get('wave')==='ramp'?.5:0);}}});
def('TWEEN',{n:'Animator',cat:'motion',w:180,ins:[['play','trig',undefined,{h:'Animates from From to To.'}],['back','trig',undefined,{l:'Play back',h:'Animates from where it is back to From.'}],['stop','trig'],['from','num',0],['to','num',100],['time','num',1,{l:'Time (s)'}],['easing','text','ease in-out',opt(...Object.keys(EASE)),{h:'How it speeds up and slows down. Try bounce, elastic and back.'}],['loop','text','off',opt('off','repeat','ping-pong')]],
 outs:[['value','num'],['progress','num',undefined,{h:'0 to 1 through the animation.'}],['running','bool'],['finished','trig']],
 desc:'Moves a number smoothly from one value to another over time, with easing. Great for doors, arms, sliders and anything that should glide instead of jump.',
 init:c=>{c.st.a=c.get('from');c.st.b=c.get('from');c.st.t=1;c.st.r=0;},
 on:{play:c=>{c.st.a=c.get('from');c.st.b=c.get('to');c.st.t=0;c.st.r=1;},back:c=>{c.st.a=twV(c);c.st.b=c.get('from');c.st.t=0;c.st.r=1;},stop:c=>{c.st.a=twV(c);c.st.b=c.st.a;c.st.r=0;c.st.t=1;}},
 frame:(c,dt)=>{if(!c.st.r)return;c.st.t+=dt/1000/Math.max(.01,c.get('time'));if(c.st.t>=1){const L=c.get('loop');if(L==='repeat'){c.st.t%=1;c.fire('finished');}else if(L==='ping-pong'){c.st.t%=1;const x=c.st.a;c.st.a=c.st.b;c.st.b=x;c.fire('finished');}else{c.st.t=1;c.st.r=0;c.fire('finished');}}},
 val:{value:c=>twV(c),progress:c=>+clamp(c.st.t??1,0,1).toFixed(4),running:c=>!!c.st.r}});
function twV(c){const e=EASE[c.get('easing')]||EASE.linear,t=clamp(c.st.t??1,0,1),a=c.st.a??c.get('from'),b=c.st.b??c.get('from');return +(a+(b-a)*e(t)).toFixed(4);}
def('SPRING',{n:'Follower',cat:'motion',w:170,ins:[['target','num',0,{h:'The value to chase.'}],['mode','text','spring',opt('spring','smooth','constant'),{h:'spring overshoots and wobbles, smooth eases in, constant moves at a fixed speed.'}],['speed','num',6,{h:'How quickly it chases (for constant: units per second).'}],['bounce','num',.35,{h:'Spring only: 0 is no wobble, 0.9 is very wobbly.'}],['snap','trig',undefined,{l:'Jump to target'}]],
 outs:[['value','num'],['velocity','num'],['settled','bool'],['arrived','trig']],
 desc:'Chases a target number with spring physics or smoothing, so anything wired to it moves organically instead of snapping.',
 init:c=>{c.st.x=c.get('target');c.st.v=0;c.st.s=1;},on:{snap:c=>{c.st.x=c.get('target');c.st.v=0;}},
 frame:(c,dt)=>{const T=c.get('target'),m=c.get('mode'),sp=Math.max(0,c.get('speed'));let x=c.st.x??T,v=c.st.v||0;const h=Math.min(dt,50)/1000;
  if(m==='constant'){const d=T-x,s=sp*h;x=Math.abs(d)<=s?T:x+Math.sign(d)*s;v=(x-(c.st.x??T))/h;}
  else if(m==='smooth'){const nx=x+(T-x)*(1-Math.exp(-sp*h));v=(nx-x)/h;x=nx;}
  else{const k=sp*sp*4,z=2*Math.sqrt(k)*(1-clamp(c.get('bounce'),0,.98));for(let i=0;i<4;i++){const a=k*(T-x)-z*v;v+=a*h/4;x+=v*h/4;}}
  const st=Math.abs(T-x)<1e-3&&Math.abs(v)<1e-2;if(st){x=T;v=0;}if(st&&!c.st.s)c.fire('arrived');c.st.s=st;c.st.x=x;c.st.v=v;},
 val:{value:c=>+(c.st.x??c.get('target')).toFixed(4),velocity:c=>+(c.st.v||0).toFixed(3),settled:c=>!!c.st.s}});
def('VEC2',{n:'Angle ↔ XY',cat:'motion',w:170,ins:[['angle','num',0,{l:'Angle (°)'}],['dist','num',100,{l:'Distance'}],['x','num',0,{l:'X in'}],['y','num',0,{l:'Y in'}]],
 outs:[['ox','num',undefined,{l:'X'}],['oy','num',undefined,{l:'Y'}],['oa','num',undefined,{l:'Angle of X,Y'}],['od','num',undefined,{l:'Length of X,Y'}]],
 desc:'Turns an angle and distance into X and Y (for circles and orbits), and X,Y back into an angle and length (for aiming).',
 val:{ox:c=>+(c.get('dist')*Math.cos(c.get('angle')*Math.PI/180)).toFixed(4),oy:c=>+(c.get('dist')*Math.sin(c.get('angle')*Math.PI/180)).toFixed(4),oa:c=>+((Math.atan2(c.get('y'),c.get('x'))*180/Math.PI+360)%360).toFixed(3),od:c=>+Math.hypot(c.get('x'),c.get('y')).toFixed(4)}});
// --- motion devices
const mvTo=(cur,tgt,sp,dt)=>{const s=Math.max(0,sp)*dt/1000;const d=tgt-cur;return Math.abs(d)<=s||sp<=0?tgt:cur+Math.sign(d)*s;};
dv('SERVO',{n:'Servo Arm',w:180,ins:[...DEVC,...XY(20,20),['angle','num',0,{l:'Angle (°)',h:'Where the arm points. 0 is right, 90 is up.'}],['speed','num',180,{l:'Speed (°/s)',h:'0 = instant.'}],['length','num',70],['color','color','#ffb000'],VIS],
 outs:[['now','num',undefined,{l:'Current angle'}],['moving','bool'],['arrived','trig'],['tipX','num',undefined,{l:'Tip X'}],['tipY','num',undefined,{l:'Tip Y'}]],
 desc:'A motor arm that swings to an angle at a set speed. Wire an Oscillator, Knob or Animator into Angle.',
 init:c=>{c.st.a=c.get('angle');},frame:(c,dt)=>{const t=c.get('angle'),a=c.st.a??t,n=mvTo(a,t,c.get('speed'),dt);c.st.m=n!==t;if(a!==t&&n===t)c.fire('arrived');c.st.a=n;},
 val:{now:c=>+(c.st.a??c.get('angle')).toFixed(3),moving:c=>!!c.st.m,tipX:c=>+(c.get('length')*Math.cos((c.st.a??0)*Math.PI/180)).toFixed(3),tipY:c=>+(c.get('length')*Math.sin((c.st.a??0)*Math.PI/180)).toFixed(3)},
 ui:{make:()=>mkEl('d-servo','<div class="sv"><b></b></div><i></i>'),upd:(c,e,P)=>{place(c,e,P);const L=Math.max(10,c.get('length'));sty(e,'--mc',c.get('color'));sty(e,'width',L*2+30+'px');sty(e,'height',L*2+30+'px');
  const a=e.firstChild;sty(a,'width',L+'px');a.style.transform=`rotate(${-(c.st.a??c.get('angle'))}deg)`;}}});
dv('PISTON',{n:'Piston',w:200,ins:[...DEVC,...XY(20,20),['extend','num',0,{h:'0 retracted, 1 fully out. On/off works too.'}],['speed','num',2,{l:'Speed (per s)'}],['length','num',120,{l:'Stroke'}],['angle','num',0,{l:'Angle (°)'}],['color','color','#4ad8ff'],VIS],
 outs:[['position','num'],['moving','bool'],['extended','trig'],['retracted','trig']],
 desc:'A hydraulic piston that pushes out and pulls back. Give it a number 0 to 1 (or on/off) and it slides there.',
 frame:(c,dt)=>{const t=clamp(co(c.get('extend'),'num'),0,1),p=c.st.p||0,n=mvTo(p,t,c.get('speed'),dt);c.st.m=n!==t;if(p!==n&&n===1)c.fire('extended');if(p!==n&&n===0)c.fire('retracted');c.st.p=n;},
 val:{position:c=>+(c.st.p||0).toFixed(4),moving:c=>!!c.st.m},
 ui:{make:()=>mkEl('d-pist','<div class="pw"><i class="cy"></i><i class="rod"></i><i class="hd"></i></div>'),upd:(c,e,P)=>{place(c,e,P);const L=Math.max(30,c.get('length')),p=c.st.p||0,an=c.get('angle')||0;sty(e,'--pc',c.get('color'));
  const box=L*2+30;sty(e,'width',(an%180===0?box:Math.max(box*Math.abs(Math.cos(an*Math.PI/180)),40))+'px');sty(e,'height',(an%180===0?40:Math.max(40,box*Math.abs(Math.sin(an*Math.PI/180))))+'px');
  const w=e.firstChild;sty(w,'width',box+'px');w.style.transform=`translate(-50%,-50%) rotate(${-an}deg)`;sty(w.children[0],'width',L+'px');sty(w.children[1],'left',(L-4)+'px');sty(w.children[1],'width',(8+p*L)+'px');sty(w.children[2],'left',(L+4+p*L)+'px');}}});
dv('ROBOARM',{n:'Robot Arm',w:240,ins:[...DEVC,...XY(20,20),['shoulder','num',60,{l:'Shoulder (°)'}],['elbow','num',-60,{l:'Elbow (°)',h:'Bend relative to the upper arm.'}],['grip','bool',false,{h:'Closes the gripper.'}],['speed','num',120,{l:'Speed (°/s)'}],['upper','num',80,{l:'Upper arm'}],['fore','num',70,{l:'Forearm'}],['color','color','#ff9442'],VIS],
 outs:[['tipX','num',undefined,{l:'Tip X'}],['tipY','num',undefined,{l:'Tip Y'}],['moving','bool'],['arrived','trig'],['gripped','bool']],
 desc:'A two-joint robot arm with a gripper. Drive the shoulder and elbow with knobs, oscillators or animators; Tip X/Y tell you where the hand is.',
 init:c=>{c.st.s=c.get('shoulder');c.st.e=c.get('elbow');c.st.g=0;},
 frame:(c,dt)=>{const sp=c.get('speed'),s=c.st.s??c.get('shoulder'),el=c.st.e??c.get('elbow');const ns=mvTo(s,c.get('shoulder'),sp,dt),ne=mvTo(el,c.get('elbow'),sp,dt);const m=ns!==c.get('shoulder')||ne!==c.get('elbow');if(c.st.m&&!m)c.fire('arrived');c.st.m=m;c.st.s=ns;c.st.e=ne;c.st.g=mvTo(c.st.g||0,c.get('grip')?1:0,4,dt);},
 val:{tipX:c=>{const r=Math.PI/180,s=(c.st.s??0)*r,e=(c.st.e??0)*r;return +(c.get('upper')*Math.cos(s)+c.get('fore')*Math.cos(s+e)).toFixed(3);},tipY:c=>{const r=Math.PI/180,s=(c.st.s??0)*r,e=(c.st.e??0)*r;return +(c.get('upper')*Math.sin(s)+c.get('fore')*Math.sin(s+e)).toFixed(3);},moving:c=>!!c.st.m,gripped:c=>(c.st.g||0)>.95},
 ui:{make:()=>mkEl('d-arm','<div class="ab"></div><div class="a1"><div class="a2"><div class="gr"><i></i><i></i></div></div></div>'),upd:(c,e,P)=>{place(c,e,P);const U=Math.max(10,c.get('upper')),F=Math.max(10,c.get('fore')),R=U+F+24;sty(e,'--rc',c.get('color'));sty(e,'width',R*2+'px');sty(e,'height',R+30+'px');
  const a1=e.children[1],a2=a1.firstChild,g=a2.firstChild;sty(a1,'width',U+'px');sty(a2,'width',F+'px');a1.style.transform=`rotate(${-(c.st.s??c.get('shoulder'))}deg)`;a2.style.transform=`rotate(${-(c.st.e??c.get('elbow'))}deg)`;const gp=c.st.g||0;sty(g,'--gp',(8-6*gp)+'px');}}});
// physics box
dv('PHYS',{n:'Physics Box',w:300,ins:[...DEVC,...XY(20,20),['spawn','trig',undefined,{h:'Drops a ball in at Spawn X.'}],['spawnX','num',.5,{l:'Spawn X (0-1)'}],['color','color','#ffd84a',{l:'Ball colour'}],['size','num',8,{l:'Ball radius'}],['gravity','num',900],['bounce','num',.7,{h:'0 = thud, 1 = bounces forever.'}],['wind','num',0],['kick','trig',undefined,{h:'Launches every ball upwards.'}],['clear','trig'],['paddle','bool',true],['paddleX','num',.5,{l:'Paddle X (0-1)'}],['paddleW','num',70,{l:'Paddle width'}],['w','num',280,{l:'Width'}],['h','num',180,{l:'Height'}],['max','num',60,{l:'Max balls'}],['floorKills','bool',false,{l:'Floor removes',h:'Balls that touch the floor disappear (for catch games).'}],VIS],
 outs:[['count','num',undefined,{l:'Balls'}],['hitPaddle','trig',undefined,{l:'Paddle hit'}],['hitFloor','trig',undefined,{l:'Floor hit'}],['hitWall','trig',undefined,{l:'Wall hit'}],['lastX','num',undefined,{l:'Last hit X (0-1)'}],['hits','num',undefined,{l:'Paddle hits'}]],
 desc:'A little physics world. Balls fall, bounce off walls, each other and a paddle you can steer with a value. Click inside it to drop a ball where you click.',
 init:c=>{c.st.b=[];c.st.hits=0;},
 on:{spawn:c=>physAdd(c,clamp(c.get('spawnX'),0,1)*c.get('w'),c.get('size')+2),kick:c=>{for(const b of c.st.b||[]){b.vy=-Math.max(300,c.get('gravity')*.6)-Math.random()*150;b.vx+=(Math.random()-.5)*200;}},clear:c=>{c.st.b=[];}},
 frame:(c,dt)=>{const B=c.st.b||(c.st.b=[]);if(!B.length)return;const W_=Math.max(60,c.get('w')),H=Math.max(60,c.get('h')),g=c.get('gravity'),bn=clamp(c.get('bounce'),0,1.05),wd=c.get('wind'),pd=c.get('paddle'),px=clamp(c.get('paddleX'),0,1)*W_,pw=c.get('paddleW'),py=H-14,fk=c.get('floorKills');
  const steps=Math.ceil(Math.min(dt,50)/8),h=Math.min(dt,50)/1000/steps;let hitP=0,hitF=0,hitW=0;
  for(let s=0;s<steps;s++){for(const b of B){b.vy+=g*h;b.vx+=wd*h;b.x+=b.vx*h;b.y+=b.vy*h;
    if(b.x<b.r){b.x=b.r;b.vx=Math.abs(b.vx)*bn;hitW=1;}if(b.x>W_-b.r){b.x=W_-b.r;b.vx=-Math.abs(b.vx)*bn;hitW=1;}if(b.y<b.r){b.y=b.r;b.vy=Math.abs(b.vy)*bn;}
    if(pd&&b.vy>0&&b.y+b.r>=py&&b.y+b.r<=py+12+b.vy*h&&Math.abs(b.x-px)<=pw/2+b.r){b.y=py-b.r;b.vy=-Math.max(Math.abs(b.vy)*bn,200);b.vx+=(b.x-px)/(pw/2)*180;hitP=1;c.st.lx=b.x/W_;c.st.hits=(c.st.hits|0)+1;}
    if(b.y>H-b.r){if(fk){b.dead=1;}else{b.y=H-b.r;b.vy=-Math.abs(b.vy)*bn;if(Math.abs(b.vy)<30)b.vy=0;b.vx*=.995;}if(b.vy!==0||fk){hitF=1;c.st.lx=b.x/W_;}}}
   for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++){const a=B[i],b=B[j],dx=b.x-a.x,dy=b.y-a.y,d=Math.hypot(dx,dy),m=a.r+b.r;if(d>0&&d<m){const nx=dx/d,ny=dy/d,o=(m-d)/2;a.x-=nx*o;a.y-=ny*o;b.x+=nx*o;b.y+=ny*o;const rv=(b.vx-a.vx)*nx+(b.vy-a.vy)*ny;if(rv<0){const im=-(1+bn)*rv/2;a.vx-=im*nx;a.vy-=im*ny;b.vx+=im*nx;b.vy+=im*ny;}}}}
  c.st.b=B.filter(b=>!b.dead);if(hitP)c.fire('hitPaddle');if(hitF)c.fire('hitFloor');if(hitW)c.fire('hitWall');},
 val:{count:c=>(c.st.b||[]).length,lastX:c=>+(c.st.lx||0).toFixed(3),hits:c=>c.st.hits|0},
 ui:{make:id=>{const e=document.createElement('canvas');e.className='dv d-phys';e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run)return;ev.preventDefault();ev.stopPropagation();const b=e.getBoundingClientRect();bump();physAdd(r.c,(ev.clientX-b.left)/b.width*e.width,(ev.clientY-b.top)/b.height*e.height);});return e;},
  upd:(c,e,P)=>{place(c,e,P);const w=Math.max(60,c.get('w')|0),h=Math.max(60,c.get('h')|0);if(e.width!==w||e.height!==h){e.width=w;e.height=h;}const x=e.getContext('2d');x.clearRect(0,0,w,h);
   x.strokeStyle='rgba(120,200,220,.08)';x.lineWidth=1;for(let i=20;i<w;i+=20){x.beginPath();x.moveTo(i,0);x.lineTo(i,h);x.stroke();}for(let i=20;i<h;i+=20){x.beginPath();x.moveTo(0,i);x.lineTo(w,i);x.stroke();}
   for(const b of c.st.b||[]){x.fillStyle=b.c;x.shadowColor=b.c;x.shadowBlur=8;x.beginPath();x.arc(b.x,b.y,b.r,0,7);x.fill();}x.shadowBlur=0;
   if(c.get('paddle')){const pw=c.get('paddleW'),px=clamp(c.get('paddleX'),0,1)*w;x.fillStyle='#d6e4e8';x.fillRect(px-pw/2,h-14,pw,7);}}}});
function physAdd(c,x,y){const B=c.st.b||(c.st.b=[]);const r=clamp(c.get('size'),2,40);B.push({x:clamp(x,r,Math.max(r,c.get('w')-r)),y:clamp(y,r,c.get('h')-r),vx:(Math.random()-.5)*60,vy:0,r,c:co(c.get('color'),'color')});while(B.length>clamp(c.get('max')|0,1,300))B.shift();}
// conveyor
dv('CONVEY',{n:'Conveyor',w:300,ins:[...DEVC,...XY(20,20),['load','trig',undefined,{l:'Load crate',h:'Puts a crate on the start of the belt.'}],['itemColor','color','#ff9442',{l:'Crate colour'}],['itemValue','any',1,{l:'Crate value',h:'Data carried by the crate.'}],['speed','num',70,{l:'Speed (px/s)',h:'Negative runs it backwards.'}],['run','bool',true],['length','num',260],['gate','bool',false,{l:'Stop gate',h:'Raises a gate in the middle that holds things back.'}],VIS],
 outs:[['delivered','trig',undefined,{h:'Something rode off the end of the belt.'}],['dValue','any',undefined,{l:'Delivered value'}],['dColor','color',undefined,{l:'Delivered colour'}],['onBelt','num',undefined,{l:'On belt'}],['total','num',undefined,{l:'Delivered total'}],['atGate','bool',undefined,{l:'Something at gate'}]],
 desc:'A moving belt in the world. Anything that lands on it rides along, and falls off the far end. Load drops a crate on the start.',
 init:c=>{c.st.n=0;c.st.o=0;},
 on:{load:c=>{const B=c.B||WLD.rects.get(c.n.id);if(!B)return;const fwd=c.get('speed')>=0;const r=10;wSpawn(fwd?B.x+r+4:B.x+B.w-r-4,B.y+B.h-22-r-1,{r,kind:'crate',color:c.get('itemColor'),value:c.get('itemValue')});}},
 frame:(c,dt)=>{c.st.o=(c.st.o||0)+(c.get('run')?c.get('speed'):0)*dt/1000;},
 wb:(c,B,S)=>{S.push(wBox(c.n.id+':belt',B.x+B.w/2,B.y+B.h-14,B.w/2,8,0,{sv:c.get('run')?c.get('speed'):0,fr:.35,e:.05}));if(c.get('gate'))S.push(wBox(c.n.id+':gate',B.x+B.w/2,B.y+B.h-37,3,15,0,{e:.1}));},
 ws:c=>{const B=c.B,b=WLD.S.get(c.n.id+':belt'),g=WLD.S.get(c.n.id+':gate');c.st.ob=b?b.hits.size:0;c.st.ag=!!(g&&g.hits.size);if(b)for(const o of b.hits)o.belt=c.n.id;const fwd=c.get('speed')>=0;
  for(const o of WLD.objs)if(o.belt===c.n.id&&!o.dl&&(fwd?o.x>B.x+B.w:o.x<B.x)){o.dl=1;c.st.dv=o.value;c.st.dc=o.color;c.st.n=(c.st.n|0)+1;c.fire('delivered');}},
 val:{dValue:c=>c.st.dv??'',dColor:c=>c.st.dc||'#000000',onBelt:c=>c.st.ob|0,total:c=>c.st.n|0,atGate:c=>!!c.st.ag},
 ui:{make:()=>mkEl('d-conv','<div class="belt"></div><i class="gt"></i>'),upd:(c,e,P)=>{place(c,e,P);const L=Math.max(80,c.get('length'));sty(e,'width',L+'px');e.firstChild.style.backgroundPosition=`${(c.st.o||0)%24}px 0`;
  const gt=e.lastChild;gt.style.left=L/2+'px';gt.classList.toggle('up',!!c.get('gate'));}}});
// gears
dv('GEARS',{n:'Gear Train',w:260,ins:[...DEVC,...XY(20,20),['rpm','num',20,{l:'Input RPM'}],['ratio','num',2,{l:'Gear ratio',h:'How many times bigger the output gear is. 2 = half speed, double torque.'}],['color','color','#9aa7ad'],['size','num',50,{l:'Drive gear size'}],VIS],
 outs:[['outRpm','num',undefined,{l:'Output RPM'}],['angle','num',undefined,{l:'Output angle'}],['turn','trig',undefined,{l:'Output turned'}]],
 desc:'Two meshing gears. The drive gear spins at Input RPM; the output gear turns slower or faster depending on the ratio.',
 frame:(c,dt)=>{const r=Math.max(.1,c.get('ratio'));const a=(c.st.a||0)+c.get('rpm')*6*dt/1000;c.st.a=a;const b=-a/r;if(Math.floor(b/360)!==Math.floor((c.st.b||0)/360))c.fire('turn');c.st.b=b;},
 val:{outRpm:c=>+(-c.get('rpm')/Math.max(.1,c.get('ratio'))).toFixed(3),angle:c=>+((((c.st.b||0)%360)+360)%360).toFixed(2)},
 ui:{make:()=>mkEl('d-gears','<svg></svg>'),upd:(c,e,P)=>{place(c,e,P);const R=Math.max(.2,c.get('ratio')),col=c.get('color'),pt=20,n1=Math.max(6,Math.round(Math.max(16,c.get('size'))*Math.PI/pt)),n2=Math.max(6,Math.round(n1*R));const k=n1+'|'+n2+'|'+col;const s=e.firstChild;
  if(e._k!==k){e._k=k;const rp=n=>n*pt/(2*Math.PI),gear=(n,id)=>{const r=rp(n),ro=r+4.5,ri=r-4.5;let d='';const P_=(a,rr)=>`${(Math.cos(a)*rr).toFixed(2)},${(Math.sin(a)*rr).toFixed(2)}`;for(let i=0;i<n;i++){const A=f=>(i+f)/n*2*Math.PI;d+=(i?'L':'M')+P_(A(0),ri)+'L'+P_(A(.13),ro)+'L'+P_(A(.37),ro)+'L'+P_(A(.5),ri)+'L'+P_(A(.75),ri);}return`<g id="${id}"><path d="${d}Z" fill="${col}" stroke="#0b0f11" stroke-width="1.2" stroke-linejoin="round"/><circle r="${r*.32}" fill="#0b0f11"/><rect x="-1.5" y="${-r*.8}" width="3" height="${r*.45}" fill="#0b0f11"/></g>`;};
   const r1=rp(n1),r2=rp(n2),W_=2*r1+2*r2+20,H=2*Math.max(r1,r2)+16;s.setAttribute('width',W_);s.setAttribute('height',H);s.innerHTML=`<g transform="translate(${r1+8},${H/2})">${gear(n1,'g1')}</g><g transform="translate(${r1+8+r1+r2},${H/2})">${gear(n2,'g2')}</g>`;e._g=[s.querySelector('#g1'),s.querySelector('#g2')];e._r=n1/n2;}
  const a=(c.st.a||0)%(360*n2);e._g[0].setAttribute('transform',`rotate(${(a%360).toFixed(2)})`);e._g[1].setAttribute('transform',`rotate(${((-a*e._r+180)%360).toFixed(2)})`);}}});
dv('SEG7',{n:'7-Segment Display',w:190,ins:[...DEVC,...XY(20,20),['value','any',1234],['digits','num',4],['size','num',40,{l:'Digit height'}],['color','color','#ff4d3f'],['pad','bool',false,{l:'Leading zeros'}],VIS],outs:[],
 desc:'Shows numbers (and a few letters: A–F, H, L, O, P, U, -) on glowing segments.',
 ui:{make:()=>mkEl('d-seg'),upd:(c,e,P)=>{place(c,e,P);const n=clamp(c.get('digits')|0,1,16),h=c.get('size');let v=c.get('value');let t=typeof v==='number'?String(Math.round(v)):String(v).toUpperCase();
  if(c.get('pad')&&/^-?\d+$/.test(t))t=t.padStart(n,'0');t=t.slice(-n).padStart(n,' ');sty(e,'--sc',c.get('color'));sty(e,'--sh',h+'px');
  if(e._n!==n){e._n=n;e.innerHTML=rg(n).map(()=>`<div class="dg">${'abcdefg'.split('').map(s=>`<i class="s${s}"></i>`).join('')}</div>`).join('');}
  if(e._t!==t){e._t=t;[...t].forEach((ch,i)=>{const on=SEG[ch]??'';[...e.children[i].children].forEach(s=>s.classList.toggle('on',on.includes(s.className[1])));});}}}});

dv('LEVER',{n:'Lever',w:180,ins:[...DEVC,...XY(20,20),['label','text','POWER'],['color','color','#8fe35a'],['size','num',60],['set','trig'],['setTo','bool',true,{l:'Set to'}],VIS],cfg:[['initial','bool',false]],
 outs:[['on','bool'],['off','bool'],['turnedOn','trig',undefined,{l:'Turned on'}],['turnedOff','trig',undefined,{l:'Turned off'}]],desc:'A chunky lever on the display. Click it to throw it.',
 init:c=>{c.st.s=!!c.n.p.initial;},on:{set:c=>lvSet(c,!!c.get('setTo'))},val:{on:c=>!!c.st.s,off:c=>!c.st.s},
 ui:{make:id=>{const e=mkEl('d-lever','<div class="lv"><i></i></div><span></span>');e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run)return;ev.preventDefault();bump();lvSet(r.c,!r.st.s);});return e;},
  upd:(c,e,P)=>{place(c,e,P);const s=c.get('size');sty(e,'--lc',c.get('color'));sty(e.firstChild,'width',s*.6+'px');sty(e.firstChild,'height',s+'px');e.classList.toggle('on',!!c.st.s);txt(e.lastChild,c.get('label'));}}});
function lvSet(c,v){if(!!c.st.s===v)return;c.st.s=v;c.fire(v?'turnedOn':'turnedOff');}

dv('ARCADE',{n:'Arcade Button',w:180,ins:[...DEVC,...XY(20,20),['label','text','GO'],['color','color','#ff4d3f'],['size','num',64],['light','bool',false,{l:'Light up',h:'Makes the button glow, for example to show it can be pressed.'}],VIS],
 outs:[['pressed','trig'],['released','trig'],['held','bool'],['presses','num',undefined,{l:'Press count'}]],desc:'A big round button that sinks when you press it.',val:{held:c=>!!c.st.h,presses:c=>c.st.n|0},
 ui:{make:id=>{const e=mkEl('d-arc','<b></b>');e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run)return;ev.preventDefault();e.setPointerCapture?.(ev.pointerId);r.st.h=1;r.st.n=(r.st.n|0)+1;bump();fire(r,'pressed');});
   const up=()=>{const r=RT(id);if(!r||!r.st.h)return;r.st.h=0;bump();fire(r,'released');};e.addEventListener('pointerup',up);e.addEventListener('pointercancel',up);return e;},
  upd:(c,e,P)=>{place(c,e,P);const s=c.get('size');sty(e,'width',s+'px');sty(e,'height',s+'px');sty(e,'--ac',c.get('color'));e.classList.toggle('dn',!!c.st.h);e.classList.toggle('lit',!!c.get('light'));txt(e.firstChild,c.get('label'));}}});

dv('KEYPAD',{n:'Keypad',w:190,ins:[...DEVC,...XY(20,20),['clear','trig'],['maxLen','num',8,{l:'Max length'}],['color','color','#d6e4e8'],['keySize','num',40,{l:'Key size'}],VIS],
 outs:[['pressed','trig'],['key','text'],['digit','num'],['entry','text',undefined,{h:'Everything typed so far. * deletes one, # submits.'}],['entryNum','num',undefined,{l:'Entry as number'}],['submitted','trig']],
 desc:'A 12-key keypad. Digits build up Entry; * deletes, # fires Submitted.',on:{clear:c=>{c.st.e='';}},
 val:{key:c=>c.st.k||'',digit:c=>c.st.k&&/\d/.test(c.st.k)?+c.st.k:0,entry:c=>c.st.e||'',entryNum:c=>+(c.st.e||0)||0},
 ui:{make:id=>{const e=mkEl('d-pad','123456789*0#'.split('').map(k=>`<button data-k="${k}">${k}</button>`).join(''));e.addEventListener('pointerdown',ev=>{const b=ev.target.closest('button'),r=RT(id);if(!b||!r||!W.run)return;ev.preventDefault();
   const k=b.dataset.k;r.st.k=k;r.st.e=r.st.e||'';if(k==='*')r.st.e=r.st.e.slice(0,-1);else if(k!=='#'&&r.st.e.length<clamp(get(r,'maxLen')|0,1,64))r.st.e+=k;bump();fire(r,'pressed');if(k==='#')fire(r,'submitted');});return e;},
  upd:(c,e,P)=>{place(c,e,P);const s=c.get('keySize');sty(e,'--ks',s+'px');sty(e,'--kc',c.get('color'));}}});

dv('PIANO',{n:'Piano Keys',w:190,ins:[...DEVC,...XY(20,20),['octave','num',4],['keys','num',13,{l:'White + black keys'}],['keyW','num',26,{l:'Key width'}],VIS],
 outs:[['pressed','trig'],['released','trig'],['held','bool'],['freq','num',undefined,{l:'Pitch (Hz)'}],['note','text'],['index','num']],
 desc:'A playable keyboard. Wire Pitch into a Beeper\'s pitch and Pressed into its Play to make music.',val:{held:c=>!!c.st.h,freq:c=>+(440*Math.pow(2,((c.get('octave')+1)*12+(c.st.i|0)-69)/12)).toFixed(2),note:c=>NOTE_N[(c.st.i|0)%12]+((c.get('octave')|0)+Math.floor((c.st.i|0)/12)),index:c=>c.st.i|0},
 ui:{make:id=>{const e=mkEl('d-piano');e.addEventListener('pointerdown',ev=>{const b=ev.target.closest('[data-i]'),r=RT(id);if(!b||!r||!W.run)return;ev.preventDefault();e.setPointerCapture?.(ev.pointerId);r.st.i=+b.dataset.i;r.st.h=1;b.classList.add('dn');bump();fire(r,'pressed');});
   const up=()=>{const r=RT(id);e.querySelectorAll('.dn').forEach(x=>x.classList.remove('dn'));if(!r||!r.st.h)return;r.st.h=0;bump();fire(r,'released');};e.addEventListener('pointerup',up);e.addEventListener('pointercancel',up);return e;},
  upd:(c,e,P)=>{place(c,e,P);const n=clamp(c.get('keys')|0,1,49),w=c.get('keyW');sty(e,'--pw',w+'px');if(e._n!==n){e._n=n;let wi=0,h='';for(let i=0;i<n;i++){const blk=[1,3,6,8,10].includes(i%12);if(blk)h+=`<b data-i="${i}" style="left:calc(${wi} * var(--pw) - var(--pw) * .32)"></b>`;else{h+=`<i data-i="${i}" style="left:calc(${wi} * var(--pw))"></i>`;wi++;}}e.innerHTML=h;e._wi=wi;}sty(e,'width',`calc(${e._wi} * var(--pw))`);}}});

dv('DOOR',{n:'Sliding Door',w:180,ins:[...DEVC,...XY(20,20),['open','bool',false],['speed','num',1,{l:'Speed (per s)',h:'How much of the way it moves each second. 1 = one second to open.'}],['w','num',140],['h','num',90],['color','color','#ff9442'],['direction','text','left',opt('left','right','up','down')],VIS],
 outs:[['position','num',undefined,{h:'0 closed, 1 fully open.'}],['moving','bool'],['opened','trig'],['closed','trig']],desc:'A door (or piston) that slides open and shut. Wire Open to a lever, button or sensor.',
 frame:(c,dt)=>{const tgt=c.get('open')?1:0,p=c.st.p||0;if(p===tgt){c.st.m=0;return;}const step=Math.max(0,c.get('speed'))*dt/1000;let np=p<tgt?Math.min(tgt,p+step):Math.max(tgt,p-step);c.st.p=np;c.st.m=1;if(np===1)c.fire('opened');if(np===0)c.fire('closed');},
 val:{position:c=>Math.round((c.st.p||0)*1000)/1000,moving:c=>!!c.st.m},
 ui:{make:()=>mkEl('d-door','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',Math.max(10,c.get('w'))+'px');sty(e,'height',Math.max(10,c.get('h'))+'px');const d=c.get('direction'),p=c.st.p||0;sty(e,'--dc',c.get('color'));const off=(d==='left'||d==='up'?-1:1)*p*100;e.firstChild.style.transform=d==='left'||d==='right'?`translateX(${off}%)`:`translateY(${off}%)`;}}});

dv('SCOPE',{n:'Oscilloscope',w:180,ins:[...DEVC,...XY(20,20),['value','num',0],['value2','num',0,{l:'Value 2'}],['min','num',0],['max','num',100],['w','num',220],['h','num',100],['color','color','#8fe35a'],['color2','color','#ff6fb5',{l:'Colour 2'}],['rate','num',30,{l:'Samples/s'}],['trace2','bool',false,{l:'Show value 2'}],VIS],outs:[],
 desc:'Draws one or two values over time, like a heart monitor for your machine.',
 frame:(c,dt)=>{c.st.acc=(c.st.acc||0)+dt;const per=1000/clamp(c.get('rate'),1,120);if(!c.st.a){c.st.a=[];c.st.b=[];}while(c.st.acc>=per){c.st.acc-=per;c.st.a.push(c.get('value'));c.st.b.push(c.get('value2'));if(c.st.a.length>400){c.st.a.shift();c.st.b.shift();}c.st.dirty=1;}},
 ui:{make:()=>{const e=document.createElement('canvas');e.className='dv d-scope';return e;},upd:(c,e,P)=>{place(c,e,P);const w=Math.max(40,c.get('w')|0),h=Math.max(30,c.get('h')|0);if(e.width!==w||e.height!==h){e.width=w;e.height=h;c.st.dirty=1;}if(!c.st.dirty)return;c.st.dirty=0;
  const x=e.getContext('2d');x.fillStyle='#050809';x.fillRect(0,0,w,h);x.strokeStyle='#1a2a24';x.lineWidth=1;for(let i=1;i<4;i++){x.beginPath();x.moveTo(0,h*i/4);x.lineTo(w,h*i/4);x.stroke();}
  const mn=c.get('min'),mx=c.get('max'),Y=v=>h-2-(clamp((v-mn)/((mx-mn)||1),0,1))*(h-4);
  const tr=(arr,col)=>{if(!arr||arr.length<2)return;const n=Math.min(arr.length,w/2|0),st=arr.length-n;x.strokeStyle=col;x.lineWidth=2;x.shadowColor=col;x.shadowBlur=6;x.beginPath();for(let i=0;i<n;i++){const px=i*(w/(n-1||1)),py=Y(arr[st+i]);i?x.lineTo(px,py):x.moveTo(px,py);}x.stroke();x.shadowBlur=0;};
  tr(c.st.a,c.get('color'));if(c.get('trace2'))tr(c.st.b,c.get('color2'));}}});

// ================= v6.2: CONTROL NODES =================
// ---- Number Pad: a calculator-style 0-9 pad
function npPress(r,k){const st=r.st;st.e=st.e||'';st.k=k;const max=clamp(get(r,'maxLen')|0,1,32);
 const one=get(r,'single');if(/^\d$/.test(k)&&one){st.v=+k;st.e=k;st.done=0;}
 else if(k==='.'&&one){}
 else if(/^\d$/.test(k)){st.v=+k;if(st.done){st.e='';st.done=0;}if(st.e.replace('.','').replace('-','').length<max)st.e+=k;}
 else if(k==='.'){if(st.done){st.e='';st.done=0;}if(!st.e.includes('.'))st.e+=st.e?'.':'0.';}
 else if(k==='back'){st.e=st.e.slice(0,-1);st.done=0;}
 else if(k==='clear'){st.e='';st.done=0;bump();fire(r,'cleared');}
 else if(k==='enter'){st.done=get(r,'clearOnEnter')?1:0;st.sb=st.e;}
 st.flash=performance.now();st.fk=k;bump();fire(r,'pressed');if(/^\d$/.test(k))fire(r,'digit');if(k==='enter')fire(r,'entered');}
const NPKEYS=[['7','7'],['8','8'],['9','9'],['back','⌫'],['4','4'],['5','5'],['6','6'],['clear','C'],['1','1'],['2','2'],['3','3'],['enter','↵'],['0','0'],['.','.']];
dv('NUMPAD',{n:'Number Pad',w:200,ins:[['clear','trig'],['single','bool',true,{l:'One digit at a time',h:'On: each key replaces the number on the screen, so pressing 1 then 2 shows 2. Off: digits build up a longer number, like a calculator.'}],['maxLen','num',8,{l:'Max digits'}],['decimal','bool',true,{l:'Decimal key'}],['screen','bool',true,{l:'Show screen',h:'A small readout above the keys that shows what has been typed.'}],['clearOnEnter','bool',true,{l:'Clear after Enter',h:'The next digit after Enter starts a fresh number.'}],['keyboard','bool',true,{l:'Keyboard keys',h:'While the machine runs, the number keys on your keyboard press this pad too.'}],['color','color','#ff9442',{l:'Accent'}],['keySize','num',42,{l:'Key size'}]],
 outs:[['pressed','trig',undefined,{l:'Any key',h:'Fires for every key, including ⌫, C and Enter.'}],['digit','trig',undefined,{l:'Digit key',h:'Fires only when 0 to 9 is pressed.'}],['value','num',undefined,{l:'Value pressed',h:'The digit that was pressed last, 0 to 9.'}],['key','text',undefined,{l:'Key name',h:'0-9, ".", "back", "clear" or "enter".'}],['entry','text',undefined,{h:'Everything typed so far.'}],['number','num',undefined,{l:'Entry as number'}],['entered','trig',undefined,{l:'Enter',h:'Fires when ↵ is pressed.'}],['submitted','num',undefined,{l:'Last entered',h:'The number that was on the pad when Enter was last pressed.'}],['cleared','trig']],
 desc:'A number pad like the one on a keyboard or calculator. Each key fires Any key and sets Value pressed to that digit. By default each key replaces the number on the screen (one digit at a time); turn off One digit at a time to build longer numbers like a calculator. ⌫ deletes, C clears, ↵ fires Enter. Click it on the board while the machine runs, or use your keyboard\'s number keys.',
 on:{clear:c=>{c.st.e='';c.st.done=0;}},
 val:{value:c=>c.st.v|0,key:c=>c.st.k||'',entry:c=>c.st.e||'',number:c=>+(c.st.e||0)||0,submitted:c=>+(c.st.sb||0)||0},
 ui:{make:id=>{const e=mkEl('d-np','<div class="np-s"><span></span></div><div class="np-k">'+NPKEYS.map(([k,t])=>`<button data-k="${k}" class="k${k==='enter'?' ent':k==='0'?' zero':k==='back'||k==='clear'?' fn':''}">${t}</button>`).join('')+'</div>');
   e.addEventListener('pointerdown',ev=>{const b=ev.target.closest('button'),r=RT(id);if(!b||!r||!W.run)return;ev.preventDefault();ev.stopPropagation();npPress(r,b.dataset.k);});return e;},
  upd:(c,e,P)=>{place(c,e,P);sty(e,'--ks',Math.max(24,c.get('keySize'))+'px');sty(e,'--na',c.get('color'));e.classList.toggle('nodec',!c.get('decimal')||!!c.get('single'));sty(e.firstChild,'display',c.get('screen')?'':'none');
   txt(e.firstChild.firstChild,c.st.e||(c.st.done&&c.st.sb)||'0');const fl=performance.now()-(c.st.flash||0)<140?c.st.fk:'';if(e._fk!==fl){e._fk=fl;e.querySelectorAll('button').forEach(b=>b.classList.toggle('dn',b.dataset.k===fl));}}}});
window.addEventListener('keydown',e=>{if(!W.run||!root||e.ctrlKey||e.metaKey||e.altKey)return;if(e.target.closest&&e.target.closest('input,textarea,select'))return;
 let k=null;if(/^(Digit|Numpad)\d$/.test(e.code))k=e.code.slice(-1);else if(e.code==='NumpadDecimal'||e.key==='.')k='.';else if(e.code==='NumpadEnter')k='enter';
 if(k===null)return;root.each(r=>{if(r.d.id==='NUMPAD'&&get(r,'keyboard')&&!(k==='.'&&!get(r,'decimal')))npPress(r,k);});});

// ---- Wave Monitor: a green-phosphor CRT oscilloscope that can also generate waves
const CRTW={sine:p=>Math.sin(p*2*Math.PI),square:p=>(p%1+1)%1<.5?1:-1,triangle:p=>1-4*Math.abs((((p+.25)%1)+1)%1-.5),saw:p=>2*(((p%1)+1)%1)-1,
 noise:()=>Math.random()*2-1,heartbeat:p=>{const t=((p%1)+1)%1;const g=(m,s,a)=>a*Math.exp(-((t-m)*(t-m))/(2*s*s));return g(.2,.025,.15)-g(.36,.01,.2)+g(.4,.012,1)-g(.44,.012,.35)+g(.65,.04,.3);}};
dv('CRT',{n:'Wave Monitor',w:230,ins:[['source','text','sine',opt('signal','sine','square','triangle','saw','noise','heartbeat'),{h:'signal draws whatever number is wired into Signal. The others make their own wave, so the monitor is also a wave generator.'}],
  ['signal','num',0,{h:'The number to draw when Source is signal.'}],['freq','num',1,{l:'Wave speed (Hz)',h:'Cycles per second for the built-in waves.'}],['amp','num',1,{l:'Wave size',h:'How tall the built-in wave is (1 fills the screen).'}],
  ['min','num',-1,{l:'Signal min',h:'Signal values at Min sit on the bottom line.'}],['max','num',1,{l:'Signal max'}],['sweep','num',2,{l:'Sweep (s)',h:'Seconds for the beam to cross the screen.'}],
  ['w','num',240],['h','num',140],['color','color','#39ff6a',{l:'Phosphor'}],['grid','bool',true],['label','text','CH1'],['frozen','bool',false,{l:'Freeze'}]],
 outs:[['value','num',undefined,{l:'Wave value',h:'The value at the beam right now (the built-in wave, or Signal).'}],['peak','num',undefined,{h:'The highest value on screen.'}],['low','num',undefined,{h:'The lowest value on screen.'}],['cycle','trig',undefined,{l:'Each sweep',h:'Fires each time the beam wraps back to the left.'}]],
 desc:'An old-school green oscilloscope screen. It draws a glowing trace that sweeps left to right. Set Source to a built-in wave (sine, square, saw, heartbeat…) to use it as a wave generator, and wire Wave value onward. Or set Source to signal and wire any number in to watch it move.',
 init:c=>{c.st.t=0;c.st.hx=0;c.st.buf=[];},
 frame:(c,dt)=>{if(c.get('frozen'))return;const w=clamp(c.get('w')|0,40,1200),sw=Math.max(.1,c.get('sweep'));const st=c.st;if(!st.buf||st.buf.length!==w){st.buf=new Array(w).fill(null);st.hx=0;}
  const src=c.get('source'),f=CRTW[src],fr=c.get('freq'),amp=c.get('amp'),mn=c.get('min'),mx=c.get('max');const colMs=sw*1000/w;st.acc=(st.acc||0)+dt;let n=0;
  while(st.acc>=colMs&&n<w){st.acc-=colMs;n++;st.t+=colMs/1000;let v,y;if(f){v=amp*f(st.t*fr);y=.5+v/2*.9;}else{v=c.get('signal');y=(v-mn)/((mx-mn)||1);}st.cur=v;st.buf[st.hx|0]=clamp(y,-.05,1.05);st.vals=st.vals||new Array(w).fill(null);if(st.vals.length!==w)st.vals=new Array(w).fill(null);st.vals[st.hx|0]=v;st.hx=(st.hx+1)%w;if(st.hx===0)c.fire('cycle');}
  if(n)st.dirty=1;},
 val:{value:c=>c.st.cur??0,peak:c=>{const a=(c.st.vals||[]).filter(x=>x!=null);return a.length?Math.max(...a):0;},low:c=>{const a=(c.st.vals||[]).filter(x=>x!=null);return a.length?Math.min(...a):0;}},
 ui:{make:()=>mkEl('d-crt','<canvas></canvas><span></span>'),upd:(c,e,P)=>{place(c,e,P);const cv=e.firstChild,w=clamp(c.get('w')|0,40,1200),h=clamp(c.get('h')|0,30,900),col=c.get('color');sty(e,'--pc',col);txt(e.lastChild,c.get('label'));
  if(cv.width!==w||cv.height!==h){cv.width=w;cv.height=h;c.st.dirty=1;}if(!c.st.dirty&&e._g===c.get('grid'))return;c.st.dirty=0;e._g=c.get('grid');
  const x=cv.getContext('2d');x.fillStyle='#020a04';x.fillRect(0,0,w,h);
  if(c.get('grid')){x.strokeStyle=col;x.globalAlpha=.13;x.lineWidth=1;for(let i=1;i<10;i++){const gx=Math.round(w*i/10)+.5;x.beginPath();x.moveTo(gx,0);x.lineTo(gx,h);x.stroke();}for(let i=1;i<8;i++){const gy=Math.round(h*i/8)+.5;x.beginPath();x.moveTo(0,gy);x.lineTo(w,gy);x.stroke();}
   x.globalAlpha=.3;x.beginPath();x.moveTo(0,Math.round(h/2)+.5);x.lineTo(w,Math.round(h/2)+.5);x.moveTo(Math.round(w/2)+.5,0);x.lineTo(Math.round(w/2)+.5,h);x.stroke();
   for(let i=0;i<50;i++){const tx=Math.round(w*i/50)+.5;x.beginPath();x.moveTo(tx,h/2-3);x.lineTo(tx,h/2+3);x.stroke();}x.globalAlpha=1;}
  const b=c.st.buf||[],hx=c.st.hx|0,Y=y=>h-2-y*(h-4),gap=Math.max(6,w/24|0);
  x.lineJoin='round';x.lineCap='round';
  for(const pass of[[6,.18],[3,.45],[1.4,1]]){x.lineWidth=pass[0];x.strokeStyle=col;x.globalAlpha=pass[1];x.shadowColor=col;x.shadowBlur=pass[0]>3?12:4;x.beginPath();let pen=0;
   for(let i=0;i<b.length;i++){const age=(hx-1-i+b.length)%b.length;if(age>b.length-gap||b[i]==null){pen=0;continue;}const py=Y(b[i]);if(!pen){x.moveTo(i,py);pen=1;}else x.lineTo(i,py);}x.stroke();}
  x.shadowBlur=0;x.globalAlpha=1;const lx=(hx-1+b.length)%b.length;if(b[lx]!=null){x.fillStyle='#eaffef';x.shadowColor=col;x.shadowBlur=14;x.beginPath();x.arc(lx,Y(b[lx]),2.6,0,7);x.fill();x.shadowBlur=0;}}}});

// ---- Data Display: an in-board readout of whatever is wired into it
const ddN=n=>clamp((n.p.rows??4)|0,1,8);
function ddFmt(v,dp){if(v===undefined||v===null)return{h:'<i class="dd-nil">—</i>',t:''};
 if(typeof v==='boolean')return{h:`<b class="dd-b ${v?'on':''}">${v?'● ON':'○ OFF'}</b>`};
 if(typeof v==='number'){const s=dp>=0?v.toFixed(Math.min(8,dp|0)):fmtN(v);return{h:esc(s),num:v};}
 if(typeof v==='string'&&/^#[0-9a-f]{6}$/i.test(v.trim()))return{h:`<i class="dd-sw" style="background:${esc(v.trim())}"></i>${esc(v.trim())}`};
 if(typeof v==='object')return{h:esc(JSON.stringify(v))};
 return{h:esc(String(v))||'<i class="dd-nil">empty</i>'};}
dv('DATAVIEW',{n:'Data Display',w:220,ins:[['title','text','Data']],cfg:[['rows','num',4,{l:'Inputs',h:'How many data inputs it has (1 to 8). Each one is a line on the screen.'}],['labels','text','',{h:'Optional names for the lines, separated by commas. Leave empty to show just the values.'}],['width','num',320],['height','num',180],['fontSize','num',15,{l:'Text size'}],['textColor','color','#e6e0d4',{l:'Text colour'}],['bg','color','#0c0c0b',{l:'Screen colour'}],['decimals','num',-1,{h:'Decimal places for numbers. -1 shows them as they are.'}]],
 io:n=>{const N=ddN(n),L=String(n.p.labels??'').split(',').map(s=>s.trim());return{ins:norm([['title','text','Data'],...rg(N).map(i=>['v'+(i+1),'any',undefined,{l:L[i]||'Data '+(i+1),h:'Wire anything here: a number, text, on/off, a colour or a list. It appears as a line on the screen.'}])])};},
 desc:'A small display window that sits on the board, separate from the Display tab. Its black screen reads out whatever is wired into it, one line per input, and stays completely empty until data arrives. Size, colours and line names are in Settings.',
 ui:{make:()=>mkEl('d-dd','<div class="dd-h"><span></span></div><div class="dd-s"></div>'),upd:(c,e,P)=>{place(c,e,P);const n=c.n,N=ddN(n),L=String(n.p.labels??'').split(',').map(s=>s.trim());
  sty(e,'width',Math.max(120,n.p.width??320)+'px');const sc=e.lastChild;sty(sc,'height',Math.max(40,n.p.height??180)+'px');sty(sc,'fontSize',Math.max(8,n.p.fontSize??15)+'px');sty(sc,'color',co(n.p.textColor??'#e6e0d4','color'));sty(sc,'background',co(n.p.bg??'#0c0c0b','color'));
  txt(e.firstChild.firstChild,c.get('title')||'Data');let h='';
  for(let i=0;i<N;i++){const v=c.get('v'+(i+1));if(v===undefined||v===null||v==='')continue;const f=ddFmt(v,n.p.decimals??-1);h+=`<div class="dd-l">${L[i]?`<span>${esc(L[i])}</span>`:''}<em>${f.h}</em></div>`;}
  if(sc._h!==h){sc._h=h;sc.innerHTML=h;}}}});
// ---- Slider (fader) on the board
const fdT=c=>{const mn=c.get('min'),mx=c.get('max');return mx===mn?0:clamp(((c.st.v??mn)-mn)/(mx-mn),0,1);};
function fdSet(c,v){const mn=Math.min(c.get('min'),c.get('max')),mx=Math.max(c.get('min'),c.get('max')),sp=c.get('step');v=clamp(v,mn,mx);if(sp>0)v=Math.round((v-mn)/sp)*sp+mn;v=+v.toFixed(6);if(v!==c.st.v){c.st.v=v;bump();c.fire('changed');}}
dv('FADER',{n:'Slider',w:190,ins:[['min','num',0],['max','num',100],['step','num',1],['length','num',160],['vertical','bool',false],['color','color','#3d9bff'],['label','text','LEVEL'],['set','trig'],['setTo','num',50,{l:'Set to'}]],cfg:[['initial','num',50]],
 outs:[['value','num'],['amount','num',undefined,{h:'Where the handle is, from 0 to 1.'}],['changed','trig']],desc:'A slider you drag on the board while the machine runs. Value goes from Min to Max in steps of Step.',
 init:c=>{c.st.v=c.n.p.initial??50;},on:{set:c=>fdSet(c,c.get('setTo'))},val:{value:c=>c.st.v??0,amount:c=>fdT(c)},
 ui:{make:id=>{const e=mkEl('d-fd','<div class="fd-tr"><i></i><b></b></div><span></span>');dragVal(e.firstChild,id,(r,ev,ph)=>{if(ph==='up')return;const k=e.firstChild.getBoundingClientRect(),vert=get(r,'vertical');const t=vert?1-(ev.clientY-k.top)/k.height:(ev.clientX-k.left)/k.width;fdSet(r.c,get(r,'min')+clamp(t,0,1)*(get(r,'max')-get(r,'min')));});return e;},
  upd:(c,e,P)=>{place(c,e,P);const v=!!c.get('vertical'),L=Math.max(40,c.get('length'));e.classList.toggle('vert',v);sty(e.firstChild,v?'height':'width',L+'px');sty(e.firstChild,v?'width':'height','');sty(e,'--fc',c.get('color'));sty(e,'--ft',fdT(c));txt(e.lastChild,c.get('label')+' '+fmtN(c.st.v??0));}}});

// ---- Text Box on the board
dv('TEXTIN',{n:'Text Box',w:200,ins:[['placeholder','text','Type here…'],['width','num',200],['clear','trig'],['set','trig'],['setTo','text','',{l:'Set to'}],['submitClears','bool',false,{l:'Clear on Enter'}]],
 outs:[['text','text'],['number','num',undefined,{l:'As number'}],['changed','trig'],['submitted','trig',undefined,{l:'Enter',h:'Fires when Enter is pressed in the box.'}],['sent','text',undefined,{l:'Last sent',h:'What was in the box when Enter was last pressed.'}]],
 desc:'A text field right on the board. Type into it while the machine runs; Enter fires Enter and stores Last sent.',
 on:{clear:c=>{c.st.t='';c.st.sync=1;},set:c=>{c.st.t=c.get('setTo');c.st.sync=1;bump();c.fire('changed');}},val:{text:c=>c.st.t||'',number:c=>+(c.st.t||0)||0,sent:c=>c.st.s||''},
 ui:{make:id=>{const e=mkEl('d-ti','<input type="text" spellcheck="false">');const i=e.firstChild;i.addEventListener('pointerdown',ev=>ev.stopPropagation());
   i.addEventListener('input',()=>{const r=RT(id);if(!r)return;r.st.t=i.value;bump();fire(r,'changed');});
   i.addEventListener('keydown',ev=>{ev.stopPropagation();if(ev.key==='Enter'){const r=RT(id);if(!r)return;r.st.s=i.value;bump();fire(r,'submitted');if(get(r,'submitClears')){i.value='';r.st.t='';fire(r,'changed');}}});return e;},
  upd:(c,e,P)=>{place(c,e,P);const i=e.firstChild;sty(i,'width',Math.max(60,c.get('width'))+'px');if(i.placeholder!==c.get('placeholder'))i.placeholder=c.get('placeholder');i.disabled=!W.run;if(c.st.sync||(i.ownerDocument.activeElement!==i&&i.value!==(c.st.t||''))){c.st.sync=0;i.value=c.st.t||'';}}}});

// ---- Selector switch: pick one of several positions
const selL=c=>String(c.get('labels')||'').split(',').map(s=>s.trim()).filter(Boolean).slice(0,12);
function selSet(c,i){const L=selL(c);if(!L.length)return;i=((i%L.length)+L.length)%L.length;if(i!==(c.st.i|0)){c.st.i=i;bump();c.fire('changed');}}
dv('SELECT',{n:'Selector Switch',w:200,ins:[['labels','text','OFF, LOW, MED, HIGH',{h:'The positions, separated by commas.'}],['color','color','#ffd84a'],['next','trig'],['prev','trig'],['set','trig'],['setTo','num',0,{l:'Set to',h:'Position number, starting at 0.'}]],cfg:[['initial','num',0]],
 outs:[['index','num',undefined,{l:'Position',h:'0 for the first position, 1 for the next…'}],['label','text',undefined,{l:'Position name'}],['changed','trig']],
 desc:'A row of buttons where exactly one is lit, like a fan speed switch. Click a position on the board, or drive it with Next, Previous and Set.',
 init:c=>{c.st.i=c.n.p.initial|0;},on:{next:c=>selSet(c,(c.st.i|0)+1),prev:c=>selSet(c,(c.st.i|0)-1),set:c=>selSet(c,c.get('setTo')|0)},
 val:{index:c=>c.st.i|0,label:c=>selL(c)[c.st.i|0]||''},
 ui:{make:id=>{const e=mkEl('d-sel');e.addEventListener('pointerdown',ev=>{const b=ev.target.closest('button'),r=RT(id);if(!b||!r||!W.run)return;ev.preventDefault();ev.stopPropagation();selSet(r.c,+b.dataset.i);});return e;},
  upd:(c,e,P)=>{place(c,e,P);sty(e,'--sc',c.get('color'));const L=selL(c),k=L.join('\u0001');if(e._k!==k){e._k=k;e.innerHTML=L.map((l,i)=>`<button data-i="${i}">${esc(l)}</button>`).join('');}const i=c.st.i|0;if(e._i!==i){e._i=i;[...e.children].forEach((b,j)=>b.classList.toggle('on',j===i));}}}});

// ---- Wireless: every node has a unique Wireless ID (shown at the top of its properties). Transmitters, Receivers,
// the Property Editor and the Property Reader find other nodes by that ID (or by the name typed above it).
function sfId(n){return n.wid&&String(n.wid).trim()?String(n.wid).trim():sfIdDef(n);}
function sfIdDef(n){return(String(n.type).replace(/[^A-Za-z0-9]/g,'').slice(0,8)+'-'+String(n.id).replace(/[^A-Za-z0-9]/g,'').slice(0,4)).toUpperCase();}
const idList=s=>String(s??'').split(',').map(x=>x.trim().toLowerCase()).filter(Boolean);
const idMatch=(r,list)=>{const a=(r.n.label||'').trim().toLowerCase(),b=sfId(r.n).toLowerCase();return list.some(x=>x===b||(a&&x===a));};
function findTargets(name,self){const nm=idList(name),out=[];if(!nm.length||!root)return out;root.each(r=>{if(self&&r===self)return;if(idMatch(r,nm))out.push(r);});return out;}
const pNorm=s=>String(s??'').trim().toLowerCase().replace(/[\s_]+/g,' ');
// a node's stored state (count, temperature, ...) is editable too, as "state:Name"
const stOf=(r,p)=>{const m=/^state:(.+)$/i.exec(String(p??'').trim());if(!m)return null;return(STORE[r.d.id]||[]).find(x=>pNorm(x[0])===pNorm(m[1]))||null;};
function propIn(r,p){p=pNorm(p);if(!p)return null;const a=r.io.ins;return a.find(s=>s.k.toLowerCase()===p)||a.find(s=>pNorm(lbl(s))===p)||null;}
function propOut(r,p){p=pNorm(p);if(!p)return null;const a=r.io.outs;return a.find(s=>s.k.toLowerCase()===p)||a.find(s=>pNorm(lbl(s))===p)||null;}
const PQ=new Set();setInterval(()=>{if(!PQ.size)return;for(const id of PQ){const n=byId(id);if(n)rerenderNode(n);}PQ.clear();renderWires();save();},400);
const pMode=(m,cur,v,t)=>{switch(m){case'add':return co(cur,'num')+co(v,'num');case'subtract':return co(cur,'num')-co(v,'num');case'toggle':return!co(cur,'bool');case'append':return co(cur,'text')+co(v,'text');default:return v;}};
function propWrite(c,live,val){const v=val!==undefined?val:c.get('value'),mode=c.get('mode'),persist=c.get('persist');let n=0;
 for(const r of findTargets(c.get('target'),c.r)){const st=stOf(r,c.get('prop'));
  if(st){if(st[3]){n++;st[3](r.c,co(pMode(mode,st[2](r.c),v),st[1]));}continue;}
  const s=propIn(r,c.get('prop'));if(!s)continue;n++;
  if(s.t==='trig'){if(!live){bump();const h=r.d.on[s.k];if(h)try{h(r.c);}catch(e){}}continue;}
  let x=co(pMode(mode,get(r,s.k),v),s.t);(r.st.__ov||(r.st.__ov={}))[s.k]=x;if(persist&&s.t!=='ui'){r.n.p=r.n.p||{};if(r.n.p[s.k]!==x){r.n.p[s.k]=x;PQ.add(r.n.id);}}}
 bump();return n;}
// what kind of value something is, to check it fits the chosen property
const vKind=v=>typeof v==='boolean'?'bool':typeof v==='number'?'num':typeof v==='string'?(/^#[0-9a-f]{6}$/i.test(v)?'color':'text'):v==null?'none':'other';
function propFits(c,v){for(const r of findTargets(c.get('target'),c.r)){const st=stOf(r,c.get('prop'));const s=st?{t:st[1],o:{}}:propIn(r,c.get('prop'));if(!s)continue;
  const k=vKind(v);if(k==='none')return'nothing arrived';if(s.t==='trig'||s.t==='any')return'';
  if(s.o&&s.o.s)return s.o.s.map(String).includes(String(v))?'':`must be one of: ${s.o.s.join(', ')}`;
  if(s.t==='bool')return k==='bool'?'':'needs on/off';if(s.t==='num')return k==='num'?'':'needs a number';if(s.t==='color')return k==='color'?'':'needs a colour like #ff8800';
  if(s.t==='text')return k==='text'||k==='num'||k==='color'?'':'needs text';return'';}return'no property picked';}
def('PROPSET',{n:'Property Editor',cat:'data',w:220,ins:[['write','trig',undefined,{l:'Apply',h:'Fire this to make the change.'}],
  ['data','any',undefined,{l:'Send value',h:'Wire data in here and it is applied straight away, every time it changes, as long as it is the right type for the chosen property (on/off, number, colour or text). No Apply needed.'}],
  ['target','text','',{l:'Node to change',pick:'node',h:'Pick the node from the list. It is stored as that node\'s Wireless ID.'}],
  ['prop','text','',{l:'Property',pick:'prop',h:'Pick which property of that node to change. The list shows every property it has, with its type and current value.'}],
  ['value','any','',{l:'New value',pick:'val',h:'What the property becomes. The box matches the property: on/off, a number, a colour, a choice or text. You can also wire a value in.'}],
  ['liveIn','bool',false,{l:'Live input',h:'On: whatever arrives at New value (a wire, or what you type) is sent straight away, every time it changes. No Apply needed. It still has to be the right type for the property.'}],
  ['mode','text','set',{s:['set','add','subtract','toggle','append'],l:'How',pick:'mode',h:'set: replace it. add / subtract: change a number by New value. toggle: flip on/off. append: add text to the end.'}],
  ['live','bool',false,{l:'Keep applying',h:'On: applies every frame, so the property follows New value live.'}],['persist','bool',false,{l:'Save into project',h:'Off: the change lasts until the machine is reset. On: it is saved as if you had typed it in.'}],
  ['release','trig',undefined,{l:'Give back',h:'Hands the property back to its own wire or setting.'}]],
 outs:[['done','trig',undefined,{l:'Applied'}],['found','num',undefined,{l:'Nodes found',h:'How many nodes match Node to change.'}],['ok','bool',undefined,{l:'Property found',h:'On when the node has that property.'}],
  ['wrong','trig',undefined,{l:'Wrong type',h:'Fires when Send value gets data of the wrong type. Problem says why.'}],['why','text',undefined,{l:'Problem'}]],
 desc:'Changes a property of another node with no wire. Pick the Node to change and its Property. Then either wire data into Send value (it is applied as soon as it arrives, if it is the right type), or set New value and fire Apply. Trigger properties (like Clear) are fired instead of set.',
 on:{write:c=>{propWrite(c,0);c.fire('done');},release:c=>{for(const r of findTargets(c.get('target'),c.r)){const s=propIn(r,c.get('prop'));if(s&&r.st.__ov)delete r.st.__ov[s.k];}bump();}},
 frame:c=>{if(c.get('live'))propWrite(c,1);
  if(c.get('liveIn')){const v=c.get('value'),k=JSON.stringify(v===undefined?null:v);if(k!==c.st.lk&&v!==undefined&&v!==''){const why=propFits(c,v);c.st.why=why;if(why)c.fire('wrong');else{propWrite(c,0,v);c.fire('done');}}c.st.lk=k;}else c.st.lk=undefined;
  if(c.r.iw&&c.r.iw.data){const v=c.get('data'),k=JSON.stringify(v===undefined?null:v);if(c.st.dk!==undefined&&k!==c.st.dk&&v!==undefined){const why=propFits(c,v);c.st.why=why;if(why)c.fire('wrong');else{propWrite(c,0,v);c.fire('done');}}c.st.dk=k;}},
 val:{why:c=>c.st.why||'',found:c=>findTargets(c.get('target'),c.r).length,ok:c=>findTargets(c.get('target'),c.r).some(r=>!!(propIn(r,c.get('prop'))||stOf(r,c.get('prop'))))}});
def('PROPGET',{n:'Property Reader',cat:'data',w:220,ins:[['target','text','',{l:'Node to read',pick:'node',h:'Pick the node from the list.'}],['prop','text','',{l:'Property',pick:'propall',h:'Any setting, input, output or stored state of that node.'}]],
 outs:[['value','any'],['found','bool',undefined,{l:'Found it'}],['changed','trig']],
 desc:'Reads any property of another node with no wire: pick the node, then pick the property. Value always holds its current value.',
 frame:c=>{const v=pull(c.r,'value'),k=typeof v==='object'?JSON.stringify(v):v;if(c.st.__init&&k!==c.st.pk)c.fire('changed');c.st.pk=k;c.st.__init=1;},
 val:{value:c=>{for(const r of findTargets(c.get('target'),c.r)){const st=stOf(r,c.get('prop'));if(st)return st[2](r.c);const si=propIn(r,c.get('prop'));if(si)return get(r,si.k);const so=propOut(r,c.get('prop'));if(so&&so.t!=='trig')return pull(r,so.k);}return undefined;},
  found:c=>findTargets(c.get('target'),c.r).some(r=>propIn(r,c.get('prop'))||propOut(r,c.get('prop'))||stOf(r,c.get('prop')))}});

// ---- Transmitter and Receiver, linked by Wireless ID
// A Receiver hears a Transmitter when the Transmitter's "Send to" names it, when its own "Listen to" names the
// Transmitter, or (the old way, still supported) when both have the same Channel.
function rxHears(tx,rx){const to=idList(get(tx,'to')),fr=idList(get(rx,'from'));if(to.length&&idMatch(rx,to))return true;if(fr.length&&idMatch(tx,fr))return true;
 const a=String(get(tx,'channel')??'').trim(),b=String(get(rx,'channel')??'').trim();return!!a&&a===b;}
function radioLive(rx){let v,f=0;root&&root.each(r=>{if(!f&&r.d.id==='RADIOTX'&&get(r,'live')&&rxHears(r,rx)){v=get(r,'value');f=1;}});return f?{v}:null;}
def('RADIOTX',{n:'Transmitter',cat:'data',w:200,ins:[['send','trig'],['to','text','',{l:'Send to',pick:'rx',h:'Pick the Receiver to send to. It is stored as that Receiver\'s Wireless ID. To reach several Receivers at once, give them all the same Channel instead.'}],['value','any',1],['live','bool',false,{l:'Live',h:'Receivers always see the current value, without waiting for Send.'}],
  ['channel','text','',{l:'Channel (optional)',h:'Old-style broadcast: every Receiver with the same channel name hears this too. Leave empty to use Send to only.'}]],outs:[['sent','trig'],['reach','num',undefined,{l:'Receivers reached'}]],
 desc:'Sends a value through the air to a Receiver, with no wire. Pick the Receiver in Send to. Every Receiver has a Wireless ID at the top of its properties: that is what links them.',
 on:{send:c=>{const v=c.get('value');let n=0;root.each(r=>{if(r.d.id==='RADIORX'&&rxHears(c.r,r)){r.st.rv=v;r.st.has=1;n++;fire(r,'received');}});c.st.n=n;bump();c.fire('sent');}},
 val:{reach:c=>{let n=0;root&&root.each(r=>{if(r.d.id==='RADIORX'&&rxHears(c.r,r))n++;});return n;}}});
def('RADIORX',{n:'Receiver',cat:'data',w:200,ins:[['from','text','',{l:'Listen to',pick:'tx',h:'Optional: pick a Transmitter to listen to. A Transmitter whose Send to names this Receiver is heard either way.'}],['channel','text','',{l:'Channel (optional)',h:'Old-style broadcast channel name.'}]],outs:[['value','any'],['received','trig']],
 desc:'Hears a Transmitter. Either pick this Receiver in the Transmitter\'s Send to, or pick the Transmitter here in Listen to. Received fires on each message, and Value holds what was sent.',
 val:{value:c=>{const l=radioLive(c.r);if(l)return l.v;return c.st.has?c.st.rv:undefined;}}});

// ================= v6.3: CHALLENGE TEST NODES =================
const chT=n=>['bool','num','text','trig'].includes(n.p.type)?n.p.type:'bool';
dv('CHIN',{n:'Test Input',w:170,cfg:[['name','text','A'],['type','text','bool',opt('bool','num','text','trig')]],
 io:n=>({ins:[],outs:norm([['out',chT(n),undefined,{l:n.p.name||'A'}]])}),
 desc:'A challenge input. The checker drives it during a test. Between tests you can click it yourself to try your circuit.',
 init:c=>{const t=chT(c.n);c.st.v=t==='num'?0:t==='text'?'':false;},
 val:{out:c=>c.st.v},
 ui:{make:id=>{const e=mkEl('d-chin','<button class="ci-ic" hidden></button><button class="ci-b"></button><div class="ci-n"><button data-d="-1">−</button><b></b><button data-d="1">+</button></div><input class="ci-t" spellcheck="false">');
   e.addEventListener('pointerdown',ev=>{const r=RT(id);if(!r||!W.run)return;const t=chT(r.n);if(ev.target.matches('input'))return ev.stopPropagation();const b=ev.target.closest('button');if(!b)return;ev.preventDefault();ev.stopPropagation();
    if(t==='bool'){r.st.v=!r.st.v;bump();}else if(t==='trig'){r.st.fl=performance.now();r.st.pc=(r.st.pc|0)+1;bump();fire(r,'out');}else if(t==='num'&&b.dataset.d){r.st.v=(+r.st.v||0)+(+b.dataset.d);bump();}});
   const i=e.querySelector('input');i.addEventListener('input',()=>{const r=RT(id);if(r){r.st.v=i.value;bump();}});i.addEventListener('keydown',ev=>ev.stopPropagation());return e;},
  upd:(c,e,P)=>{place(c,e,P);const t=chT(c.n);if(e._t!==t){e._t=t;e.dataset.t=t;}const b=e.children[1];
   const sk=c.n.p.skin;if(sk){const fl=performance.now()-(c.st.fl||0)<260,v=t==='trig'?fl:c.st.v;const ic=scIcon(sk,v,{col:c.n.p.col,n:c.st.pc|0});const ib=e.firstChild;if(ib._h!==ic){ib._h=ic;ib.innerHTML=ic;ib.hidden=false;e.classList.add('skin');}}
   if(t==='bool'){e.classList.toggle('on',!!c.st.v);txt(b,c.st.v?'ON':'OFF');}
   else if(t==='trig'){txt(b,'PRESS');e.classList.toggle('on',performance.now()-(c.st.fl||0)<180);}
   else if(t==='num')txt(e.children[2].children[1],fmtN(+c.st.v||0));
   else{const i=e.lastChild;if(i.ownerDocument.activeElement!==i&&i.value!==String(c.st.v??''))i.value=String(c.st.v??'');}}}});
dv('CHOUT',{n:'Test Output',w:170,cfg:[['name','text','Lamp'],['type','text','bool',opt('bool','num','text','trig')],['look','text','lamp',opt('lamp','value')]],
 io:n=>({ins:norm([['in',chT(n),undefined,{l:n.p.name||'Out'}]]),outs:[]}),
 desc:'A challenge output. The checker reads what you wire into it and compares it with the goal.',
 on:{in:c=>{c.st.n=(c.st.n|0)+1;c.st.fl=performance.now();}},
 frame:c=>{if(chT(c.n)==='trig')return;const v=JSON.stringify(c.get('in')??null);if(c.st.pv!==undefined&&v!==c.st.pv)c.st.ch=(c.st.ch|0)+1;c.st.pv=v;},
 ui:{make:()=>mkEl('d-chout','<b class="co-ic" hidden></b><i></i><span></span>'),upd:(c,e,P)=>{place(c,e,P);const t=chT(c.n),look=t==='bool'&&c.n.p.look!=='value'?'lamp':t==='trig'?'lamp':'value';e.dataset.look=look;
   const sk=c.n.p.skin;if(sk){const g=c.get('in'),v=t==='trig'?performance.now()-(c.st.fl||0)<300:t==='bool'?!!g:t==='num'?(g===undefined?undefined:co(g,'num')):g;const ic=scIcon(sk,v,{col:c.n.p.col,n:c.st.n|0});const ib=e.firstChild;if(ib._h!==ic){ib._h=ic;ib.innerHTML=ic;ib.hidden=false;e.classList.add('skin');}}
   if(t==='bool'){const v=!!c.get('in');e.classList.toggle('on',v);txt(e.lastChild,v?'ON':'OFF');}
   else if(t==='trig'){e.classList.toggle('on',performance.now()-(c.st.fl||0)<200);txt(e.lastChild,'fired '+(c.st.n|0)+'×');}
   else{const v=c.get('in');e.classList.remove('on');txt(e.lastChild,v===undefined||v===''?'—':t==='num'?fmtN(co(v,'num')):String(v));}}}});
D.CHIN.hide=D.CHOUT.hide=true;

// ================= v6.4: WEB REQUEST =================
function webHeaders(c){const h={};String(c.n.p.headers??'').split('\n').forEach(l=>{const i=l.indexOf(':');if(i>0){const k=l.slice(0,i).trim(),v=l.slice(i+1).trim();if(k)h[k]=v;}});return h;}
async function webSend(r){const c=r.c,st=r.st,mode=c.n.p.mode||'custom';let url=String(c.get('url')||'').trim(),method=c.get('method')||'POST',body=c.get('body'),headers=webHeaders(c);const key=String(c.get('apiKey')||'');
 if(mode==='roblox'){const u=String(c.n.p.universe||'').trim(),tp=String(c.n.p.topic||'').trim();if(!u||!tp){st.err='Set Universe ID and Topic in Settings.';bump();fire(r,'failed');return;}
  url=`https://apis.roblox.com/messaging-service/v1/universes/${encodeURIComponent(u)}/topics/${encodeURIComponent(tp)}`;method='POST';const msg=typeof body==='string'?body:JSON.stringify(body??'');body=JSON.stringify({message:msg});headers['Content-Type']='application/json';if(key)headers['x-api-key']=key;}
 else{if(key)headers[String(c.n.p.keyHeader||'x-api-key').trim()||'x-api-key']=key;
  if(method==='GET'||method==='DELETE')body=undefined;else if((c.n.p.bodyType||'json')==='json'){body=JSON.stringify(body??null);if(!Object.keys(headers).some(k=>k.toLowerCase()==='content-type'))headers['Content-Type']='application/json';}else body=co(body,'text');}
 if(!/^https?:\/\//i.test(url)){st.err='The URL must start with http:// or https://';bump();fire(r,'failed');return;}
 st.busy=1;st.err='';bump();const tmo=clamp(+(c.n.p.timeout??15)||15,1,120)*1000;
 try{let res;if(DESK&&DESK.http)res=await DESK.http({url,method,headers,body,timeout:tmo});
  else{const ac=new AbortController(),to=setTimeout(()=>ac.abort(),tmo);try{const f=await fetch(url,{method,headers,body,signal:ac.signal});res={status:f.status,ok:f.ok,text:(await f.text()).slice(0,1e6)};}finally{clearTimeout(to);}}
  if(res.error)throw new Error(res.error);st.status=res.status;st.ok=!!res.ok;st.text=res.text||'';try{st.json=JSON.parse(st.text);}catch(e){st.json=undefined;}st.busy=0;
  if(!res.ok)st.err='The server answered '+res.status;bump();fire(r,res.ok?'done':'failed');}
 catch(e){st.busy=0;st.ok=false;st.status=0;st.err=e.name==='AbortError'?'Timed out':(DESK&&DESK.http)?String(e.message||e):'The browser blocked or could not reach it. Many servers (Roblox included) only accept requests from the desktop app or another server.';bump();fire(r,'failed');}}
def('WEBREQ',{n:'Web Request',cat:'comp',w:200,ins:[['send','trig'],['url','text','https://',{l:'URL'}],['method','text','POST',opt('GET','POST','PUT','PATCH','DELETE')],['body','any','Hello from Signal Foundry',{h:'What to send. Text, numbers, on/off or lists. Sent as JSON unless Body type is text.'}],['apiKey','text','',{l:'API key',h:'Sent as a header (x-api-key by default). Keep your project private if it holds a real key: keys are saved inside the project.'}]],
 cfg:[['mode','text','custom',opt('custom','roblox'),{l:'Preset',h:'custom sends to any URL. roblox sends Body to a Roblox game through the Open Cloud Messaging Service (needs Universe ID, Topic and an API key).'}],['universe','text','',{l:'Universe ID',h:'Roblox preset: your experience\'s Universe ID.'}],['topic','text','SignalFoundry',{h:'Roblox preset: the topic your game subscribes to with MessagingService:SubscribeAsync.'}],
  ['bodyType','text','json',opt('json','text'),{l:'Body type'}],['keyHeader','text','x-api-key',{l:'Key header',h:'The header name the API key is sent in. Some services use Authorization (then type "Bearer yourkey" as the key).'}],['headers','text','',{a:1,h:'Extra headers, one per line, like  Name: value'}],['timeout','num',15,{l:'Timeout (s)'}]],
 outs:[['done','trig',undefined,{l:'Success'}],['failed','trig'],['response','text'],['json','any',undefined,{l:'Response data',h:'The response read as JSON, if it is JSON.'}],['status','num'],['busy','bool',undefined,{l:'Sending'}],['error','text']],
 desc:'Sends data out to the internet when Send fires: to a web server, a webhook, an API, or a Roblox game (pick the roblox preset). Response, Status and Success tell you how it went. The desktop app can reach any server; in a web browser, many servers block requests from web pages.',
 on:{send:c=>{webSend(c.r);}},
 val:{response:c=>c.st.text||'',json:c=>c.st.json,status:c=>c.st.status|0,busy:c=>!!c.st.busy,error:c=>c.st.err||''}});

dv('DICE',{n:'Dice',w:170,ins:[...DEVC,...XY(20,20),['roll','trig'],['sides','num',6],['size','num',56],['color','color','#f2f7f8'],VIS],outs:[['value','num'],['rolled','trig'],['rolling','bool']],
 desc:'Roll it with a trigger, or click it on the display. It tumbles for a moment, then lands.',
 init:c=>{c.st.v=1;},on:{roll:c=>{c.st.r=600;}},val:{value:c=>c.st.v|0,rolling:c=>c.st.r>0},
 frame:(c,dt)=>{if(c.st.r>0){c.st.r-=dt;c.st.v=1+Math.floor(Math.random()*Math.max(2,c.get('sides')|0));if(c.st.r<=0){c.st.r=0;c.fire('rolled');}}},
 ui:{make:id=>{const e=mkEl('d-dice','<b></b>');e.addEventListener('click',()=>{const r=RT(id);if(r&&W.run)r.st.r=600;});return e;},upd:(c,e,P)=>{place(c,e,P);const s=c.get('size');sty(e,'width',s+'px');sty(e,'height',s+'px');sty(e,'--dc',c.get('color'));e.classList.toggle('roll',c.st.r>0);txt(e.firstChild,c.st.v|0);}}});

dv('TRAFFIC',{n:'Traffic Light',w:170,ins:[...DEVC,...XY(20,20),['state','num',0,{h:'0 red, 1 red+amber, 2 green, 3 amber. Anything else turns it off.'}],['size','num',30],VIS],outs:[],desc:'A three-lamp signal. Drive State with a Sequencer or Counter.',
 ui:{make:()=>mkEl('d-traffic','<i class="r"></i><i class="a"></i><i class="g"></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--tz',c.get('size')+'px');const s=c.get('state')|0;const[r,a,g]=e.children;r.classList.toggle('on',s===0||s===1);a.classList.toggle('on',s===1||s===3);g.classList.toggle('on',s===2);}}});

dv('JOY',{n:'Joystick',w:170,ins:[...DEVC,...XY(20,20),['size','num',100],['color','color','#a46bff'],VIS],outs:[['x','num',undefined,{l:'X (−1 to 1)'}],['y','num',undefined,{l:'Y (−1 to 1)'}],['active','bool'],['angle','num'],['force','num']],
 desc:'Drag the stick. It springs back to the middle when you let go.',val:{x:c=>+(c.st.x||0).toFixed(3),y:c=>+(c.st.y||0).toFixed(3),active:c=>!!c.st.h,angle:c=>Math.round((Math.atan2(-(c.st.y||0),c.st.x||0)*180/Math.PI+360)%360),force:c=>+Math.min(1,Math.hypot(c.st.x||0,c.st.y||0)).toFixed(3)},
 frame:(c,dt)=>{if(!c.st.h){c.st.x=(c.st.x||0)*Math.max(0,1-dt/80);c.st.y=(c.st.y||0)*Math.max(0,1-dt/80);if(Math.hypot(c.st.x,c.st.y)<.01)c.st.x=c.st.y=0;}},
 ui:{make:id=>{const e=mkEl('d-joy','<i></i>');dragVal(e,id,(r,ev,ph)=>{if(ph==='up'){r.st.h=0;return;}r.st.h=1;const b=e.getBoundingClientRect(),R=b.width/2;let x=(ev.clientX-b.left-R)/(R*.7),y=(ev.clientY-b.top-R)/(R*.7);const m=Math.hypot(x,y);if(m>1){x/=m;y/=m;}r.st.x=x;r.st.y=y;});return e;},
  upd:(c,e,P)=>{place(c,e,P);const s=c.get('size');sty(e,'width',s+'px');sty(e,'height',s+'px');sty(e,'--jc',c.get('color'));e.firstChild.style.transform=`translate(${(c.st.x||0)*s*.35}px,${(c.st.y||0)*s*.35}px)`;}}});

dv('CONFETTI',{n:'Confetti Cannon',w:180,ins:[...DEVC,...XY(120,120),['fire','trig'],['amount','num',40],['color','color','#ffd84a'],['rainbow','bool',true],['spread','num',120,{h:'How wide the burst is, in degrees.'}],VIS],outs:[['fired','trig']],
 desc:'Fire it to throw a burst of confetti across the display. Purely for celebrating.',on:{fire:c=>{c.st.go=(c.st.go|0)+1;c.fire('fired');}},
 ui:{make:id=>{const e=mkEl('d-conf','<i></i>');e.addEventListener('click',()=>{const r=RT(id);if(r&&W.run){bump();r.d.on.fire(r.c);}});return e;},upd:(c,e,P)=>{place(c,e,P);if((c.st.go|0)!==(e._go|0)){e._go=c.st.go|0;const n=clamp(c.get('amount')|0,1,300),sp=c.get('spread'),rb=c.get('rainbow'),col=c.get('color');
  for(let i=0;i<n;i++){const p=document.createElement('b');const a=(-90+(Math.random()-.5)*sp)*Math.PI/180,v=120+Math.random()*220;p.style.background=rb?`hsl(${Math.random()*360} 90% 60%)`:col;
   p.style.setProperty('--tx',Math.cos(a)*v+'px');p.style.setProperty('--ty',Math.sin(a)*v+'px');p.style.setProperty('--rt',(Math.random()*720-360)+'deg');p.style.animationDuration=(900+Math.random()*700)+'ms';e.appendChild(p);setTimeout(()=>p.remove(),1700);}}}}});

def('ENVSET',{n:'World Settings',cat:'world',w:190,ins:[['gravity','num',900,{h:'How hard things fall. 0 makes everything float.'}],['ambient','num',20,{l:'Room temp'}],['drag','num',.15,{l:'Air drag',h:'How quickly moving things slow down in the air.'}],['fields','bool',true,{l:'Show light & wind',h:'Draws lamp glow, heat, wind and magnet fields on the board.'}],['clear','trig',undefined,{l:'Clear objects',h:'Removes every ball and crate.'}]],
 outs:[['objects','num',undefined,{l:'Objects'}],['made','num',undefined,{l:'Ever made'}]],
 desc:'Controls the world all the gadgets share: gravity, air, room temperature, and whether light and wind are drawn.',
 frame:c=>{WLD.g=c.get('gravity');WLD.ambient=c.get('ambient');WLD.drag=Math.max(0,c.get('drag'));WLD.show=!!c.get('fields');},on:{clear:c=>worldReset()},
 val:{objects:()=>WLD.objs.length,made:()=>WLD.made}});
// ---- world hooks for existing gadgets
const hsl2hex=(h,s,l)=>{s/=100;l/=100;const k=n=>(n+h/30)%12,a=s*Math.min(l,1-l),f=n=>l-a*Math.max(-1,Math.min(k(n)-3,Math.min(9-k(n),1)));return rgbHex(...[f(0),f(8),f(4)].map(x=>Math.round(x*255)));};
Object.assign(D.PISTON,{desc:'A hydraulic ram that really pushes. Its head shoves balls and crates out of the way. Give it a number 0 to 1 (or on/off).',
 wb:(c,B,S)=>{const L=Math.max(30,c.get('length')),p=c.st.p||0,a=ang(c.get('angle')),cs=Math.cos(a),sn=Math.sin(a),cx=B.x+B.w/2,cy=B.y+B.h/2,b0=-(L*2+30)/2;
  const P=(lx,k,hw,hh,o)=>S.push(wBox(c.n.id+k,cx+cs*lx,cy+sn*lx,hw,hh,a,o));P(b0+L/2,':cyl',L/2,15);P(b0+L-4+(8+p*L)/2,':rod',(8+p*L)/2,5);P(b0+L+11+p*L,':head',7,19,{e:.4,opq:true});}});
Object.assign(D.SERVO,{desc:'A motor arm that swings to an angle. The arm is solid, so it can bat balls, sweep crates and block paths.',
 wb:(c,B,S)=>{const L=Math.max(10,c.get('length')),a=ang(c.st.a??c.get('angle'));S.push(wBox(c.n.id+':arm',B.x+B.w/2+Math.cos(a)*L/2,B.y+B.h/2+Math.sin(a)*L/2,L/2+9,8,a,{e:.5}));S.push(wBox(c.n.id+':hub',B.x+B.w/2,B.y+B.h/2,13,13,0));}});
Object.assign(D.DOOR,{desc:'A door that slides open and shut. While closed it is solid and blocks objects and light.',
 wb:(c,B,S)=>{const d=c.get('direction'),p=c.st.p||0;let x=B.x,y=B.y,w=B.w,h=B.h;if(d==='left')w*=1-p;else if(d==='right'){x+=w*p;w*=1-p;}else if(d==='up')h*=1-p;else{y+=h*p;h*=1-p;}if(w>2&&h>2)S.push(wBox(c.n.id,x+w/2,y+h/2,w/2,h/2,0,{opq:true}));}});
D.ROBOARM.outs.push(...norm([['holding','bool'],['heldValue','any',undefined,{l:'Held value'}],['heldColor','color',undefined,{l:'Held colour'}],['grabbed','trig'],['dropped','trig']]));
Object.assign(D.ROBOARM,{desc:'A two-joint robot arm with a working gripper. Close Grip near a ball or crate to pick it up, swing it somewhere, and open Grip to drop or throw it.',
 wb:(c,B,S)=>{const U=Math.max(10,c.get('upper')),F_=Math.max(10,c.get('fore')),px=B.x+B.w/2,py=B.y+B.h-20,as=ang(c.st.s??c.get('shoulder')),af=as+ang(c.st.e??c.get('elbow'));
  const ex=px+Math.cos(as)*U,ey=py+Math.sin(as)*U,gx=ex+Math.cos(af)*(F_+12),gy=ey+Math.sin(af)*(F_+12);
  S.push(wBox(c.n.id+':up',px+Math.cos(as)*U/2,py+Math.sin(as)*U/2,U/2,8,as));S.push(wBox(c.n.id+':fo',ex+Math.cos(af)*F_/2,ey+Math.sin(af)*F_/2,F_/2,6,af));S.push(wBox(c.n.id+':base',px,B.y+B.h-12,30,12,0));
  let o=c.st.ho&&WLD.objs.find(q=>q.id===c.st.ho&&!q.dead);if(c.st.ho&&!o){c.st.ho=0;}
  if((c.st.g||0)>.85){if(!o){let best=null,bd=1e9;for(const q of WLD.objs){if(q.hold)continue;const d=Math.hypot(q.x-gx,q.y-gy)-q.r;if(d<16&&d<bd){bd=d;best=q;}}if(best){o=best;c.st.ho=o.id;o.drag=null;c.fire('grabbed');}}
   if(o)o.hold={id:c.n.id,x:gx,y:gy};}
  else if(o){o.hold=null;if(c.st.pg){o.vx=clamp((gx-c.st.pg.x)/WLD.fh,-1500,1500);o.vy=clamp((gy-c.st.pg.y)/WLD.fh,-1500,1500);}c.st.ho=0;c.fire('dropped');}
  c.st.pg={x:gx,y:gy};c.st.hv=o?o.value:c.st.hv;c.st.hc=o?o.color:c.st.hc;}});
Object.assign(D.ROBOARM.val,{holding:c=>!!c.st.ho,heldValue:c=>c.st.ho?c.st.hv??'':'',heldColor:c=>c.st.ho?c.st.hc||'#000000':'#000000'});
{const u0=D.ARCADE.ui.upd;Object.assign(D.ARCADE,{desc:'A big round button that sinks when you press it. Anything that lands on it presses it too.',
 ws:c=>{const s=WLD.S.get(c.n.id),t=!!(s&&s.hits.size);if(t&&!c.st.ot){c.st.n=(c.st.n|0)+1;c.fire('pressed');}if(!t&&c.st.ot)c.fire('released');c.st.ot=t;}});
 D.ARCADE.val.held=c=>!!(c.st.h||c.st.ot);D.ARCADE.ui.upd=(c,e,P)=>{u0(c,e,P);e.classList.toggle('dn',!!(c.st.h||c.st.ot));};}
Object.assign(D.LEVER,{desc:'A chunky lever. Click it to throw it, or hit it hard with a ball or crate.',ws:c=>{const s=WLD.S.get(c.n.id);if(s&&s.imp>220&&W.now-(c.st.lt||-1e9)>500){c.st.lt=W.now;lvSet(c,!c.st.s);}}});
Object.assign(D.DICE,{desc:'Roll it with a trigger, by clicking it, or by hitting it with something. It tumbles for a moment, then lands.',ws:c=>{const s=WLD.S.get(c.n.id);if(s&&s.imp>150&&!(c.st.r>0))c.st.r=600;}});
// ---- new world gadgets
const bbox=(w,t,a)=>{const r=a*Math.PI/180;return[Math.abs(w*Math.cos(r))+Math.abs(t*Math.sin(r)),Math.abs(w*Math.sin(r))+Math.abs(t*Math.cos(r))];};
dv('DROPPER',{n:'Dropper',w:190,ins:[...DEVC,...XY(20,20),['drop','trig',undefined,{h:'Drops (or fires) one object.'}],['kind','text','ball',opt('ball','crate')],['color','color','#ffd84a'],['size','num',10,{l:'Radius'}],['value','any',1,{h:'Data the object carries. Collectors, Pressure Plates, Lasers and Robot Arms can read it.'}],['speed','num',0,{l:'Launch speed',h:'0 just drops it. Try 600 to fire it like a cannon.'}],['angle','num',-90,{l:'Launch angle (°)',h:'-90 is straight down, 0 right, 90 up.'}],['rainbow','bool',false,{h:'Gives every object a new colour.'}],VIS],
 outs:[['dropped','trig'],['count','num',undefined,{l:'Dropped'}]],
 desc:'Puts balls and crates into the world, or fires them out like a cannon. Every object carries a colour and a value that other gadgets can read.',
 on:{drop:c=>{const B=c.B||WLD.rects.get(c.n.id);if(!B)return;const a=ang(c.get('angle')),sp=Math.max(0,c.get('speed')),r=clamp(c.get('size'),3,40),d=Math.hypot(B.w,B.h)/2+r+2;
  wSpawn(B.x+B.w/2+Math.cos(a)*d,B.y+B.h/2+Math.sin(a)*d,{r,kind:c.get('kind'),color:c.get('rainbow')?hsl2hex((c.st.n|0)*47%360,85,60):c.get('color'),value:c.get('value'),vx:Math.cos(a)*sp,vy:Math.sin(a)*sp});c.st.n=(c.st.n|0)+1;c.fire('dropped');}},
 val:{count:c=>c.st.n|0},
 ui:{make:()=>mkEl('d-drop','<i></i><b></b>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--dc',c.get('color'));e.lastChild.style.transform=`rotate(${-(+c.get('angle')||0)}deg)`;}}});
dv('PLATFORM',{n:'Platform',w:220,ins:[...DEVC,...XY(20,20),['width','num',200],['thick','num',14,{l:'Thickness'}],['angle','num',0,{l:'Tilt (°)',h:'Tilt it to make a ramp.'}],['moveX','num',0,{l:'Move X',h:'Slides the platform sideways. Wire an Oscillator or Animator here to make it move.'}],['moveY','num',0,{l:'Move Y',h:'Moves it up (negative) or down. Great for lifts.'}],['belt','num',0,{l:'Surface speed',h:'Makes the top surface carry things like a conveyor.'}],['bounce','num',.2],['color','color','#9aa7ad'],VIS],
 outs:[['touching','bool'],['count','num',undefined,{l:'Objects on it'}],['touched','trig']],
 desc:'A solid beam in the world: a floor, wall, ramp or moving lift. Objects rest on it, roll down it and get carried by it. It also casts shadows.',
 wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2+(+c.get('moveX')||0),B.y+B.h/2+(+c.get('moveY')||0),Math.max(4,c.get('width'))/2,Math.max(2,c.get('thick'))/2,ang(c.get('angle')),{e:Math.max(0,c.get('bounce')),sv:+c.get('belt')||0,opq:true,fr:.08}));},
 ws:c=>{const s=WLD.S.get(c.n.id),n=s?s.hits.size:0;if(n&&!c.st.t)c.fire('touched');c.st.t=n>0;c.st.n=n;},val:{touching:c=>!!c.st.t,count:c=>c.st.n|0},
 ui:{make:()=>mkEl('d-plat','<i></i>'),upd:(c,e,P)=>{place(c,e,P);const w=Math.max(4,c.get('width')),t=Math.max(2,c.get('thick')),a=+c.get('angle')||0,[bw,bh]=bbox(w,t,a);sty(e,'width',Math.max(20,bw)+'px');sty(e,'height',Math.max(14,bh)+'px');
  const i=e.firstChild;sty(i,'width',w+'px');sty(i,'height',t+'px');sty(i,'marginLeft',-w/2+'px');sty(i,'marginTop',-t/2+'px');sty(i,'--pc',c.get('color'));i.style.transform=`translate(${+c.get('moveX')||0}px,${+c.get('moveY')||0}px) rotate(${-a}deg)`;i.classList.toggle('belt',!!+c.get('belt'));}}});
dv('BIN',{n:'Collector',w:180,ins:[...DEVC,...XY(20,20),['width','num',100],['height','num',70],['keep','bool',false,{l:'Keep inside',h:'Off: swallows everything that falls in. On: things pile up inside and are counted.'}],['color','color','#8fcf6a'],VIS],
 outs:[['collected','trig'],['value','any',undefined,{l:'Last value'}],['color','color',undefined,{l:'Last colour'}],['count','num',undefined,{l:'Total'}],['sum','num',undefined,{l:'Sum of values'}],['inside','num']],
 desc:'An open bin. Whatever falls in is collected, and its value and colour come out of the outputs. Great for scoring, sorting and counting.',
 init:c=>{c.st.n=0;c.st.sum=0;},
 wb:(c,B,S)=>{const id=c.n.id;S.push(wBox(id+':l',B.x+4,B.y+B.h/2,4,B.h/2));S.push(wBox(id+':r',B.x+B.w-4,B.y+B.h/2,4,B.h/2));S.push(wBox(id+':f',B.x+B.w/2,B.y+B.h-4,B.w/2,4));S.push(wBox(id+':in',B.x+B.w/2,B.y+B.h/2+4,B.w/2-9,B.h/2-9,0,{solid:false}));},
 ws:c=>{const z=WLD.S.get(c.n.id+':in');if(!z)return;c.st.in=z.hits.size;for(const o of z.hits){if(o.hold||o.drag||o.inb===c.n.id||o.kind==='hero')continue;o.inb=c.n.id;if(!c.get('keep'))o.dead=1;c.st.lv=o.value;c.st.lc=o.color;c.st.n=(c.st.n|0)+1;c.st.sum=(c.st.sum||0)+co(o.value,'num');c.fire('collected');}},
 val:{value:c=>c.st.lv??'',color:c=>c.st.lc||'#000000',count:c=>c.st.n|0,sum:c=>+(c.st.sum||0).toFixed(4),inside:c=>c.st.in|0},
 ui:{make:()=>mkEl('d-bin','<span></span>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',Math.max(30,c.get('width'))+'px');sty(e,'height',Math.max(24,c.get('height'))+'px');sty(e,'--bc',c.get('color'));txt(e.firstChild,c.st.n|0);}}});
dv('PLATE',{n:'Pressure Plate',w:170,ins:[...DEVC,...XY(20,20),['width','num',90],['color','color','#e8a65a'],VIS],
 outs:[['pressed','bool'],['down','trig',undefined,{l:'Pressed'}],['up','trig',undefined,{l:'Released'}],['count','num',undefined,{l:'Objects on it'}],['weight','num'],['value','any',undefined,{l:'Value on top'}],['color','color',undefined,{l:'Colour on top'}]],
 desc:'A floor switch. It presses down while anything rests on it and tells you how many things, how heavy, and the value and colour of what is on top.',
 ws:c=>{const s=WLD.S.get(c.n.id);const on=s?[...s.hits].filter(o=>o.y<s.cy):[];const p=on.length>0;if(p&&!c.st.p)c.fire('down');if(!p&&c.st.p)c.fire('up');c.st.p=p;c.st.n=on.length;c.st.w=on.reduce((a,o)=>a+o.m,0);if(p){const t=on.reduce((a,o)=>o.y<a.y?o:a);c.st.v=t.value;c.st.c=t.color;}},
 val:{pressed:c=>!!c.st.p,count:c=>c.st.n|0,weight:c=>+(c.st.w||0).toFixed(2),value:c=>c.st.p?c.st.v??'':'',color:c=>c.st.p?c.st.c||'#000000':'#000000'},
 ui:{make:()=>mkEl('d-plate','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',Math.max(30,c.get('width'))+'px');sty(e,'--pc',c.get('color'));e.classList.toggle('dn',!!c.st.p);}}});
function rayBox(x1,y1,dx,dy,len,s){const c=s.cos,sn=s.sin,ox=c*(x1-s.cx)+sn*(y1-s.cy),oy=-sn*(x1-s.cx)+c*(y1-s.cy),ux=c*dx+sn*dy,uy=-sn*dx+c*dy;let t0=0,t1=len;for(const[p,d,h]of[[ox,ux,s.hw],[oy,uy,s.hh]]){if(Math.abs(d)<1e-9){if(p<-h||p>h)return null;continue;}let u=(-h-p)/d,v=(h-p)/d;if(u>v)[u,v]=[v,u];t0=Math.max(t0,u);t1=Math.min(t1,v);if(t0>t1)return null;}return t0;}
dv('LASER',{n:'Laser Tripwire',w:190,ins:[...DEVC,...XY(20,20),['on','bool',true],['direction','num',0,{l:'Aim (°)',h:'0 points right, 90 up, 180 left, 270 down.'}],['length','num',320,{l:'Range'}],['color','color','#ff3b3b'],VIS],
 outs:[['blocked','bool'],['broken','trig',undefined,{l:'Beam broken'}],['cleared','trig',undefined,{l:'Beam clear'}],['distance','num'],['value','any',undefined,{l:'Hit value'}],['color','color',undefined,{l:'Hit colour'}]],
 desc:'Shoots a beam across the board. It reports when anything crosses it, how far away it is, and the value and colour of the object that broke it.',
 ws:c=>{const B=c.B;if(!c.get('on')){if(c.st.b)c.fire('cleared');c.st.b=false;c.st.d=0;return;}const a=ang(c.get('direction')),dx=Math.cos(a),dy=Math.sin(a),r=Math.hypot(B.w,B.h)/2+2,x=B.x+B.w/2+dx*r,y=B.y+B.h/2+dy*r,L=Math.max(10,c.get('length'));
  let best=L,hit=null,obj=null;for(const o of WLD.objs){const fx=o.x-x,fy=o.y-y,t=fx*dx+fy*dy;if(t<0||t>best+o.r)continue;const pe=Math.abs(fx*dy-fy*dx);if(pe>o.r)continue;const tt=t-Math.sqrt(o.r*o.r-pe*pe);if(tt<best&&tt>=0){best=tt;obj=o;hit=1;}}
  for(const s of WLD.S.values()){if(s.solid===false||s.k.split(':')[0]===c.n.id)continue;const t=rayBox(x,y,dx,dy,L,s);if(t!==null&&t<best){best=t;obj=null;hit=2;}}
  const b=!!obj;if(b&&!c.st.b)c.fire('broken');if(!b&&c.st.b)c.fire('cleared');c.st.b=b;c.st.d=hit?best:L;if(obj){c.st.v=obj.value;c.st.c=obj.color;}
  (WLD.beams||(WLD.beams=[])).push({x1:x,y1:y,x2:x+dx*best,y2:y+dy*best,col:co(c.get('color'),'color'),hit});},
 val:{blocked:c=>!!c.st.b,distance:c=>Math.round(c.st.d||0),value:c=>c.st.b?c.st.v??'':'',color:c=>c.st.b?c.st.c||'#000000':'#000000'},
 ui:{make:()=>mkEl('d-laser','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--lc',c.get('color'));e.firstChild.style.transform=`rotate(${-(+c.get('direction')||0)}deg)`;e.classList.toggle('on',!!c.get('on'));}}});
dv('MAGNET',{n:'Magnet',w:170,ins:[...DEVC,...XY(20,20),['on','bool',true],['strength','num',4500],['radius','num',200,{l:'Reach'}],['mode','text','attract',opt('attract','repel')],VIS],
 outs:[['holding','num',undefined,{l:'Objects held'}],['active','bool']],
 desc:'Pulls nearby balls and crates toward it (or pushes them away). Turn it off to let go.',
 wf:(c,B,F)=>{if(c.get('on'))F.M.push({x:B.x+B.w/2,y:B.y+B.h/2,R:Math.max(20,c.get('radius')),str:c.get('strength'),rep:c.get('mode')==='repel',hold:Math.max(B.w,B.h)/2+16});},
 ws:c=>{const B=c.B,x=B.x+B.w/2,y=B.y+B.h/2,R=Math.max(B.w,B.h)/2+24;c.st.n=c.get('on')?WLD.objs.filter(o=>Math.hypot(o.x-x,o.y-y)<R+o.r).length:0;},
 val:{holding:c=>c.st.n|0,active:c=>!!c.get('on')},
 ui:{make:()=>mkEl('d-mag','<b></b>'),upd:(c,e,P)=>{place(c,e,P);e.classList.toggle('on',!!c.get('on'));e.classList.toggle('rep',c.get('mode')==='repel');}}});
dv('TURBINE',{n:'Wind Turbine',w:170,ins:[...DEVC,...XY(20,20),['size','num',80],['brake','bool',false],['color','color','#e6edf0'],VIS],
 outs:[['rpm','num',undefined,{l:'RPM'}],['power','num',undefined,{h:'0 to 1: how much energy it is making.'}],['spinning','bool'],['turned','trig',undefined,{l:'Each turn'}]],
 desc:'Spins when wind from a Fan reaches it. The stronger the wind, the more power it makes. Use it to sense airflow or to power other logic.',
 ws:(c,B,h)=>{const w=windAt(B.x+B.w/2,B.y+B.h/2),tg=c.get('brake')?0:w/220;c.st.s=(c.st.s||0)+(tg-(c.st.s||0))*Math.min(1,h*1.2);const a=(c.st.a||0)+c.st.s*360*h;if(Math.floor(a/360)!==Math.floor((c.st.a||0)/360))c.fire('turned');c.st.a=a;},
 val:{rpm:c=>Math.round((c.st.s||0)*60),power:c=>+clamp((c.st.s||0)/4,0,1).toFixed(3),spinning:c=>(c.st.s||0)>.05},
 ui:{make:()=>mkEl('d-fan d-turb','<div class="fb"></div><i></i>'),upd:(c,e,P)=>{place(c,e,P);const s=c.get('size'),b=e.firstChild;sty(e,'width',s+'px');sty(e,'height',s+'px');sty(e,'--fc',c.get('color'));
  if(!b._n){b._n=3;b.innerHTML=rg(3).map(i=>`<span style="transform:rotate(${i*120}deg)"></span>`).join('');}b.style.transform=`rotate(${(c.st.a||0)%360}deg)`;}}});
dv('BUMPER',{n:'Bouncer',w:170,ins:[...DEVC,...XY(20,20),['kick','trig',undefined,{h:'Launches whatever is touching the pad.'}],['power','num',900],['angle','num',90,{l:'Launch toward (°)',h:'90 launches straight up.'}],['auto','bool',false,{l:'Bounce on touch',h:'Launches anything the moment it touches, like a pinball bumper.'}],['width','num',90],['color','color','#e06c6c'],VIS],
 outs:[['kicked','trig'],['hits','num']],
 desc:'A spring pad. Fire Kick (or turn on Bounce on touch) and it launches anything sitting on it.',
 on:{kick:c=>{c.st.k=1;}},
 wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,Math.max(10,c.get('width'))/2,8,ang((+c.get('angle')||0)-90),{e:.2}));},
 ws:c=>{const s=WLD.S.get(c.n.id);if(!s)return;const a=ang(c.get('angle')),nx=Math.cos(a),ny=Math.sin(a),pw=Math.max(0,c.get('power'));let k=false;
  for(const o of s.hits){if(o.hold)continue;if(c.st.k||(c.get('auto')&&o.bmp!==c.n.id)){o.vx+=nx*pw;o.vy+=ny*pw;o.x+=nx*2;o.y+=ny*2;o.bmp=c.n.id;k=true;}}
  for(const o of WLD.objs)if(o.bmp===c.n.id&&!s.hits.has(o))o.bmp=0;c.st.k=0;if(k){c.st.n=(c.st.n|0)+1;c.st.pop=W.now;c.fire('kicked');}},
 val:{hits:c=>c.st.n|0},
 ui:{make:()=>mkEl('d-bump','<i></i>'),upd:(c,e,P)=>{place(c,e,P);const w=Math.max(10,c.get('width')),a=(+c.get('angle')||0)-90,[bw,bh]=bbox(w,16,a);sty(e,'width',Math.max(20,bw)+'px');sty(e,'height',Math.max(16,bh)+'px');sty(e,'--bc',c.get('color'));
  const i=e.firstChild;sty(i,'width',w+'px');sty(i,'marginLeft',-w/2+'px');i.style.transform=`rotate(${-a}deg)`;e.classList.toggle('pop',W.now-(c.st.pop||-1e9)<120);}}});
for(const k of ['DROPPER','PLATFORM','BIN','PLATE','LASER','MAGNET','TURBINE','BUMPER','CONVEY','PISTON','SERVO','ROBOARM','DOOR'])D[k].cat='world';
// ================= v6: GAME KIT =================
// A controllable Player that lives in the world, pickups, hazards, enemies, checkpoints, goals,
// trigger zones, particles, sound effects and a camera. Together with Play mode they turn the board into a playable level.
const KH=new Set();const GAMEKEYS=new Set(['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','KeyA','KeyD','KeyW','KeyS','Space']);
window.addEventListener('keydown',e=>{KH.add(e.code);},true);window.addEventListener('keyup',e=>{KH.delete(e.code);},true);window.addEventListener('blur',()=>KH.clear());
const kh=(...c)=>keysOn&&c.some(x=>KH.has(x));
const heroes=()=>WLD.objs.filter(o=>o.kind==='hero'&&!o.dead);
function heroCtl(o,h){const k=o.ctl||{};const tgt=(k.dir||0)*(k.speed||280),ac=(o.gnd?4200:2400)*h;o.vx+=clamp(tgt-o.vx,-ac,ac);
 o.coy=o.gnd?.1:(o.coy||0)-h;if(k.jp){o.jb=.13;k.jp=0;}o.jb=(o.jb||0)-h;
 if(o.jb>0&&o.coy>0){o.vy=-(k.jv||560);o.jb=0;o.coy=0;o.jumped=1;o.jmp=1;o.sq=-.25;}
 if(o.vy>=0)o.jmp=0;if(o.jmp&&!k.jh&&o.vy<-120)o.vy+=2600*h;if(o.vy>0)o.vy+=500*h;if(k.dir)o.face=k.dir;}
// particles
function puff(x,y,o){const n=clamp(o.n|0,1,200),sp=o.sp??260,col=o.col||'#ffd84a',mode=o.mode||'sparks';for(let i=0;i<n;i++){if(WLD.pts.length>1400)WLD.pts.shift();
 const a=o.ang!=null?o.ang+(Math.random()-.5)*(o.spread??6.3):Math.random()*Math.PI*2,v=sp*(.35+Math.random()*.75),life=(o.life||.8)*(.6+Math.random()*.6);
 WLD.pts.push({x,y,vx:Math.cos(a)*v,vy:Math.sin(a)*v,t:0,L:life,g:o.g??600,s:(o.size||4)*(.6+Math.random()*.8),col:o.rainbow?hsl2hex(Math.random()*360,90,62):col,m:mode,r:Math.random()*6,vr:(Math.random()-.5)*14});}}
function ring(x,y,col,R){WLD.pts.push({x,y,vx:0,vy:0,t:0,L:.5,g:0,s:R||60,col,m:'ring',r:0,vr:0});}
function ptsStep(h){const P_=WLD.pts;for(const p of P_){p.t+=h;p.vy+=p.g*h;const dr=p.m==='smoke'?1-2.5*h:p.m==='confetti'?1-1.8*h:1-.6*h;p.vx*=dr;p.vy*=dr;p.x+=p.vx*h;p.y+=p.vy*h;p.r+=p.vr*h;}WLD.pts=P_.filter(p=>p.t<p.L);}
// sound effects
const SFXL=['coin','jump','hit','explode','powerup','laser','blip','win','lose','stomp'];
function sfx(name,vol=.3,pitch=1){try{AC=AC||new (window.AudioContext||window.webkitAudioContext)();const t=AC.currentTime,out=AC.createGain();out.gain.value=clamp(vol,0,1);out.connect(AC.destination);pitch=clamp(+pitch||1,.25,4);
 const tone=(type,f0,f1,t0,d,g=1)=>{const o=AC.createOscillator(),gg=AC.createGain();o.type=type;o.frequency.setValueAtTime(f0*pitch,t+t0);o.frequency.exponentialRampToValueAtTime(Math.max(20,f1*pitch),t+t0+d);gg.gain.setValueAtTime(.0001,t+t0);gg.gain.exponentialRampToValueAtTime(g,t+t0+.01);gg.gain.exponentialRampToValueAtTime(.0001,t+t0+d);o.connect(gg).connect(out);o.start(t+t0);o.stop(t+t0+d+.02);};
 const noise=(t0,d,f,g=1)=>{const b=AC.createBuffer(1,Math.ceil(AC.sampleRate*d),AC.sampleRate),a=b.getChannelData(0);for(let i=0;i<a.length;i++)a[i]=Math.random()*2-1;const s=AC.createBufferSource(),fl=AC.createBiquadFilter(),gg=AC.createGain();s.buffer=b;fl.type='lowpass';fl.frequency.setValueAtTime(f*pitch,t+t0);fl.frequency.exponentialRampToValueAtTime(80,t+t0+d);gg.gain.setValueAtTime(g,t+t0);gg.gain.exponentialRampToValueAtTime(.0001,t+t0+d);s.connect(fl).connect(gg).connect(out);s.start(t+t0);};
 switch(name){case'coin':tone('square',988,988,0,.08,.5);tone('square',1319,1319,.07,.25,.5);break;case'jump':tone('square',300,720,0,.16,.45);break;case'hit':tone('sawtooth',420,90,0,.25,.6);noise(0,.15,3000,.5);break;
  case'explode':noise(0,.7,2500,1);tone('sine',120,40,0,.6,.8);break;case'powerup':[523,659,784,1047].forEach((f,i)=>tone('square',f,f*1.02,i*.07,.12,.4));break;case'laser':tone('sawtooth',1600,200,0,.2,.45);break;
  case'win':[523,659,784,1047,784,1047].forEach((f,i)=>tone('triangle',f,f,i*.11,.2,.6));break;case'lose':[392,330,262,196].forEach((f,i)=>tone('triangle',f,f*.97,i*.16,.24,.6));break;case'stomp':tone('square',220,70,0,.12,.6);noise(0,.08,1500,.4);break;default:tone('square',880,880,0,.06,.4);}}catch(e){}}
const GK=[...DEVC,...XY(20,20)];
dv('PLAYER',{n:'Player',w:200,ins:[...GK,['controls','text','keys + wires',opt('keys + wires','keys','wires'),{h:'Keys: arrows or WASD to move, Space / W / Up to jump (in Play mode, or with the display\'s Keys turned on). Wires: the Left, Right and Jump inputs.'}],['left','bool',false],['right','bool',false],['jump','bool',false],['speed','num',280],['jumpPower','num',580,{l:'Jump power'}],['size','num',14],['color','color','#ff5b23'],['respawn','trig'],['kill','trig'],['autoRespawn','bool',true,{l:'Auto respawn'}],['fallLimit','num',900,{l:'Fall limit',h:'Dies after falling this far below where it spawned.'}],['effects','bool',true,{h:'Dust puffs, squash and sounds.'}],VIS],
 outs:[['x','num'],['y','num'],['vx','num',undefined,{l:'Speed X'}],['vy','num',undefined,{l:'Speed Y'}],['grounded','bool',undefined,{l:'On ground'}],['alive','bool'],['facing','num'],['deaths','num'],['jumped','trig'],['landed','trig'],['died','trig'],['respawned','trig']],
 desc:'A character you control, living in the world. It runs and jumps on platforms, pushes balls and crates, rides lifts and gets launched by bouncers. Coins, spikes, enemies, checkpoints and goals all react to it. Press Play to control it with the keyboard.',
 init:c=>{c.st.d=0;},wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,B.w/2,B.h/2,0,{solid:false}));},on:{respawn:c=>{c.st.rs=1;},kill:c=>{const o=c.st.o;if(o&&!o.dead)o.kill=1;}},
 ws:(c,B,h)=>{const st=c.st,id=c.n.id,sp=st.cp||{x:B.x+B.w/2,y:B.y+B.h/2-4};let o=st.o&&!st.o.dead&&WLD.objs.includes(st.o)?st.o:null;const fx=c.get('effects');
  if(st.rs){st.rs=0;if(o){o.dead=1;o.el&&o.el.remove();}o=null;st.cp=null;st.rt=0;st.force=1;}
  if(!o&&(!st.was||st.force||(c.get('autoRespawn')&&W.now>=(st.rt||0)))){st.force=0;const p=st.cp||{x:B.x+B.w/2,y:B.y+B.h/2-4};o=wSpawn(p.x,p.y,{r:c.get('size'),color:c.get('color'),value:'player'});o.kind='hero';o.vx=0;o.vy=0;o.m=3;o.owner=id;o.face=1;o.sy=p.y;st.o=o;if(st.was){c.fire('respawned');if(fx)ring(o.x,o.y,co(c.get('color'),'color'),50);}st.was=1;}
  if(!o)return;o.r=clamp(c.get('size'),6,40);o.color=co(c.get('color'),'color');o.fx=fx;
  const m=c.get('controls'),K=m!=='wires',Wr=m!=='keys',L=(Wr&&c.get('left'))||(K&&kh('ArrowLeft','KeyA')),R=(Wr&&c.get('right'))||(K&&kh('ArrowRight','KeyD')),J=(Wr&&c.get('jump'))||(K&&kh('Space','ArrowUp','KeyW'));
  o.ctl=o.ctl||{};o.ctl.dir=(R?1:0)-(L?1:0);o.ctl.speed=Math.max(0,c.get('speed'));o.ctl.jv=Math.max(0,c.get('jumpPower'));if(J&&!st.jh)o.ctl.jp=1;o.ctl.jh=J;st.jh=J;
  if(o.jumped){o.jumped=0;c.fire('jumped');if(fx){puff(o.x,o.y+o.r,{n:6,sp:90,col:'#d8d2c6',mode:'smoke',g:-40,life:.45,size:5});}}
  if(o.gnd&&!st.g&&(st.fv||0)>260){c.fire('landed');if(fx){o.sq=.28;puff(o.x,o.y+o.r,{n:8,sp:110,col:'#d8d2c6',mode:'smoke',g:-30,life:.4,size:5});}}
  st.fv=o.vy>0?o.vy:st.fv*.5;st.g=!!o.gnd;
  if(o.y>(o.sy??sp.y)+Math.max(100,c.get('fallLimit')))o.kill=1;
  if(o.kill){o.dead=1;st.d=(st.d|0)+1;st.dd=1;st.rt=W.now+900;if(fx){puff(o.x,o.y,{n:28,sp:320,col:o.color,size:5,life:.7});ring(o.x,o.y,o.color,70);sfx('hit',.25);}st.lx=o.x;st.ly=o.y;st.o=null;c.fire('died');}},
 val:{x:c=>Math.round(c.st.o?c.st.o.x:c.st.lx||0),y:c=>Math.round(c.st.o?c.st.o.y:c.st.ly||0),vx:c=>Math.round(c.st.o?c.st.o.vx:0),vy:c=>Math.round(c.st.o?c.st.o.vy:0),grounded:c=>!!(c.st.o&&c.st.o.gnd),alive:c=>!!c.st.o,facing:c=>c.st.o?c.st.o.face||1:1,deaths:c=>c.st.d|0},
 ui:{make:()=>mkEl('d-spawn','<i></i><span>START</span>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--hc',c.get('color'));}}});
dv('COIN',{n:'Coin',w:150,ins:[...GK,['value','any',1],['color','color','#ffc531'],['respawnAfter','num',0,{l:'Respawn (s)',h:'Comes back after this many seconds. 0 means never, until Reset.'}],['reset','trig',undefined,{h:'Puts the coin back.'}],['sound','bool',true],VIS],
 outs:[['collected','trig'],['taken','bool'],['value','any'],['count','num',undefined,{l:'Times taken'}]],
 desc:'A pickup. When the Player touches it, it vanishes with a sparkle and fires Collected, carrying its value. Wire it to a Counter to keep score.',
 on:{reset:c=>{c.st.tk=0;}},
 wb:(c,B,S)=>{if(!c.st.tk)S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,B.w/2+2,B.h/2+2,0,{solid:false}));},
 ws:c=>{const st=c.st,B=c.B;if(st.tk&&+c.get('respawnAfter')>0&&W.now>st.ra){st.tk=0;ring(B.x+B.w/2,B.y+B.h/2,co(c.get('color'),'color'),30);}
  const s=WLD.S.get(c.n.id);if(!s||st.tk)return;for(const o of s.hits)if(o.kind==='hero'){st.tk=1;st.n=(st.n|0)+1;st.ra=W.now+c.get('respawnAfter')*1000;const col=co(c.get('color'),'color');puff(B.x+B.w/2,B.y+B.h/2,{n:16,sp:220,col,mode:'stars',g:200,life:.6,size:4});ring(B.x+B.w/2,B.y+B.h/2,col,40);if(c.get('sound'))sfx('coin',.22);c.fire('collected');break;}},
 val:{taken:c=>!!c.st.tk,value:c=>c.get('value'),count:c=>c.st.n|0},
 ui:{make:()=>mkEl('d-coin','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--cc2',c.get('color'));e.classList.toggle('tk',!!c.st.tk);}}});
dv('SPIKES',{n:'Spikes',w:170,ins:[...GK,['width','num',120],['on','bool',true],['color','color','#d8d2c6'],['popObjects','bool',false,{l:'Pop balls',h:'Also destroys balls and crates that land on it.'}],VIS],
 outs:[['hit','trig'],['hits','num']],
 desc:'A row of spikes. The Player dies on touch (and balls pop too if you want). Turn On off to retract them.',
 wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2+2,B.w/2,B.h/2-1,0,{fr:.2}));},
 ws:c=>{if(!c.get('on'))return;const s=WLD.S.get(c.n.id);if(!s)return;for(const o of s.hits){if(o.kind==='hero'){if(!o.kill){o.kill=1;c.st.n=(c.st.n|0)+1;c.fire('hit');}}else if(c.get('popObjects')){o.dead=1;puff(o.x,o.y,{n:8,sp:160,col:o.color,size:3,life:.4});}}},
 val:{hits:c=>c.st.n|0},
 ui:{make:()=>mkEl('d-spk','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',Math.max(20,c.get('width'))+'px');sty(e,'--sc',c.get('color'));e.classList.toggle('off',!c.get('on'));}}});
dv('ENEMY',{n:'Patroller',w:190,ins:[...GK,['active','bool',true],['range','num',220,{h:'How far it walks back and forth.'}],['speed','num',80],['color','color','#9b7bff'],['stompable','bool',true,{h:'The Player can defeat it by landing on top.'}],['respawn','trig'],VIS],
 outs:[['stomped','trig'],['hitPlayer','trig',undefined,{l:'Hit player'}],['alive','bool'],['x','num']],
 desc:'A little enemy that walks back and forth. Touching it from the side kills the Player; landing on top squashes it.',
 on:{respawn:c=>{c.st.dead=0;c.st.off=0;}},
 wb:(c,B,S)=>{if(c.st.dead)return;const x=B.x+B.w/2+(c.st.off||0),y=B.y+B.h-15;S.push(wBox(c.n.id,x,y,19,15,0,{solid:false}));},
 ws:(c,B,h)=>{const st=c.st;if(st.dead)return;const R=Math.max(0,c.get('range'))/2;st.dir=st.dir||1;if(c.get('active')){st.off=(st.off||0)+st.dir*c.get('speed')*h;if(st.off>R){st.off=R;st.dir=-1;}if(st.off<-R){st.off=-R;st.dir=1;}}
  const x=B.x+B.w/2+st.off,y=B.y+B.h-15;(WLD.ents||(WLD.ents=[])).push({k:'enemy',x,y,col:co(c.get('color'),'color'),f:st.dir,t:W.now});
  const s=WLD.S.get(c.n.id);if(!s)return;for(const o of s.hits){if(o.kind!=='hero'||o.kill)continue;
   if(c.get('stompable')&&o.y+o.r*.3<y-8&&o.vy>-60){st.dead=1;o.vy=-430;puff(x,y,{n:20,sp:220,col:co(c.get('color'),'color'),size:4,life:.55});ring(x,y,'#ffffff',45);if(o.fx!==false)sfx('stomp',.3);c.fire('stomped');break;}
   o.kill=1;c.fire('hitPlayer');}},
 val:{alive:c=>!c.st.dead,x:c=>Math.round(c.st.off||0)},
 ui:{make:()=>mkEl('d-rail','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',Math.max(40,c.get('range')+40)+'px');sty(e,'--ec',c.get('color'));}}});
dv('GOAL',{n:'Goal Flag',w:160,ins:[...GK,['color','color','#44c479'],['reset','trig'],['celebrate','bool',true,{h:'Confetti and a fanfare when reached.'}],VIS],
 outs:[['reached','trig'],['done','bool']],
 desc:'The finish line. When the Player touches the pole, the flag shoots up and Reached fires.',
 on:{reset:c=>{c.st.done=0;}},
 wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,B.w/2,B.h/2,0,{solid:false}));},
 ws:c=>{if(c.st.done)return;const s=WLD.S.get(c.n.id);if(!s)return;for(const o of s.hits)if(o.kind==='hero'){c.st.done=1;c.st.t=W.now;if(c.get('celebrate')){const B=c.B;for(let i=0;i<3;i++)puff(B.x+B.w/2,B.y+10,{n:40,sp:420,mode:'confetti',rainbow:true,g:520,life:1.6,size:6,ang:-Math.PI/2,spread:2.2});sfx('win',.3);}c.fire('reached');break;}},
 val:{done:c=>!!c.st.done},
 ui:{make:()=>mkEl('d-goal','<i></i><b></b>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--gc',c.get('color'));e.classList.toggle('done',!!c.st.done);}}});
dv('CHECKPT',{n:'Checkpoint',w:160,ins:[...GK,['color','color','#3d9bff'],['reset','trig'],VIS],
 outs:[['reached','trig'],['active','bool']],
 desc:'Touch it and the Player respawns here from now on.',
 on:{reset:c=>{c.st.on=0;}},
 wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,B.w/2,B.h/2,0,{solid:false}));},
 ws:c=>{const s=WLD.S.get(c.n.id);if(!s)return;for(const o of s.hits)if(o.kind==='hero'){const pr=root&&(()=>{let f=null;root.each(r=>{if(r.n.id===o.owner)f=r;});return f;})();const B=c.B,p={x:B.x+B.w/2,y:B.y+B.h/2-10};
   if(pr&&(!pr.st.cp||pr.st.cp.x!==p.x||pr.st.cp.y!==p.y)){pr.st.cp=p;if(o.fx!==false){ring(p.x,p.y,co(c.get('color'),'color'),50);sfx('powerup',.2);}}if(!c.st.on){c.st.on=1;c.fire('reached');}}},
 val:{active:c=>!!c.st.on},
 ui:{make:()=>mkEl('d-chk','<i></i><b></b>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--kc',c.get('color'));e.classList.toggle('on',!!c.st.on);}}});
dv('ZONE',{n:'Trigger Zone',w:170,ins:[...GK,['width','num',160],['height','num',120],['detect','text','player',opt('player','objects','anything')],['color','color','#24bfa0'],['showZone','bool',true,{l:'Show zone'}],VIS],
 outs:[['inside','bool'],['entered','trig'],['left','trig'],['count','num']],
 desc:'An invisible area. It tells you when the Player (or any ball and crate) walks in or out. Use it for doors, traps, music and cutscenes.',
 wb:(c,B,S)=>{S.push(wBox(c.n.id,B.x+B.w/2,B.y+B.h/2,B.w/2,B.h/2,0,{solid:false}));},
 ws:c=>{const s=WLD.S.get(c.n.id);const m=c.get('detect');const n=s?[...s.hits].filter(o=>m==='anything'||(m==='player')===(o.kind==='hero')).length:0;if(n&&!c.st.n)c.fire('entered');if(!n&&c.st.n)c.fire('left');c.st.n=n;},
 val:{inside:c=>(c.st.n|0)>0,count:c=>c.st.n|0},
 ui:{make:()=>mkEl('d-zone','<span></span>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'width',Math.max(30,c.get('width'))+'px');sty(e,'height',Math.max(30,c.get('height'))+'px');sty(e,'--zc',c.get('color'));e.classList.toggle('hid',!c.get('showZone'));e.classList.toggle('in',(c.st.n|0)>0);txt(e.firstChild,(c.st.n|0)>0?'inside':'zone');}}});
dv('EMITTER',{n:'Particle Emitter',w:200,ins:[...GK,['burst','trig',undefined,{h:'Throws out one burst.'}],['count','num',24],['rate','num',0,{l:'Stream (per s)',h:'Particles per second, all the time. 0 means bursts only.'}],['mode','text','sparks',opt('sparks','confetti','smoke','stars','ring')],['color','color','#ffd84a'],['rainbow','bool',false],['speed','num',300],['gravity','num',500],['life','num',0.8,{l:'Life (s)'}],['size','num',4],['angle','num',90,{l:'Aim (°)',h:'90 is up.'}],['spread','num',360,{l:'Spread (°)'}],['atX','num',0,{l:'At X',h:'Wire a position here (for example a Player\'s X and Y) to emit there instead of at the emitter.'}],['atY','num',0,{l:'At Y'}],VIS],
 outs:[['emitted','trig']],
 desc:'Fireworks, sparks, smoke, confetti and shockwave rings, live on the board. Wire At X / At Y to make effects follow the Player.',
 on:{burst:c=>{emit(c,Math.max(1,c.get('count')));c.fire('emitted');}},
 ws:(c,B,h)=>{const r=Math.max(0,c.get('rate'));if(!r)return;c.st.acc=(c.st.acc||0)+r*h;const n=Math.floor(c.st.acc);if(n>0){c.st.acc-=n;emit(c,n);}},
 ui:{make:()=>mkEl('d-emit','<i></i>'),upd:(c,e,P)=>{place(c,e,P);sty(e,'--mc',c.get('rainbow')?'#ff5fa8':c.get('color'));}}});
function emit(c,n){const B=c.B||WLD.rects.get(c.n.id);if(!B)return;const wx=c.wired('atX')||c.wired('atY');const x=wx?c.get('atX'):B.x+B.w/2,y=wx?c.get('atY'):B.y+B.h/2,col=co(c.get('color'),'color'),m=c.get('mode');
 if(m==='ring'){ring(x,y,col,Math.max(10,c.get('speed')/3));return;}const sp=+c.get('spread');puff(x,y,{n,sp:c.get('speed'),col,mode:m,g:c.get('gravity'),life:Math.max(.05,c.get('life')),size:c.get('size'),rainbow:c.get('rainbow'),ang:sp>=360?null:ang(c.get('angle')),spread:clamp(sp,0,360)*Math.PI/180});}
def('SFX',{n:'Sound FX',cat:'game',w:170,ins:[['play','trig'],['preset','text','coin',opt(...SFXL)],['volume','num',0.3],['pitch','num',1]],outs:[['played','trig']],
 desc:'Retro game sounds made on the spot: coin, jump, hit, explode, power-up, laser, blip, win, lose and stomp.',on:{play:c=>{sfx(c.get('preset'),c.get('volume'),c.get('pitch'));c.fire('played');}}});
def('CAMERA',{n:'Camera',cat:'game',w:170,ins:[['follow','bool',true,{h:'Keeps the target in the middle of the screen while the machine runs.'}],['x','num',0,{l:'Target X',h:'Leave unwired to follow the first Player.'}],['y','num',0,{l:'Target Y'}],['zoom','num',1],['smooth','num',6,{h:'Higher snaps faster.'}],['shake','trig'],['shakeAmount','num',14,{l:'Shake amount'}],['onlyInPlay','bool',true,{l:'Only in Play',h:'Only takes over the view in Play mode, so you can still edit freely.'}]],outs:[],
 desc:'Moves the view: follows the Player (or any X and Y) and shakes the screen on command.',on:{shake:c=>{CAM.sh=Math.max(CAM.sh,c.get('shakeAmount'));}}});
function heroSVG(o){const r=o.r;return`<rect class="bd" x="${-r}" y="${-r*1.1}" width="${2*r}" height="${2.1*r}" rx="${r*.55}"/><rect class="vz" x="${-r*.15}" y="${-r*.62}" width="${r*1.05}" height="${r*.62}" rx="${r*.3}"/><circle class="ey" cx="${r*.42}" cy="${-r*.32}" r="${r*.16}"/><rect class="ft" x="${-r*.8}" y="${r*.86}" width="${r*.6}" height="${r*.3}" rx="${r*.12}"/><rect class="ft" x="${r*.2}" y="${r*.86}" width="${r*.6}" height="${r*.3}" rx="${r*.12}"/>`;}
function renderEnts(L){let ge=L.querySelector('#went'),gp=L.querySelector('#wpt');const ob=L.querySelector('#wobj');
 if(!ge){ge=svgEl('g',{id:'went'});L.insertBefore(ge,ob);}if(!gp){gp=svgEl('g',{id:'wpt'});L.appendChild(gp);}
 let h='';for(const e of WLD.ents||[]){if(e.k==='enemy'){const b=Math.sin(e.t/90)*1.5,f=e.f>0?1:-1,st=Math.abs(Math.sin(e.t/110));
  h+=`<g transform="translate(${e.x.toFixed(1)} ${e.y.toFixed(1)})"><ellipse cx="0" cy="15" rx="18" ry="3.5" fill="#000" opacity=".28"/><rect x="${-15+st*3}" y="9" width="9" height="6" rx="3" fill="#2a2440"/><rect x="${6-st*3}" y="9" width="9" height="6" rx="3" fill="#2a2440"/>
  <path d="M-18 8 C-18 ${-14+b} 18 ${-14+b} 18 8 Z" fill="${e.col}" stroke="#00000055" stroke-width="1.5"/><g transform="scale(${f} 1)"><circle cx="3" cy="-2" r="4.2" fill="#fff"/><circle cx="11" cy="-2" r="4.2" fill="#fff"/><circle cx="4.5" cy="-1.5" r="2" fill="#16131f"/><circle cx="12.5" cy="-1.5" r="2" fill="#16131f"/><path d="M-1 -8 L7 -5 M15 -8 L8 -5" stroke="#16131f" stroke-width="2" stroke-linecap="round"/></g></g>`;}}
 if(ge._h!==h){ge._h=h;ge.innerHTML=h;}
 let q='';for(const p of WLD.pts){const k=p.t/p.L,a=(1-k).toFixed(2),x=p.x.toFixed(1),y=p.y.toFixed(1);
  if(p.m==='ring')q+=`<circle cx="${x}" cy="${y}" r="${(p.s*(.2+k)).toFixed(1)}" fill="none" stroke="${p.col}" stroke-width="${(5*(1-k)+.5).toFixed(1)}" opacity="${a}"/>`;
  else if(p.m==='smoke')q+=`<circle cx="${x}" cy="${y}" r="${(p.s*(1+k*2)).toFixed(1)}" fill="${p.col}" opacity="${(.5*(1-k)).toFixed(2)}"/>`;
  else if(p.m==='confetti')q+=`<rect x="${-p.s/2}" y="${-p.s/4}" width="${p.s}" height="${p.s/2}" fill="${p.col}" opacity="${Math.min(1,(1-k)*2).toFixed(2)}" transform="translate(${x} ${y}) rotate(${(p.r*57.3%360).toFixed(0)}) scale(1 ${Math.cos(p.r*1.7).toFixed(2)})"/>`;
  else if(p.m==='stars'){const s=p.s*(1-k*.5);q+=`<path d="M0 ${-s*1.6}L${s*.4} ${-s*.4}L${s*1.6} 0L${s*.4} ${s*.4}L0 ${s*1.6}L${-s*.4} ${s*.4}L${-s*1.6} 0L${-s*.4} ${-s*.4}Z" fill="${p.col}" opacity="${a}" transform="translate(${x} ${y}) rotate(${(p.r*20%90).toFixed(0)})"/>`;}
  else{const s=(p.s*(1-k*.7)).toFixed(1);q+=`<circle cx="${x}" cy="${y}" r="${(s*2.6)}" fill="${p.col}" opacity="${(.18*(1-k)).toFixed(2)}"/><circle cx="${x}" cy="${y}" r="${s}" fill="${p.col}" opacity="${a}"/>`;}}
 gp.innerHTML=q;}
const CAM={sh:0,saved:null};let playing=false;
function camStep(dt){if(!root||editing)return;let cam=null;root.each(r=>{if(!cam&&r.d.id==='CAMERA')cam=r;});
 if(cam&&!get(cam,'follow'))cam=null;if(cam&&get(cam,'onlyInPlay')&&!playing)cam=null;if(!cam&&!playing){CAM.sh=0;return;}
 let tx,ty;if(cam&&(cam.iw.x||cam.iw.y)){tx=get(cam,'x');ty=get(cam,'y');}else{const h=heroes()[0];if(!h)return;tx=h.x;ty=h.y-40;}
 const z=(cam?clamp(get(cam,'zoom'),.3,2.5):(PR.pz||1))*clamp(stage.clientWidth/1000,.6,1),k=1-Math.exp(-(cam?Math.max(.5,get(cam,'smooth')):6)*dt/1000),r=stage.getBoundingClientRect();
 view.z+=(z-view.z)*k;const gx=r.width/2-tx*view.z,gy=r.height/2-ty*view.z;view.x+=(gx-view.x)*k;view.y+=(gy-view.y)*k;
 if(CAM.sh>.2){view.x+=(Math.random()-.5)*CAM.sh;view.y+=(Math.random()-.5)*CAM.sh;CAM.sh*=Math.exp(-dt/90);}setView();}
function setPlay(v){if(v===playing)return;playing=v;document.body.classList.toggle('play',v);const b=$('#bPlay');if(b){b.textContent=v?'Exit play':'Play';b.classList.toggle('on',v);}
 if(v){CAM.saved={...view};sel.clear();selW=null;selR=null;renderNodes();renderWires();renderInsp();closeQA&&closeQA();setRun(true);keysOn=true;$('#dFocus').classList.toggle('on',true);toast(heroes().length||G.nodes.some(n=>n.type==='PLAYER')?(isTouchUI()?'Play mode: use the buttons to run and jump. Tap Exit play to leave.':'Play mode: arrows or A/D to move, Space to jump. Esc leaves.'):'Play mode. Add a Player from Game kit to run around. Esc leaves.');}
 else{keysOn=false;$('#dFocus').classList.toggle('on',false);KH.clear();if(CAM.saved){view=CAM.saved;setView();}}}
for(const k of ['PLAYER','COIN','SPIKES','ENEMY','GOAL','CHECKPT','ZONE','EMITTER'])D[k].cat='game';

def('UIBAR',{n:'UI Progress Bar',cat:'ui',ins:[...UIC,...XY(10,10),['w','num',180],['h','num',14],['value','num',0.5,{h:'0 is empty, 1 is full.'}],['color','color','#8fe35a'],VIS],outs:[],desc:'A bar that fills from 0 to 1.',
 ui:{make:()=>{const e=document.createElement('div');e.className='u-bar';e.innerHTML='<i></i>';return e;},upd:(c,e,P)=>{place(c,e,P);sty(e.firstChild,'width',clamp(c.get('value'),0,1)*100+'%');sty(e.firstChild,'background',c.get('color'));}}});
def('UICON',{n:'UI Console',cat:'ui',ins:[...UIC,...XY(10,10),['w','num',300],['h','num',150],['text','text','',{h:'The line to add when Log fires.'}],['log','trig'],['clear','trig'],['color','color','#8fe35a'],['maxLines','num',100,{l:'Max lines'}],VIS],outs:[['lines','num'],['all','text',undefined,{l:'All text'}]],
 desc:'A scrolling text log on the display.',on:{log:c=>{(c.st.l=c.st.l||[]).push(c.get('text'));const m=Math.max(1,c.get('maxLines')|0);while(c.st.l.length>m)c.st.l.shift();c.st.d=1;},clear:c=>{c.st.l=[];c.st.d=1;}},
 val:{lines:c=>(c.st.l||[]).length,all:c=>(c.st.l||[]).join('\n')},
 ui:{make:()=>{const e=document.createElement('div');e.className='u-con';return e;},upd:(c,e,P)=>{place(c,e,P);sty(e,'color',c.get('color'));if(c.st.d||e._n===undefined){c.st.d=0;e._n=1;e.textContent=(c.st.l||[]).join('\n');e.scrollTop=e.scrollHeight;}}}});

// ---------- computer
def('SCRIPT',{n:'Script',cat:'comp',w:250,ins:[['run','trig'],['reset','trig'],['a','num'],['b','num'],['t','text'],['code','text','clear\nprint "Hello World!"\nprint "a + b = " + (a + b)\nout a + b',{a:1}]],
 outs:[['out','text'],['num','num'],['emit','trig'],['done','trig'],['error','bool'],['errText','text',undefined,{l:'Error text'}]],x:{h:118,html:n=>`<div class="codep">${hl(n.p.code??D.SCRIPT.ins[5].d)}</div>`},
 desc:'Runs a small script each time Run fires. See Help for the commands.',
 on:{run:c=>{const st=c.st;st.vars=st.vars||{};st.runs=(st.runs|0)+1;const src=c.get('code');let em=0;
   try{if(st.src!==src){st.prog=parseScript(src);st.src=src;}const env={vars:st.vars,a:c.get('a'),b:c.get('b'),t:c.get('t'),runs:st.runs,txt:st.txt||'',num:st.num||0,emit:()=>em++};runScript(st.prog,env);st.txt=env.txt;st.num=env.num;st.err='';}catch(e){st.err=e.message;st.src=null;}
   bump();for(let k=0;k<em&&k<100;k++)c.fire('emit');if(!st.err)c.fire('done');},reset:c=>{c.st.vars={};c.st.txt='';c.st.num=0;c.st.err='';c.st.runs=0;}},
 val:{out:c=>c.st.txt||'',num:c=>c.st.num||0,error:c=>!!c.st.err,errText:c=>c.st.err||''}});
let AC=null;
def('BEEP',{n:'Beeper',cat:'comp',w:140,ins:[['play','trig'],['freq','num',440,{l:'Pitch (Hz)'}],['ms','num',150,{l:'Length (ms)'}],['volume','num',0.2],['wave','text','square',opt('sine','square','sawtooth','triangle')]],outs:[['played','trig']],desc:'Plays a tone.',
 on:{play:c=>{try{AC=AC||new (window.AudioContext||window.webkitAudioContext)();const o=AC.createOscillator(),g=AC.createGain();o.type=c.get('wave');o.frequency.value=clamp(c.get('freq'),20,20000);g.gain.value=clamp(c.get('volume'),0,1);o.connect(g).connect(AC.destination);const t=AC.currentTime;o.start(t);g.gain.setValueAtTime(g.gain.value,t+Math.max(.01,c.get('ms')/1000)-.01);g.gain.linearRampToValueAtTime(0,t+Math.max(.01,c.get('ms')/1000));o.stop(t+Math.max(.01,c.get('ms')/1000)+.02);}catch(e){}c.fire('played');}}});
// ---------- chips & notes
const CT=opt('trig','bool','num','text','color','any');
def('CIN',{n:'Chip Input',cat:'chip',w:150,cfg:[['name','text','in'],['type','text','bool',CT]],io:n=>({outs:norm([['out',n.p.type||'bool',undefined,{l:n.p.name||'in'}]])}),desc:'Inside a chip: becomes an input socket on the chip node.',
 val:{out:c=>{const h=c.r.inst.host;return h?get(h,c.n.p.name||'in'):undefined;}}});
def('COUT',{n:'Chip Output',cat:'chip',w:150,cfg:[['name','text','out'],['type','text','bool',CT]],io:n=>({ins:norm([['in',n.p.type||'bool',undefined,{l:n.p.name||'out'}]])}),desc:'Inside a chip: becomes an output socket on the chip node.',
 on:{in:c=>{const h=c.r.inst.host;if(h)fire(h,c.n.p.name||'out');}}});
def('REGION',{n:'Region',cat:'misc',w:0,desc:'A resizable coloured area with a title, for organising nodes. Drag its title bar to move it with the nodes inside.'});
def('NOTE',{n:'Note',cat:'misc',w:220,cfg:[['text','text','Write a note here.',{a:1}]],x:{h:n=>Math.min(600,16+15*String(n.p.text??'').split('\n').reduce((a,l)=>a+Math.max(1,Math.ceil(l.length/25)),0)*18/15),html:n=>`<div class="note">${esc(n.p.text??'Write a note here.')}</div>`},desc:'A note for yourself. Does nothing.'});
function hl(src){return String(src).split('\n').slice(0,7).map(line=>{const s=stripC(line),com=line.slice(s.length);
 return s.split(/("(?:[^"\\]|\\.)*"|\b\d+\b|\b[a-z]+\b)/).map(p=>/^"/.test(p)?`<span class="s">${esc(p)}</span>`:/^\d+$/.test(p)?`<span class="n">${p}</span>`:KW.has(p)?`<span class="k">${p}</span>`:esc(p)).join('')+(com?`<span class="c">${esc(com)}</span>`:'');}).join('\n');}

/* ======================= CHIP DEFS ======================= */
const chipCache={};
const byY=(a,b)=>a.y-b.y||a.x-b.x;
function chipDef(ch){if(chipCache[ch.id])return chipCache[ch.id];const g=ch.g,ci=g.nodes.filter(n=>n.type==='CIN').sort(byY),cu=g.nodes.filter(n=>n.type==='COUT').sort(byY);
 const d={id:'X:'+ch.id,n:ch.name,cat:'chip',w:180,desc:'Your chip. Open it to change what is inside.',chip:ch,cfg:[],val:{},on:{},
  ins:ci.map(n=>S(n.p.name||'in',n.p.type||'bool')),outs:cu.map(n=>S(n.p.name||'out',n.p.type||'bool'))};
 for(const n of ci)if((n.p.type||'bool')==='trig')d.on[n.p.name||'in']=c=>{const s=c.st.sub,r=s&&s.R.get(n.id);if(r)fire(r,'out');};
 for(const n of cu)if((n.p.type||'bool')!=='trig')d.val[n.p.name||'out']=c=>{const s=c.st.sub,r=s&&s.R.get(n.id);return r?get(r,'in'):undefined;};
 return chipCache[ch.id]=d;}
function getDef(n){if(n.type.startsWith('X:')){const ch=P.chips[n.type.slice(2)];return ch?chipDef(ch):null;}return D[n.type]||null;}
function ioOf(n,d){const x=d.io?d.io(n):{};const ins=x.ins||d.ins,outs=x.outs||d.outs;return{ins,outs,im:Object.fromEntries(ins.map(s=>[s.k,s])),om:Object.fromEntries(outs.map(s=>[s.k,s]))};}

/* ======================= RUNTIME ======================= */
const W={vars:{},lists:{},stamp:1,depth:0,q:[],now:0,run:true,loop:0};
const bump=()=>{W.stamp++;};
class Inst{constructor(g,host,prev,depth=0){this.g=g;this.host=host;this.R=new Map();
 for(const n of g.nodes){if(n.off)continue;const d=getDef(n);if(!d)continue;const o=prev&&prev.get(n.id);const r={n,d,io:ioOf(n,d),st:o&&o.d===d?o.st:{},iw:{},ow:{},memo:{},ms:0,last:{},busy:{},inst:this,fl:{}};r.c=mkc(r);this.R.set(n.id,r);}
 for(const w of g.wires){const a=this.R.get(w.f[0]),z=this.R.get(w.t[0]);if(!a||!z||!a.io.om[w.f[1]]||!z.io.im[w.t[1]])continue;if(!z.iw[w.t[1]])z.iw[w.t[1]]=[a,w.f[1],w];(z.iwl||(z.iwl={}))[w.t[1]]=[...(z.iwl&&z.iwl[w.t[1]]||[]),[a,w.f[1],w]];(a.ow[w.f[1]]||(a.ow[w.f[1]]=[])).push([z,w.t[1],w]);}
 for(const r of this.R.values()){if(!r.st.__i){r.st.__i=1;try{r.d.init&&r.d.init(r.c);}catch(e){}}if(r.d.chip&&depth<12)r.st.sub=new Inst(r.d.chip.g,r,r.st.sub&&r.st.sub.R,depth+1);}}
 frame(dt){for(const r of this.R.values()){if(r.d.frame){bump();try{r.d.frame(r.c,dt);}catch(e){}}if(r.st.sub)r.st.sub.frame(dt);}}
 each(f){for(const r of this.R.values()){f(r);if(r.st.sub)r.st.sub.each(f);}}}
function mkc(r){return{r,n:r.n,get st(){return r.st;},get:k=>get(r,k),fire:k=>fire(r,k),wired:k=>!!r.iw[k]};}
function get(r,k){const s=r.io.im[k];if(!s)return undefined;const ov=r.st.__ov;if(ov&&k in ov)return co(ov[k],s.t);const w=r.iw[k];let v;if(w&&s.t==='bool'&&r.iwl&&r.iwl[k].length>1)return r.iwl[k].some(x=>co(pull(x[0],x[1]),'bool'));if(w)v=pull(w[0],w[1]);else v=r.n.p&&k in r.n.p?r.n.p[k]:s.d;return co(v,s.t);}
function pull(r,k){if(r.ms!==W.stamp){r.memo={};r.ms=W.stamp;}if(k in r.memo)return r.memo[k];if(r.busy[k])return r.last[k];const f=r.d.val[k];let v;if(f){r.busy[k]=1;try{v=f(r.c);}catch(e){v=undefined;}r.busy[k]=0;}r.memo[k]=v;r.last[k]=v;return v;}
function fire(r,k){r.fl[k]=performance.now();const L=r.ow[k];if(!L)return;if(W.depth>300){W.loop=performance.now();return;}W.depth++;try{for(const[z,ik,w]of L){w._t=performance.now();bump();const h=z.d.on[ik];if(h)try{h(z.c);}catch(e){}}}finally{W.depth--;}}
function varInit(nm){let v=0;root&&root.each(r=>{if(r.d.id==='VAR'&&get(r,'name')===nm)v=get(r,'initial');});return v;}
function setVar(nm,v){W.vars[nm]=v;bump();root.each(r=>{if(r.d.id==='VAR'&&get(r,'name')===nm)fire(r,'changed');});}
let root=null;
function rebuild(){const old=root;root=new Inst(P.g,null,old&&old.R);if(old&&W.q.length){const m=new Map();root.each(r=>m.set(r.n.id,r));W.q=W.q.map(q=>({...q,r:m.get(q.r.n.id)})).filter(q=>q.r);}}
function resetMachine(){envReset();worldReset();W.vars={};W.radio={};W.lists={};W.q=[];W.loop=0;root=null;rebuild();UIE.forEach(e=>e.remove());UIE.clear();bump();root.each(r=>{if(r.d.id==='START')fire(r,'go');});}

/* ======================= DISPLAY ======================= */
const dscr=$('#dscr'),UIE=new Map(),POPD=new Map();let popWin=null;
function renderUI(){const dh=$('#disp').hidden&&!popWin;bump();const seen=new Set();const RQ=[];
 for(const r of root.R.values()){const u=r.d.ui;if(!u)continue;const id=r.n.id;
  if(isBoardDev(r.d)){const nd=editing?null:nodesEl.querySelector(`[data-id="${id}"] .devhost`);const pp=POPD.get(id);if(!nd&&!pp)continue;seen.add(id);let e=UIE.get(id);if(!e){e=u.make(id);e.classList.add('u');e._id=id;UIE.set(id,e);}
   const hh=pp?popSync(id,pp,r):nd;if(e.parentNode!==hh)hh.appendChild(e);try{u.upd(r.c,e,{board:true});}catch(err){}
   if(nd)popHold(nd,id,!!pp);
   if(pp){if(nd)RQ.push([id,nd]);continue;}
   RQ.push([id,e]);
   const n=byId(id);if(n){const L=layout.get(id),bw=Math.ceil(e.offsetWidth)+20,bh=Math.ceil(e.offsetHeight)+8;const nw=bw>r.d.w?bw:0;if(L&&(Math.abs((n.bw||0)-nw)>3||Math.abs((n.bh||80)-bh)>3)){n.bw=nw;n.bh=bh;rerenderNode(n);renderWires();}}continue;}
  if(dh)continue;seen.add(id);let e=UIE.get(id);if(!e){e=u.make(id);e.classList.add('u');e._id=id;UIE.set(id,e);}
  const pid=co(get(r,'parent'),'ui');let host=dscr,flow=false;if(pid&&pid!==id){const pe=UIE.get(pid),pr=root.R.get(pid);if(pe&&pr&&pr.d.id==='UIPANEL'&&!e.contains(pe)){host=pe._box;flow=get(pr,'layout')!=='free';}}
  if(e.parentNode!==host)host.appendChild(e);try{u.upd(r.c,e,{flow});}catch(err){}}
 const RR=new Map();for(const[id,e]of RQ){const n=byId(id);if(!n||n.min)continue;let ox=0,oy=0,el=e;while(el&&!el.classList.contains('node')){ox+=el.offsetLeft;oy+=el.offsetTop;el=el.offsetParent;}if(el)RR.set(id,{x:n.x+ox,y:n.y+oy,w:e.offsetWidth,h:e.offsetHeight});}WLD.rects=RR;
 for(const[id,e]of UIE)if(!seen.has(id)){if(!dh||isBoardDev(RT(id)?.d)){e.remove();UIE.delete(id);}}
 for(const id of [...POPD.keys()])if(!root.R.has(id))devBack(id,true);}
let keysOn=false;
const keyName=e=>e.code==='Space'?'Space':e.key.length===1?e.key.toUpperCase():e.key;
function keyEv(e,down){const k=keyName(e);let hit=GAMEKEYS.has(e.code)&&root&&(()=>{let f=false;root.each(r=>{if(r.d.id==='PLAYER')f=true;});return f;})();root.each(r=>{if(r.d.id!=='KEY')return;const want=String(get(r,'key')).trim();if(want.toUpperCase()!==k.toUpperCase()&&want!==e.code)return;hit=true;if(down&&r.st.h)return;r.st.h=down?1:0;bump();fire(r,down?'pressed':'released');});return hit;}

/* ======================= PROJECT & SAVE ======================= */
const KEY='signal-foundry-sandbox-v2',SLOTS='signal-foundry-slots-v2',PREF='signal-foundry-prefs-v2';
let P=null,PR={tt:1,disp:{x:null,y:null,w:500,h:360,hidden:false}};
try{const x=JSON.parse(localStorage.getItem(PREF));if(x)PR=Object.assign(PR,x);}catch(e){}
if((PR.tv|0)<5){PR.theme='scifi';PR.tv=5;}
const THEMES=[
 {id:'scifi',n:'Studio',d:'Ivory hardware modules over a dark graphite workbench.',pv:['#1d1c1a','#fbf9f4','#ff5b23','#3d9bff','#44c479']},
 {id:'night',n:'Studio Night',d:'The same studio with the lights down: warm charcoal cards.',pv:['#161513','#312f2a','#ff5b23','#3d9bff','#44c479']},
 {id:'glass',n:'Glass',d:'Frosted glass panes over a slow, glowing aurora.',pv:['#0b1430','#ffffff26','#7cdcff','#ff7ac8','#6ef0a5']},
 {id:'play',n:'Playground',d:'Bright, bubbly and chunky. Big rounded buttons and candy colours.',pv:['#8fd3ff','#ffffff','#ff3ea5','#ffc61a','#00a8ff']},
 {id:'synth',n:'Synthwave',d:'Neon pink and cyan over a sunset grid.',pv:['#140726','#2a1450','#ff4fd8','#00f0ff','#ffe74c']},
 {id:'blue',n:'Blueprint',d:'White ink on an engineer\'s drafting sheet.',pv:['#0b3d91','#0f4fae','#ffffff','#ffd180','#ccff90']},
 {id:'work',n:'Workbench',d:'Flat and calm: grey cards, soft colour-tinted headers, plain readable text.',pv:['#202020','#353535','#8ab4f8','#e8a65a','#8fcf6a']},
 {id:'term',n:'Terminal',d:'Green phosphor on black, with scanlines.',pv:['#000000','#041206','#39ff6a','#ffb000','#1a6b28']}];
function applyTheme(){const t=THEMES.some(x=>x.id===PR.theme)?PR.theme:'scifi';if(t==='scifi')delete document.documentElement.dataset.theme;else document.documentElement.dataset.theme=t;}
applyTheme();
let svT=0;const save=()=>{clearTimeout(svT);svT=setTimeout(()=>{try{localStorage.setItem(KEY,JSON.stringify(P));localStorage.setItem(PREF,JSON.stringify(PR));}catch(e){}},300);};
const slots=()=>{try{return JSON.parse(localStorage.getItem(SLOTS))||{};}catch(e){return{};}};
const setSlots=s=>{try{localStorage.setItem(SLOTS,JSON.stringify(s));}catch(e){}};
function mk(){const g={nodes:[],wires:[]};const N=(type,x,y,p={},label)=>{const n={id:uid(),type,x,y,p};if(label)n.label=label;g.nodes.push(n);return n;};const L=(a,ak,z,zk)=>g.wires.push({id:uid(),f:[a.id,ak],t:[z.id,zk]});return{g,N,L};}
const EX={
 starter:{name:'Ball Sorting Factory',make(){const{g,N,L}=mk();g.regions=[];const R=(title,color,x,y,w,h)=>g.regions.push({id:uid(),title,color,x,y,w,h});
  R('1  Control room','#ff9431',-780,-40,680,1120);
  R('2  Ball factory','#3d9bff',-60,-40,920,1120);
  R('3  Sorting and counting','#44c479',900,-40,780,1120);
  R('4  Batch control','#f0c43c',-780,1140,1140,760);
  R('5  Status lights','#e0559b',400,1140,760,760);
  R('6  Dashboard (the Display)','#9b7bff',1200,1140,1000,760);
  // 1 control room
  N('NOTE',-750,20,{text:'CONTROL ROOM\nThe POWER lever and SPEED knob run the whole factory.\n\nThe AND gate lets the Clock tick only while power is on AND the batch is not finished yet (region 4 sends "Not Q" back here).\n\nEvery Clock tick makes one ball in region 2.'});
  const pw=N('LEVER',-750,380,{label:'POWER',color:'#44c479',initial:true});
  const kn=N('KNOB',-520,380,{label:'SPEED',min:1,max:10,step:1,color:'#ff9431',initial:4});
  const mp=N('MAP',-750,700,{inMin:1,inMax:10,outMin:1600,outMax:250},'Speed to interval');L(kn,'value',mp,'x');
  const an=N('AND',-520,700,{},'Allowed to run?');L(pw,'on',an,'a');
  const ck=N('CLOCK',-330,700,{},'Factory clock');L(mp,'out',ck,'interval');L(an,'out',ck,'enabled');
  // 2 ball factory
  N('NOTE',-30,20,{text:'BALL FACTORY\nEach tick rolls a Random 0 or 1. A 1 makes an orange ball (good), a 0 makes a blue one (reject).\n\nThe Dropper carries that number as the ball\'s value, so region 3 can read it when the ball lands.\n\nBalls roll down the ramp onto the conveyor.'});
  const rn=N('RANDOM',-30,380,{min:0,max:1,whole:true},'Good or reject?');L(ck,'tick',rn,'roll');
  const c1=N('COMPARE',-30,620,{op:'=',b:1},'Is it good?');L(rn,'value',c1,'a');
  const ch=N('CHOOSE',-30,780,{ifOff:'#3d9bff',ifOn:'#ff9431'},'Ball colour');L(c1,'out',ch,'cond');
  const dr=N('DROPPER',300,20,{size:12});L(rn,'rolled',dr,'drop');L(rn,'value',dr,'value');L(ch,'out',dr,'color');
  const rp=N('PLATFORM',300,290,{width:360,angle:-12},'Ramp');
  const cv=N('CONVEY',690,500,{speed:110,length:300},'Main belt');
  // 3 sorting
  N('NOTE',930,20,{text:'SORTING AND COUNTING\nThe Collector swallows every ball and reports its value.\n\nA Branch checks the value: good balls go to the Good counter, rejects to the Reject counter.\n\nBoth counts feed region 4 (is the batch done?) and region 6 (the dashboard).'});
  const bn=N('BIN',940,760,{width:130,height:80});
  const c2=N('COMPARE',1200,300,{op:'=',b:1},'Good ball?');L(bn,'value',c2,'a');
  const br=N('BRANCH',1200,480,{},'Sort');L(bn,'collected',br,'in');L(c2,'out',br,'cond');
  const gd=N('COUNTER',1420,300,{max:999},'Good');L(br,'yes',gd,'inc');
  const rj=N('COUNTER',1420,640,{max:999},'Rejects');L(br,'no',rj,'inc');
  // 4 batch control
  N('NOTE',-750,1200,{text:'BATCH CONTROL\nA batch is done when the Good count reaches the goal.\n\nEdge Detect turns that moment into one pulse, which sets the SR Latch (the factory\'s memory). The latch stops the clock in region 1 and lights region 5.\n\nNEW BATCH (here or on the Display) resets everything.'});
  const gl=N('NUM',-500,1200,{value:12},'Goal');
  const c3=N('COMPARE',-500,1340,{op:'≥'},'Reached goal?');L(gd,'value',c3,'a');L(gl,'out',c3,'b');L(gl,'out',gd,'max');
  const ed=N('EDGE',-260,1340,{},'Just finished');L(c3,'out',ed,'in');
  const la=N('SRL',-40,1340,{},'Batch done');L(ed,'rise',la,'set');L(la,'nq',an,'b');
  const bp=N('BEEP',-40,1540,{freq:660,ms:250},'Done chime');L(ed,'rise',bp,'play');
  const ab=N('ARCADE',-500,1560,{label:'NEW',color:'#f0c43c'},'New batch');
  const ny=N('ANY',-260,1560,{},'Any reset');L(ab,'pressed',ny,'a');L(ny,'out',la,'reset');L(ny,'out',gd,'reset');L(ny,'out',rj,'reset');
  // 5 status lights
  N('NOTE',430,1200,{text:'STATUS LIGHTS\nTwo Select nodes pick the traffic light state: red when power is off, green while running, amber when the batch is done.\n\nThe lamp glows when the latch is set, and the big display shows the Good count.'});
  const s1=N('CHOOSE',690,1200,{ifOff:2,ifOn:3},'Done? amber : green');L(la,'q',s1,'cond');
  const s2=N('CHOOSE',690,1400,{ifOff:0},'Powered? : red');L(pw,'on',s2,'cond');L(s1,'out',s2,'ifOn');
  const tl=N('TRAFFIC',930,1200,{size:30});L(s2,'out',tl,'state');
  const lp=N('LAMP',690,1600,{color:'#44c479',range:260},'Batch lamp');L(la,'q',lp,'on');
  const sg=N('SEG7',430,1620,{digits:3,size:44,color:'#ff9431'},'Good count');L(gd,'value',sg,'value');
  // 6 dashboard
  N('NOTE',1230,1200,{text:'DASHBOARD\nThese UI nodes build the panel you see in the Display window: a status line, the counts, a progress bar toward the goal and a NEW BATCH button.\n\nThe button feeds the same Any Trigger as the arcade button in region 4.'});
  const pn=N('UIPANEL',1480,1200,{title:'FACTORY',x:16,y:16,w:360,h:210,layout:'column',gap:10});
  const t1=N('CHOOSE',1480,1420,{ifOff:'Running',ifOn:'Batch complete!'},'Status text');L(la,'q',t1,'cond');
  const t2=N('CHOOSE',1480,1580,{ifOff:'Paused'},'Paused?');L(pw,'on',t2,'cond');L(t1,'out',t2,'ifOn');
  const l1=N('UILBL',1960,1200,{size:22,bold:true,color:'#f3f0e9'},'Status');L(pn,'ui',l1,'parent');L(t2,'out',l1,'text');
  const fm=N('FORMAT',1720,1420,{template:'Good {a} of {b}   ·   Rejects {c}'},'Counts');L(gd,'value',fm,'a');L(gl,'out',fm,'b');L(rj,'value',fm,'c');
  const l2=N('UILBL',1960,1420,{size:15,color:'#d3cdc2'},'Counts');L(pn,'ui',l2,'parent');L(fm,'out',l2,'text');
  const dv=N('MATH',1720,1620,{op:'÷'},'Progress');L(gd,'value',dv,'a');L(gl,'out',dv,'b');
  const pb=N('UIBAR',1960,1600,{w:320,h:16,color:'#44c479'});L(pn,'ui',pb,'parent');L(dv,'out',pb,'value');
  const nb=N('UIBTN',1720,1200,{text:'New batch',w:140,h:36,color:'#ff5b23',textColor:'#ffffff'});L(pn,'ui',nb,'parent');L(nb,'pressed',ny,'b');
  return{v:2,name:'Ball Sorting Factory',g,chips:{},disp:{bg:'#0c0c0b'}};}},
 runner:{name:'Coin Runner (v6 game)',make(){const{g,N,L}=mk();g.regions=[];const R=(title,color,x,y,w,h)=>g.regions.push({id:uid(),title,color,x,y,w,h});
  const O={PLAYER:[68,278],COIN:[60,138],SPIKES:[10,118],ENEMY:[10,118],GOAL:[57,98],CHECKPT:[65,78],ZONE:[10,138],EMITTER:[82,58],BUMPER:[40,78],TEXTSCR:[20,58]};
  const A=(t,x,y,p,l)=>N(t,x-O[t][0],y-O[t][1],p||{},l);const PL=(x,y,w,l,p)=>N('PLATFORM',x-(w>200?10:(220-w)/2),y-98,Object.assign({width:w,thick:16,color:'#8d877c'},p||{}),l);
  R('Level: press Play to run it','#ff6f61',-60,-40,2720,860);
  // level geometry (platforms first so pickups draw on top)
  const p1=PL(0,600,640,'Start ground'),p2=PL(820,600,420,'Enemy ledge'),lift=PL(1290,600,150,'Lift',{color:'#3d9bff'}),p4=PL(1480,380,460,'High ledge'),p5=PL(2000,600,500,'Bounce yard'),p6=PL(2250,250,300,'Summit',{color:'#44c479'});
  const pl=A('PLAYER',60,480,{color:'#ff5b23'},'Player');
  A('TEXTSCR',230,300,{text:'Arrows or A / D to run  ·  Space to jump',font:1,size:15,bold:true,color:'#f3f0e9',bg:'#24221ecc',width:320,align:'center'},'Sign');
  const coins=[[200,550],[360,550],[520,550],[1015,470],[1560,330],[1720,330],[1880,330]].map(([x,y],i)=>A('COIN',x,y,{},'Coin '+(i+1)));
  const pit=A('SPIKES',630,742,{width:200},'Pit spikes');
  const en=A('ENEMY',880,566,{range:260,speed:90,color:'#9b7bff'},'Patroller');
  const osc=N('OSC',1290,700,{freq:.22,amp:110,offset:-110},'Lift motion');L(osc,'value',lift,'moveY');
  const zn=A('ZONE',1250,330,{width:220,height:270,showZone:false},'Lift zone');
  const hint=A('TEXTSCR',1020,250,{font:1,size:14,bold:true,color:'#7cc0ff',bg:'#24221ecc',width:220,align:'center'},'Lift hint');
  const hc=N('CHOOSE',1010,700,{ifOff:'Lift ahead',ifOn:'Ride the lift up!'},'Show hint?');L(zn,'inside',hc,'cond');L(hc,'out',hint,'text');
  const cp=A('CHECKPT',1500,310,{},'Checkpoint');
  const bmp=A('BUMPER',2060,584,{auto:true,power:980,width:90,color:'#ff6f61'},'Bouncer');
  const sp2=A('SPIKES',2190,582,{width:200},'Yard spikes');
  const gl=A('GOAL',2480,130,{},'Goal');
  const fw=A('EMITTER',2600,190,{mode:'sparks',rainbow:true,speed:650,gravity:520,angle:90,spread:50,life:1.2,size:4},'Fireworks');
  // logic
  R('Score: coins and stomps','#f0c43c',-60,1000,860,640);
  N('NOTE',-30,1060,{text:'SCORE\nEvery coin fires Collected into one Counter. Stomping the Patroller counts too.\n\nMath nodes turn those counts into points: coins x 100 plus stomps x 250.'});
  const cc=N('COUNTER',240,1060,{max:999},'Coins');coins.forEach(k=>L(k,'collected',cc,'inc'));
  const sc=N('COUNTER',240,1340,{max:999},'Stomps');L(en,'stomped',sc,'inc');
  const m1=N('MATH',500,1060,{op:'×',b:100},'Coin points');L(cc,'value',m1,'a');const m2=N('MATH',500,1220,{op:'×',b:250},'Stomp points');L(sc,'value',m2,'a');
  const sum=N('MATH',500,1380,{op:'+'},'Score');L(m1,'out',sum,'a');L(m2,'out',sum,'b');
  R('Lives and game over','#ef4a3e',840,1000,860,640);
  N('NOTE',870,1060,{text:'LIVES\nThe Player\'s Died output takes a life. At zero, the Counter fires Hit min, which sets the Game over latch.\n\nThe latch\'s Not Q feeds the Player\'s Auto respawn, so it stays down once the game is over. A Camera shakes on every death.'});
  const lv=N('COUNTER',1130,1060,{start:3,max:3,min:0},'Lives');L(pl,'died',lv,'dec');
  const go=N('SRL',1380,1060,{},'Game over');L(lv,'hitMin',go,'set');L(go,'nq',pl,'autoRespawn');
  const cam=N('CAMERA',1130,1340,{zoom:1.1,shakeAmount:16},'Camera');L(pl,'died',cam,'shake');
  const ls=N('SFX',1380,1340,{preset:'lose'},'Lose sound');L(lv,'hitMin',ls,'play');
  R('Winning and the clock','#44c479',1740,1000,920,640);
  N('NOTE',1770,1060,{text:'WINNING\nTouching the Goal Flag sets the Win latch, starts the fireworks stream and stops the Stopwatch.\n\nThe clock starts with On Start and on every restart.'});
  const st=N('START',2040,1060,{},'On Start');const tm=N('TIMER',2040,1220,{},'Run clock');L(st,'go',tm,'start');
  const wn=N('SRL',2290,1060,{},'Win');L(gl,'reached',wn,'set');L(gl,'reached',tm,'stop');L(lv,'hitMin',tm,'stop');
  const fr=N('CHOOSE',2290,1240,{ifOff:0,ifOn:40},'Fireworks rate');L(wn,'q',fr,'cond');L(fr,'out',fw,'rate');
  R('Restart','#3d9bff',-60,1680,1100,620);
  N('NOTE',-30,1740,{text:'RESTART\nThe Restart button on the Display and the R key both fire one Any Trigger. It puts every coin back, revives the Patroller, resets the checkpoint, goal, counters and latches, and respawns the Player at the start.'});
  const kr=N('KEY',240,1740,{key:'R'},'R key');const any=N('ANY',480,1740,{},'Restart');L(kr,'pressed',any,'a');
  [[pl,'respawn'],[en,'respawn'],[gl,'reset'],[cp,'reset'],[cc,'reset'],[sc,'reset'],[lv,'reset'],[go,'reset'],[wn,'reset'],[tm,'reset'],[tm,'start']].forEach(([n,k])=>L(any,'out',n,k));coins.forEach(k=>L(any,'out',k,'reset'));
  R('HUD on the Display','#9b7bff',1080,1680,1580,620);
  N('NOTE',1110,1740,{text:'HUD\nThese UI nodes draw the score bar in the Display window. Select chains pick the status line: game over, you win, or the goal.'});
  const pn=N('UIPANEL',1380,1740,{title:'COIN RUNNER',x:12,y:12,w:380,h:150,layout:'column',gap:8});
  const s1=N('CHOOSE',1640,1740,{ifOff:'Grab the coins and reach the flag',ifOn:'You win!'},'Won?');L(wn,'q',s1,'cond');
  const s2=N('CHOOSE',1640,1900,{ifOn:'Game over: press R'},'Game over?');L(go,'q',s2,'cond');L(s1,'out',s2,'ifOff');
  const l1=N('UILBL',2140,1740,{size:18,bold:true,color:'#f3f0e9'},'Status');L(pn,'ui',l1,'parent');L(s2,'out',l1,'text');
  const fm=N('FORMAT',1900,1900,{template:'Score {a}   ·   Lives {b}   ·   {c}s'},'HUD text');L(sum,'out',fm,'a');L(lv,'value',fm,'b');L(tm,'seconds',fm,'c');
  const l2=N('UILBL',2140,1900,{size:14,color:'#d3cdc2'},'Stats');L(pn,'ui',l2,'parent');L(fm,'out',l2,'text');
  const rb=N('UIBTN',2140,2060,{text:'Restart (R)',w:130,h:32,color:'#ff5b23',textColor:'#ffffff'},'Restart button');L(pn,'ui',rb,'parent');L(rb,'pressed',any,'b');
  return{v:2,name:'Coin Runner',g,chips:{},disp:{bg:'#0c0c0b'}};}},
 lab:{name:'Control Lab (v6.2 nodes)',make(){const{g,N,L}=mk();g.regions=[];const R=(title,color,x,y,w,h)=>g.regions.push({id:uid(),title,color,x,y,w,h});
  R('1  Number pad to a board readout','#ff9431',-60,-40,860,720);
  R('2  Wireless editing: no wires into the screen','#3d9bff',820,-40,1020,720);
  R('3  Wave monitor','#44c479',-60,700,860,440);
  R('4  Wireless channel','#e0559b',820,700,1020,440);
  N('NOTE',-20,10,{text:'Run the machine, then click the Number Pad (or type digits on your keyboard). Value pressed is the digit you hit. Here One digit at a time is turned off, so Entry builds up a longer number; Enter sends it. The Data Display on the right shows it all, live, on the board.'},'How it works');
  const pad=N('NUMPAD',240,10,{color:'#ff9442',single:false},'Pad');
  const dd=N('DATAVIEW',520,10,{rows:4,labels:'Value pressed, Entry, Key name, Last entered',title:'Pad monitor',width:280,height:130},'Pad readout');
  L(pad,'value',dd,'v1');L(pad,'entry',dd,'v2');L(pad,'key',dd,'v3');L(pad,'submitted',dd,'v4');
  N('NOTE',860,10,{text:'The screen on the right is named Example1 (see the top of its properties). Nothing is wired into it: the two Property Editors find it by that name. Type in the Text Box and press Enter, or click the Frame switch.'},'How it works');
  const tb=N('TEXTIN',860,260,{placeholder:'Type, then Enter',width:220},'Message box');
  const pe=N('PROPSET',1140,240,{target:'Example1',prop:'text',mode:'set'},'Write text');L(tb,'submitted',pe,'write');L(tb,'sent',pe,'value');
  const sw=N('SELECT',860,470,{labels:'framed, borderless, text only',color:'#3d9bff'},'Frame switch');
  const pe2=N('PROPSET',1200,470,{target:'Example1',prop:'frame',mode:'set'},'Write frame');L(sw,'changed',pe2,'write');L(sw,'label',pe2,'value');
  N('TEXTSCR',1440,240,{text:'Hello from **Example1**',font:5,size:22,color:'#7cc0ff',bg:'#0b1622',border:'#3d9bff',width:300,align:'center'},'Example1');
  N('NOTE',-20,750,{text:'The Wave Monitor makes its own heartbeat wave. Drag the Slider to change its speed. Switch Source to signal to draw any number you wire in instead.'},'How it works');
  const fd=N('FADER',-20,940,{min:.2,max:4,step:.1,initial:1.2,label:'RATE',color:'#44c479'},'Rate');
  const crt=N('CRT',260,750,{source:'heartbeat',w:300,h:160,label:'ECG  CH1'},'Monitor');L(fd,'value',crt,'freq');
  N('NOTE',860,750,{text:'The Transmitter sends every time Enter is pressed on the Number Pad, with no wire between them. Its Send to is set to the Receiver\'s Wireless ID, which links the pair.'},'How it works');
  const rx=N('RADIORX',1140,750,{},'Hear pad number');
  const tx=N('RADIOTX',860,940,{to:sfIdDef(rx)},'Send pad number');L(pad,'entered',tx,'send');L(pad,'submitted',tx,'value');
  const cnt=N('COUNTER',1140,860,{},'Messages heard');L(rx,'received',cnt,'inc');
  const dd2=N('DATAVIEW',1420,750,{rows:2,labels:'Received, Messages',title:'Channel pad',width:260,height:90},'Channel readout');L(rx,'value',dd2,'v1');L(cnt,'value',dd2,'v2');
  return{v:2,name:'Control Lab',g,chips:{},disp:{bg:'#0c0c0b'}};}},
 world:{name:'Gadget World (v4)',make(){const{g,N,L}=mk();
  N('NOTE',-700,-60,{text:'GADGET WORLD. Every gadget here has a real body on the board and they all affect each other.\n\nThe Dropper rains balls onto the ramp; they roll onto the Conveyor and into the Collector, which counts them. Flip the MAGNET lever to snatch balls off the ramp.\n\nOn the right, a Fan blows wind into a Wind Turbine. The turbine powers a Lamp, and a Light Sensor reads that light. Flip the FAN lever and watch the whole chain go dark.\n\nGrab any ball with the mouse and throw it. Drag gadgets around and things react.'});
  const ck=N('CLOCK',-330,-40,{interval:1100},'Ball clock');const dr=N('DROPPER',0,-40,{rainbow:true,size:11,value:1});L(ck,'tick',dr,'drop');
  const rp=N('PLATFORM',0,230,{width:360,angle:-12},'Ramp');
  const mg=N('MAGNET',330,40,{radius:160,on:false});const lv1=N('LEVER',600,-40,{label:'MAGNET',color:'#8ab4f8'});L(lv1,'on',mg,'on');
  const cv=N('CONVEY',390,440,{speed:90,length:300});
  const bn=N('BIN',640,700,{width:120,height:80});
  const ts=N('TEXTSCR',900,700,{font:6,size:30,color:'#8fcf6a',prefix:'Collected: ',width:260,align:'center'});L(bn,'count',ts,'text');
  const lv2=N('LEVER',880,-40,{label:'FAN',color:'#43d9ea',initial:true});
  const fn=N('FAN',1130,-40,{direction:0,speed:3,reach:380});L(lv2,'on',fn,'power');
  const tb=N('TURBINE',1450,-40,{});
  const lp=N('LAMP',1450,330,{color:'#ffd84a',range:420});L(tb,'power',lp,'brightness');
  const ls=N('LIGHTS',1450,600,{threshold:.3});
  const t2=N('TEXTSCR',1450,820,{font:5,size:20,color:'#ffd84a',prefix:'Light: ',decimals:2,width:240});L(ls,'level',t2,'text');
  const ws=N('ENVSET',-330,250,{});
  return{v:2,name:'Gadget World',g,chips:{},disp:{bg:'#050809'}};}},
 motion:{name:'Motion Lab (v3)',make(){const{g,N,L}=mk();
  N('NOTE',-420,0,{text:'MOTION LAB. Everything here moves on its own.\nOscillators make numbers swing, Animators glide between values with easing, Followers chase targets with springy physics.\nServo, Piston, Robot Arm, Gear Train, Conveyor and Physics Box are real moving parts on the board.\nClick inside the Physics Box to drop balls. Flip the lever to close the conveyor gate.'});
  const st=N('START',-420,330);
  const o1=N('OSC',0,0,{freq:.25,amp:70,offset:90},'Servo sweep');const sv=N('SERVO',300,0,{length:70,color:'#ffb000'});L(o1,'value',sv,'angle');
  const tw=N('TWEEN',0,300,{from:0,to:1,time:1.6,easing:'bounce',loop:'ping-pong'},'Piston motion');L(st,'go',tw,'play');const ps=N('PISTON',300,300,{length:110,speed:0,color:'#4ad8ff'});L(tw,'value',ps,'extend');
  const o2=N('OSC',0,560,{freq:.2,amp:35,offset:70},'Shoulder');const o3=N('OSC',0,830,{wave:'triangle',freq:.35,amp:55,offset:-55,phase:90},'Elbow');
  const ar=N('ROBOARM',300,560,{});L(o2,'value',ar,'shoulder');L(o3,'value',ar,'elbow');L(o3,'high',ar,'grip');
  const gr=N('GEARS',700,0,{rpm:30,ratio:2.5});const tg=N('TEXTSCR',1050,0,{font:5,size:18,prefix:'Output gear: ',suffix:'°',decimals:0,width:260});L(gr,'angle',tg,'text');
  const ck=N('CLOCK',700,330,{interval:900},'Crate clock');const sq=N('SEQ',700,560,{values:'#ff4d3f,#8fe35a,#4ad8ff,#ffd84a',steps:4});L(ck,'tick',sq,'next');
  const cv=N('CONVEY',1050,330,{speed:70,length:280});L(ck,'tick',cv,'load');L(sq,'value',cv,'itemColor');L(sq,'step',cv,'itemValue');
  const lv=N('LEVER',1050,640,{label:'GATE'});L(lv,'on',cv,'gate');
  const ts=N('TEXTSCR',1450,330,{font:6,size:28,color:'#8fe35a',prefix:'Delivered: ',width:240,align:'center'});L(cv,'total',ts,'text');
  const ck2=N('CLOCK',700,1000,{interval:650},'Ball clock');const o4=N('OSC',700,1230,{wave:'noise',freq:.6,amp:.4,offset:.5},'Drop spot');
  const o5=N('OSC',700,1500,{wave:'square',freq:.18,amp:.33,offset:.5},'Paddle target');const sp=N('SPRING',1000,1500,{speed:3,bounce:.6},'Springy paddle');L(o5,'value',sp,'target');
  const ph=N('PHYS',1050,1000,{w:300,h:200,floorKills:true,bounce:.8});L(ck2,'tick',ph,'spawn');L(o4,'value',ph,'spawnX');L(sp,'value',ph,'paddleX');
  const bp=N('BEEP',1450,1000,{freq:660,ms:40,volume:.08});L(ph,'hitPaddle',bp,'play');
  const t3=N('TEXTSCR',1450,1200,{font:4,size:24,color:'#ffd84a',prefix:'Paddle hits: ',width:240});L(ph,'hits',t3,'text');
  return{v:2,name:'Motion Lab',g,chips:{},disp:{bg:'#050809'}};}},
 hello:{name:'Hello World',make(){const{g,N,L}=mk();
  const b=N('UIBTN',0,0,{text:'Run',x:20,y:20});const s=N('SCRIPT',260,0,{code:'clear\nprint "Hello World!"\nprint "Pressed " + runs + " times"'});L(b,'pressed',s,'run');
  const l=N('UILBL',600,0,{x:20,y:70,size:20,color:'#8fe35a'});L(s,'out',l,'text');
  N('NOTE',0,-250,{text:'Welcome to Signal Foundry! This tiny machine has three nodes: a Button on the Display, a Script that writes text, and a Label that shows it. Press Run on the Display to try it.\n\nNew here? Open Challenges at the top to learn circuits step by step, from your first wire to a working adder. Projects has bigger examples.'},'Start here');
  return{v:2,name:'Hello World',g,chips:{},disp:{bg:'#050809'}};}},
 paint:{name:'Paint pad',make(){const{g,N,L}=mk();
  const cv=N('UICV',300,0,{x:20,y:20,cols:24,rows:16,scale:12});const rep=N('UIREP',-20,0,{count:6,labels:'',columns:6,x:20,y:226,cellW:40,cellH:28});
  const hs=N('HSV',-20,420,{});const mt=N('MATH',-260,420,{op:'×',b:60});L(rep,'index',mt,'a');L(mt,'out',hs,'h');L(hs,'color',cv,'color');
  L(cv,'clickX',cv,'px');L(cv,'clickY',cv,'py');L(cv,'clicked',cv,'draw');
  const cl=N('UIBTN',-20,640,{text:'Clear',x:280,y:226,w:80,h:28,color:'#3a4950',textColor:'#d6e4e8'});L(cl,'pressed',cv,'clear');
  N('NOTE',-280,0,{text:'Click the canvas to paint. The button row picks a hue: Index × 60 goes into an HSV Colour.\nThe canvas feeds its own click position back into Pixel X and Y.'});
  return{v:2,name:'Paint pad',g,chips:{},disp:{bg:'#050809'}};}},
 devices:{name:'Devices lab',make(){const{g,N,L}=mk();
  N('NOTE',-300,0,{text:'Devices lab. Gadgets live right on the board, and they all share one room.\nThrow POWER to light the lamp (the light sensor notices). Throw HEAT to warm the room: past 28° the fan starts by itself, and the knob sets its speed. Past 35° you get confetti.\nPlay the piano keys too. Drag a node by its title bar to move it.'});
  const lv=N('LEVER',0,0,{label:'POWER',color:'#ffd84a',size:56},'Power lever');const lp=N('LAMP',260,0,{size:44});L(lv,'on',lp,'on');
  N('LIGHTS',520,0);
  const kb=N('KNOB',0,300,{min:0,max:8,step:0.5,initial:3,size:60,label:'FAN'});const fan=N('FAN',260,300,{size:90});L(kb,'value',fan,'speed');
  const lh=N('LEVER',540,300,{label:'HEAT',color:'#ff6a2a',size:56},'Heat lever');const ht=N('HEATER',780,300,{w:110,heat:4});L(lh,'on',ht,'power');
  const th=N('THERMO',0,640,{min:10,max:50});
  const cmp=N('COMPARE',260,600,{op:'>',b:28});L(th,'temp',cmp,'a');L(cmp,'out',fan,'power');
  const sg=N('SEG7',520,640,{digits:3,size:36,color:'#ff9442'});L(th,'temp',sg,'value');
  const sc=N('SCOPE',780,640,{w:200,h:90,min:10,max:50,color:'#ff9442'});L(th,'temp',sc,'value');
  const hot=N('COMPARE',260,760,{op:'>',b:35});L(th,'temp',hot,'a');const ch=N('CHANGE',520,860);L(hot,'out',ch,'value');const cf=N('CONFETTI',780,900);L(ch,'rose',cf,'fire');
  const pn=N('PIANO',0,1000,{keys:13,keyW:24});const bp=N('BEEP',320,1040,{ms:220,wave:'triangle',volume:0.15});L(pn,'freq',bp,'freq');L(pn,'pressed',bp,'play');
  return{v:2,name:'Devices lab',g,chips:{},disp:{bg:'#050809'}};}},
 blank:{name:'Empty board',make(){return{v:2,name:'Untitled',g:{nodes:[],wires:[]},chips:{},disp:{bg:'#050809'}};}}};
function loadProject(p){selR=null;P=p;P.chips=P.chips||{};P.disp=P.disp||{bg:'#050809'};for(const k in chipCache)delete chipCache[k];editing=null;G=P.g;undoS=[];redoS=[];sel.clear();selW=null;
 resetMachine();renderAll();requestAnimationFrame(fit);save();if(typeof chRes!=='undefined'){chRes=null;renderChal();}}

/* ======================= EDITOR STATE ======================= */
let selR=null;
let G=null,editing=null,sel=new Set(),selW=null,drag=null,undoS=[],redoS=[],view={x:60,y:60,z:.85},layout=new Map(),clipB=null;
const stage=$('#stage'),world=$('#world'),wg=$('#wg'),nodesEl=$('#nodes');
const HH=28,PAD=5,RH=20;
const snap=()=>JSON.stringify(P);
function pushUndo(s){undoS.push(s||snap());if(undoS.length>80)undoS.shift();redoS=[];}
function changed(struct=true){if(struct){for(const k in chipCache)delete chipCache[k];}rebuild();save();updStat();liveNow();}
const isCl=(n,io)=>n.cl===undefined||n.cl===null?io.ins.length>5&&!(getDef(n)||{}).io:!!n.cl;
const byId=id=>G.nodes.find(n=>n.id===id);
const curDef=n=>getDef(n);
function nodeLayout(n){const d=getDef(n);if(!d)return{ins:[],outs:[],w:160,h:40,d:null,io:{ins:[],outs:[],im:{},om:{}}};const io=ioOf(n,d);const wired=new Set(G.wires.filter(w=>w.t[0]===n.id).map(w=>w.t[1]));
 const cl=isCl(n,io);const ins=io.ins.filter(s=>!cl||wired.has(s.k)||s.t==='trig'),rows=Math.max(ins.length,io.outs.length,d.x||isBoardDev(d)?0:1);const bd=isBoardDev(d);const xh=bd?(n.bh||80):d.x?(typeof d.x.h==='function'?d.x.h(n):d.x.h):0;
 if(n.min)return{d,io,ins:[],outs:[],w:Math.max(110,Math.min(d.w,8*((n.label||d.n).length)+56)),rows:0,xh:0,h:HH,wired,min:1};
 return{d,io,ins,outs:io.outs,w:bd?Math.max(d.w,n.bw||0):d.w,rows,xh,h:HH+PAD*2+rows*RH+(xh?xh+6:0),wired};}
const sockPos=(n,k,key)=>{const L=layout.get(n.id)||nodeLayout(n);if(L.min)return{x:n.x+(k==='o'?L.w:0),y:n.y+HH/2};const i=(k==='o'?L.outs:L.ins).findIndex(s=>s.k===key);return{x:n.x+(k==='o'?L.w:0),y:n.y+HH+PAD+Math.max(0,i)*RH+RH/2};};
const lbl=s=>s.o.l||s.k.charAt(0).toUpperCase()+s.k.slice(1).replace(/([A-Z])/g,' $1').toLowerCase();

/* ======================= RENDER ======================= */
function nodeHTML(n){const L=nodeLayout(n);layout.set(n.id,L);const d=L.d;if(!d)return`<div class="node c-chip" data-id="${n.id}" style="left:${n.x}px;top:${n.y}px;width:160px"><div class="nh"><span>Missing chip</span></div><div class="nb" style="height:20px"></div></div>`;
 const title=n.label||d.n;const top=PAD+L.rows*RH;
 return`<div class="node c-${d.cat}${sel.has(n.id)?' sel':''}${n.type==='NOTE'?' note-n':''}${n.off?' off':''}${L.min?' min':''}" data-id="${n.id}" style="left:${n.x}px;top:${n.y}px;width:${L.w}px">
<div class="nh"><span>${L.min?'▸ ':''}${esc(title)}</span>${n.off?'<em class="offtag">OFF</em>':''}${!L.min&&L.io.ins.length>3?`<button class="cl" data-cl title="${isCl(n,L.io)?'Show all inputs':'Hide unwired inputs'}">${isCl(n,L.io)?'▸':'▾'}</button>`:''}</div>
<div class="nb" style="height:${L.h-HH}px">${L.ins.map((s,j)=>`<div class="pin pi t${s.t}${j>=L.outs.length?' full':''}" style="top:${PAD+j*RH}px" data-k="i" data-p="${esc(s.k)}"><span class="sk t${s.t}"></span><em>${esc(lbl(s))}</em>${L.wired.has(s.k)||s.t==='trig'||s.t==='ui'?'':`<u>${esc(show(n.p&&s.k in n.p?n.p[s.k]:s.d,s.t))}</u>`}</div>`).join('')}${L.outs.map((s,j)=>`<div class="pin po t${s.t}${j>=L.ins.length?' full':''}" style="top:${PAD+j*RH}px" data-k="o" data-p="${esc(s.k)}"><u data-v></u><em>${esc(lbl(s))}</em><span class="sk t${s.t}"></span></div>`).join('')}${L.min?'':isBoardDev(d)?`<div class="xtra devhost" style="top:${top+3}px;height:${L.xh}px"></div>`:d.x?`<div class="xtra" style="top:${top+3}px;height:${L.xh}px">${d.x.html(n)}</div>`:''}</div></div>`;}
function renderRegions(){G.regions=G.regions||[];$('#regions').innerHTML=G.regions.map(r=>`<div class="reg${selR===r.id?' sel':''}" data-r="${r.id}" style="left:${r.x}px;top:${r.y}px;width:${r.w}px;height:${r.h}px;--rc:${esc(co(r.color,'color'))}"><div class="rh"><span>${esc(r.title||'Region')}</span></div><div class="rrs" title="Drag to resize"></div></div>`).join('');}
function renderNodes(){renderRegions();layout.clear();nodesEl.innerHTML=G.nodes.map(nodeHTML).join('');liveEls=null;liveNow();}
function liveNow(){try{if(root&&!editing){live();renderUI();}}catch(e){}}
function rerenderNode(n){const el=nodesEl.querySelector(`[data-id="${n.id}"]`);if(!el){renderNodes();return;}const t=document.createElement('div');t.innerHTML=nodeHTML(n);el.replaceWith(t.firstElementChild);liveEls=null;liveNow();}
function wpathP(a,pts,z){if(!pts||!pts.length)return wpath(a,z);const L=[a,...pts,z];let d=`M${a.x} ${a.y}`;
 for(let i=1;i<L.length-1;i++){const P0=L[i-1],P1=L[i],P2=L[i+1];const l1=Math.hypot(P1.x-P0.x,P1.y-P0.y)||1,l2=Math.hypot(P2.x-P1.x,P2.y-P1.y)||1;const r=Math.min(14,l1/2,l2/2);
  const ax=P1.x-(P1.x-P0.x)/l1*r,ay=P1.y-(P1.y-P0.y)/l1*r,bx=P1.x+(P2.x-P1.x)/l2*r,by=P1.y+(P2.y-P1.y)/l2*r;d+=`L${ax} ${ay}Q${P1.x} ${P1.y} ${bx} ${by}`;}
 return d+`L${z.x} ${z.y}`;}
function wEnds(w){const a=byId(w.f[0]),z=byId(w.t[0]);return a&&z?[sockPos(a,'o',w.f[1]),sockPos(z,'i',w.t[1])]:null;}
function segIndex(w,p){const e=wEnds(w);const L=[e[0],...(w.pts||[]),e[1]];let bi=0,bd=1e9;for(let i=0;i<L.length-1;i++){const A=L[i],B=L[i+1],vx=B.x-A.x,vy=B.y-A.y,l=vx*vx+vy*vy||1;const t=clamp(((p.x-A.x)*vx+(p.y-A.y)*vy)/l,0,1);const dd=Math.hypot(A.x+vx*t-p.x,A.y+vy*t-p.y);if(dd<bd){bd=dd;bi=i;}}return bi;}
function movePt(w,i,p){const e=wEnds(w);const L=[e[0],...w.pts,e[1]];const nb=[L[i],L[i+2]];let x=Math.round(p.x/10)*10,y=Math.round(p.y/10)*10;const tol=12/view.z;
 for(const q of nb){if(Math.abs(p.x-q.x)<tol)x=q.x;if(Math.abs(p.y-q.y)<tol)y=q.y;}w.pts[i]={x,y};}
const wpath=(a,z)=>{const dx=Math.max(40,Math.abs(z.x-a.x)*.5);return`M${a.x} ${a.y}C${a.x+dx} ${a.y} ${z.x-dx} ${z.y} ${z.x} ${z.y}`;};
let wEls=new Map();
function inWires(ids){return G.wires.filter(w=>w.pts&&ids.has(w.f[0])&&ids.has(w.t[0])).map(w=>({w,o:w.pts.map(q=>({...q}))}));}
function shiftPts(list,dx,dy){for(const x of list)x.w.pts=x.o.map(q=>({x:q.x+dx,y:q.y+dy}));}
function renderDots(m){const g=document.getElementById('wdots');let h='';for(const w of G.wires){if(!w.pts||!w.pts.length||!m.has(w.f[0])||!m.has(w.t[0]))continue;const La=layout.get(w.f[0]);const t=La&&La.io.om[w.f[1]]?La.io.om[w.f[1]].t:'any';w.pts.forEach((q,i)=>{h+=`<circle class="wp t${t}${selW===w.id?' sel':''}" data-wp="${w.id}:${i}" cx="${q.x}" cy="${q.y}" r="5"/>`;});}if(g._h!==h){g._h=h;g.innerHTML=h;}}
function renderWires(){const m=new Map(G.nodes.map(n=>[n.id,n]));const NS='http://www.w3.org/2000/svg';const keep=new Set();if(!wEls)wEls=new Map();
 for(const w of G.wires){const a=m.get(w.f[0]),z=m.get(w.t[0]);if(!a||!z)continue;const La=layout.get(a.id)||nodeLayout(a);const s=La.io.om[w.f[1]];const t=s?s.t:'any';const d=wpathP(sockPos(a,'o',w.f[1]),w.pts,sockPos(z,'i',w.t[1]));
  let e=wEls.get(w.id);if(!e||!e.isConnected){e=document.createElementNS(NS,'g');e.dataset.w=w.id;for(const c of['hit','gl','co','fl']){const pth=document.createElementNS(NS,'path');pth.setAttribute('class',c);e.appendChild(pth);}wg.insertBefore(e,wg.querySelector('.tmp'));wEls.set(w.id,e);e._d='';e._on=e._fi=undefined;}
  const cls=`w t${t}${selW===w.id?' sel':''}${e._on?' on':''}${e._fi?' fire':''}${a.off||z.off?' off':''}`;if(e.getAttribute('class')!==cls)e.setAttribute('class',cls);
  if(e._d!==d){e._d=d;for(const pth of e.children)pth.setAttribute('d',d);}keep.add(w.id);}
 for(const[id,e]of wEls)if(!keep.has(id)){e.remove();wEls.delete(id);}
 renderDots(m);
 let tmp=wg.querySelector('.tmp');
 if(drag&&drag.k==='wire'){const p=drag.anchor,q=drag.pt;if(!tmp){tmp=document.createElementNS(NS,'g');tmp.setAttribute('class','w tmp');tmp.appendChild(document.createElementNS(NS,'path')).setAttribute('class','co');wg.appendChild(tmp);}tmp.firstChild.setAttribute('d',drag.from?wpath(p,q):wpath(q,p));}
 else if(tmp)tmp.remove();}
function setView(){world.style.transform=`translate(${view.x}px,${view.y}px) scale(${view.z})`;stage.style.backgroundSize=`${24*view.z}px ${24*view.z}px`;stage.style.backgroundPosition=`${view.x}px ${view.y}px`;}
let liveEls=null;
function live(){if(editing||!root)return;const now=performance.now();bump();
 if(!liveEls){liveEls=[];for(const el of nodesEl.querySelectorAll('.node')){const r=root.R.get(el.dataset.id);if(!r)continue;liveEls.push([r,[...el.querySelectorAll('.po')].map(p=>[p,p.dataset.p,p.querySelector('u'),p.querySelector('.sk')]),[...el.querySelectorAll('.pi')].map(p=>[p.dataset.p,p.querySelector('.sk')])]);}}
 for(const[r,outs,ins]of liveEls){for(const[p,k,u,sk]of outs){const s=r.io.om[k];if(!s)continue;if(s.t==='trig'){sk.classList.toggle('lit',now-(r.fl[k]||0)<160);continue;}const v=pull(r,k);const txt=s.t==='ui'?'':show(v,s.t);if(u.textContent!==txt)u.textContent=txt;sk.classList.toggle('lit',!!co(v,'bool')&&s.t!=='text'||s.t==='text'&&v!=='');}}
 for(const w of G.wires){const e=wEls.get(w.id);if(!e)continue;const a=root.R.get(w.f[0]);if(!a)continue;const s=a.io.om[w.f[1]];if(!s)continue;let on=false,fi=false;
  if(s.t==='trig')fi=now-(w._t||0)<160;else{const v=pull(a,w.f[1]);on=s.t==='ui'?true:s.t==='text'?v!==''&&v!=null:s.t==='color'?true:!!co(v,'bool');}
  if(e._on!==on){e._on=on;e.classList.toggle('on',on);}if(e._fi!==fi){e._fi=fi;e.classList.toggle('fire',fi);}}
 for(const b of nodesEl.querySelectorAll('[data-live]')){const r=root.R.get(b.closest('.node').dataset.id);if(!r)continue;const v=!!pull(r,b.dataset.live);if(b._v!==v){b._v=v;b.classList.toggle('on',v);if(b.dataset.tog!==undefined)b.lastChild.textContent=v?'ON':'OFF';}}
 const wn=$('#warn');const lp=W.loop>0&&now-W.loop<1500;if(lp){wn.textContent='Trigger loop stopped: a trigger fed back into itself';wn.classList.add('on');W._lps=1;}else if(W._lps){W._lps=0;wn.classList.remove('on');}}
function updStat(){const nn=G.nodes.length,nw=G.wires.length;$('#stat').innerHTML=`${editing?'Chip <b>'+esc(P.chips[editing].name)+'</b> · ':''}<b>${nn}</b> nodes · <b>${nw}</b> wires${sel.size>1?` · <b>${sel.size}</b> selected`:''}`;}
function renderCrumb(){$('#crumb').innerHTML=editing?`<button id="cBack">◂ Main board</button> › <b>${esc(P.chips[editing].name)}</b> (editing chip)`:esc(P.name||'');}
function renderAll(){renderCrumb();renderLib();renderNodes();renderWires();setView();renderInsp();updStat();$('#dscr').style.background=P.disp.bg||'#050809';}

/* ======================= LIBRARY & QUICK ADD ======================= */
function allDefs(){const a=Object.values(D).filter(d=>!d.hide&&(editing||(d.id!=='CIN'&&d.id!=='COUT')));for(const id in P.chips){if(editing===id)continue;a.push(chipDef(P.chips[id]));}return a;}
function renderLib(){const q=$('#q').value.trim().toLowerCase();const ds=allDefs().filter(d=>!q||(d.n+' '+d.desc+' '+CATS[d.cat]).toLowerCase().includes(q));
 const g={};ds.forEach(d=>(g[d.cat]=g[d.cat]||[]).push(d));
 $('#libl').innerHTML=Object.keys(CATS).filter(c=>g[c]).map(c=>`<div class="cat c-${c}"><b>${CATS[c]}</b>${g[c].map(d=>`<button class="li c-${c}" data-type="${esc(d.id)}" title="${esc(d.desc)}"><i></i>${esc(d.n)}</button>`).join('')}</div>`).join('')||'<p style="color:var(--dim);font-size:13px">No nodes match.</p>';}
$('#q').addEventListener('input',renderLib);
let qa=null;
function openQA(cx,cy,pend){const r=$('#mid').getBoundingClientRect();const el=$('#qa');el.style.left=clamp(cx-r.left,4,r.width-280)+'px';el.style.top=clamp(cy-r.top,4,r.height-340)+'px';el.classList.add('on');qa={p:toWorld(cx,cy),pend,hi:0};$('#qai').value='';fillQA();$('#qai').focus();}
function qaList(){const q=$('#qai').value.trim().toLowerCase();let ds=allDefs().filter(d=>d.cat!=='misc'||!qa.pend).filter(d=>!q||(d.n+' '+CATS[d.cat]).toLowerCase().includes(q));
 if(qa&&qa.pend){ds=ds.filter(d=>{const io=ioOf({p:{},type:d.id},d);return(qa.pend.from?io.ins:io.outs).some(s=>okLink(qa.pend.t,s.t));});}
 return ds.sort((a,b)=>(q&&a.n.toLowerCase().startsWith(q)?0:1)-(q&&b.n.toLowerCase().startsWith(q)?0:1)).slice(0,40);}
function fillQA(){const ds=qaList();qa.list=ds;qa.hi=clamp(qa.hi,0,Math.max(0,ds.length-1));$('#qal').innerHTML=ds.map((d,i)=>`<button class="c-${d.cat}${i===qa.hi?' hi':''}" data-i="${i}"><i></i>${esc(d.n)}<small>${CATS[d.cat].split(' ')[0]}</small></button>`).join('')||'<div style="padding:8px 10px;color:var(--dim);font-size:13px">Nothing matches</div>';}
function closeQA(){$('#qa').classList.remove('on');qa=null;}
function pickQA(i){const d=qa&&qa.list[i];if(!d)return;const p=qa.p,pend=qa.pend;closeQA();const n=addNode(d.id,p.x,p.y-12,!!pend);
 if(n&&pend){const io=ioOf(n,getDef(n));if(pend.from){const s=io.ins.find(s=>okLink(pend.t,s.t));if(s)link(pend.from,[n.id,s.k]);}else{const s=io.outs.find(s=>okLink(s.t,pend.t));if(s){n.x-=getDef(n).w;link([n.id,s.k],pend.to);}}renderNodes();renderWires();changed();}}
$('#qai').addEventListener('input',()=>{qa.hi=0;fillQA();});
$('#qai').addEventListener('keydown',e=>{e.stopPropagation();if(e.key==='Escape')closeQA();else if(e.key==='ArrowDown'){qa.hi++;fillQA();e.preventDefault();}else if(e.key==='ArrowUp'){qa.hi--;fillQA();e.preventDefault();}else if(e.key==='Enter')pickQA(qa.hi);});
$('#qal').addEventListener('click',e=>{const b=e.target.closest('[data-i]');if(b)pickQA(+b.dataset.i);});

/* ======================= EDIT OPS ======================= */
const toWorld=(cx,cy)=>{const r=stage.getBoundingClientRect();return{x:(cx-r.left-view.x)/view.z,y:(cy-r.top-view.y)/view.z};};
function defaults(type){const p={};const d=getDef({type,p:{}});if(!d)return p;for(const s of d.cfg)p[s.k]=s.d;return p;}
function addNode(type,x,y,quiet){if(type==='REGION'){pushUndo();G.regions=G.regions||[];const r={id:uid(),x:Math.round(x/10)*10,y:Math.round(y/10)*10,w:420,h:280,title:'Region',color:'#43d9ea'};G.regions.push(r);sel.clear();selW=null;selR=r.id;renderNodes();renderWires();save();updStat();renderInsp();return null;}
 pushUndo();const n={id:uid(),type,x:Math.round(x/10)*10,y:Math.round(y/10)*10,p:defaults(type)};
 if(type==='CIN'||type==='COUT'){const used=new Set(G.nodes.filter(m=>m.type===type).map(m=>m.p.name));let i=1,b=type==='CIN'?'in':'out';while(used.has(b+i))i++;n.p.name=b+i;}
 {const dd=getDef(n);if(dd&&dd.ui&&!isBoardDev(dd)&&dd.ins.some(s=>s.k==='x')){const k=G.nodes.filter(m=>{const md=getDef(m);return md&&md.ui&&!isBoardDev(md);}).length;n.p.x=20+(k%8)*28;n.p.y=20+(k%8)*22+Math.floor(k/8)*12;}}
 G.nodes.push(n);sel.clear();sel.add(n.id);selW=null;if(!quiet){renderNodes();renderWires();changed();renderInsp();}return n;}
function link(f,t){const zn=byId(t[0]),zs=zn&&ioOf(zn,getDef(zn)).im[t[1]];const multi=zs&&(zs.t==='trig'||zs.t==='bool');G.wires=G.wires.filter(w=>!(w.t[0]===t[0]&&w.t[1]===t[1]&&(!multi||(w.f[0]===f[0]&&w.f[1]===f[1]))));G.wires.push({id:uid(),f,t});}
function delSel(){if(selR){pushUndo();G.regions=(G.regions||[]).filter(r=>r.id!==selR);selR=null;renderRegions();save();renderInsp();return;}if(selW){pushUndo();G.wires=G.wires.filter(w=>w.id!==selW);selW=null;renderWires();changed();renderInsp();return;}if(!sel.size)return;pushUndo();
 G.nodes=G.nodes.filter(n=>!sel.has(n.id));G.wires=G.wires.filter(w=>!sel.has(w.f[0])&&!sel.has(w.t[0]));sel.clear();renderNodes();renderWires();changed();renderInsp();}
function restore(s){selR=null;const cur=editing;P=JSON.parse(s);for(const k in chipCache)delete chipCache[k];editing=cur&&P.chips[cur]?cur:null;G=editing?P.chips[editing].g:P.g;sel.clear();selW=null;renderAll();changed();}
const undo=()=>{if(!undoS.length)return;redoS.push(snap());restore(undoS.pop());};
const redo=()=>{if(!redoS.length)return;undoS.push(snap());restore(redoS.pop());};
function copySel(){if(!sel.size)return;const ns=G.nodes.filter(n=>sel.has(n.id));clipB={nodes:clone(ns),wires:clone(G.wires.filter(w=>sel.has(w.f[0])&&sel.has(w.t[0])))};}
function paste(at){if(!clipB)return;pushUndo();const m={};const minX=Math.min(...clipB.nodes.map(n=>n.x)),minY=Math.min(...clipB.nodes.map(n=>n.y));const o=at||{x:minX+40,y:minY+40};sel.clear();
 for(const n of clone(clipB.nodes)){m[n.id]=n.id=uid();n.x=n.x-minX+o.x;n.y=n.y-minY+o.y;G.nodes.push(n);sel.add(n.id);}
 for(const w of clone(clipB.wires)){w.id=uid();w.f[0]=m[w.f[0]];w.t[0]=m[w.t[0]];if(w.pts)w.pts=w.pts.map(q=>({x:q.x-minX+o.x,y:q.y-minY+o.y}));G.wires.push(w);}renderNodes();renderWires();changed();renderInsp();}
function fit(){if(!G.nodes.length){view={x:80,y:80,z:.9};setView();return;}const r0=stage.getBoundingClientRect();const pr=el=>{const b=el.getBoundingClientRect();return b.width&&b.right>r0.left+4&&b.left<r0.right-4&&b.bottom>r0.top+4&&b.top<r0.bottom-4&&getComputedStyle(el).position!=='fixed'?b:null;};const bl=pr($('#lib')),bi=pr($('#insp')),bt=$('#top').getBoundingClientRect();let lx=bl&&bl.left<r0.left+r0.width/2?bl.right-r0.left+12:0,rx=bi&&bi.right>r0.left+r0.width/2?r0.right-bi.left+12:0,ty=Math.max(0,bt.bottom-r0.top-40),by=56;
 const ce=$('#chal'),bc=!ce.hidden?pr(ce):null;if(bc){if(bc.width<r0.width*.6)lx=Math.max(lx,bc.right-r0.left+12);else by=Math.max(by,r0.bottom-bc.top+12);}
 const r={left:r0.left+lx,top:r0.top+ty,width:r0.width-lx-rx,height:r0.height-ty-by};let x0=1e9,y0=1e9,x1=-1e9,y1=-1e9;
 for(const n of G.nodes){const L=layout.get(n.id)||nodeLayout(n);x0=Math.min(x0,n.x);y0=Math.min(y0,n.y);x1=Math.max(x1,n.x+L.w);y1=Math.max(y1,n.y+L.h);}
 const dw=$('#disp').hidden||$('#disp').classList.contains('max')?0:Math.min($('#disp').offsetWidth+20,r.width*.5);
 const z=clamp(Math.min((r.width-dw-60)/(x1-x0||1),(r.height-90)/(y1-y0||1)),.3,1.1);view={z,x:lx+Math.max(20,(r.width-dw-(x1-x0)*z)/2)-x0*z,y:ty+56-y0*z+Math.max(0,(r.height-70-(y1-y0)*z)/2)};setView();}
function zoomAt(f,cx,cy){const r=stage.getBoundingClientRect();cx??=r.left+r.width/2;cy??=r.top+r.height/2;const p=toWorld(cx,cy);view.z=clamp(view.z*f,.2,2.5);view.x=cx-r.left-p.x*view.z;view.y=cy-r.top-p.y*view.z;setView();}

/* ======================= CHIPS ======================= */
function makeChip(){if(!sel.size){toast(isTouchUI()?'Tap Select in the bottom bar, then tap each node you want (or drag a box around them), then tap Make chip.':'Select the nodes to package first: Shift+click them, or Shift+drag a box around them.');return;}setSelMode(false);const ids=new Set(sel);const ns=G.nodes.filter(n=>ids.has(n.id));
 if(ns.some(n=>n.type==='CIN'||n.type==='COUT')){toast('Chip Input and Output nodes stay outside a new chip.');return;}
 if(ns.some(n=>getDef(n)&&getDef(n).ui)){toast('UI nodes and devices can\'t go inside a chip. Leave them out of the selection.');return;}
 pushUndo();const inner=G.wires.filter(w=>ids.has(w.f[0])&&ids.has(w.t[0])),inc=G.wires.filter(w=>!ids.has(w.f[0])&&ids.has(w.t[0])),outg=G.wires.filter(w=>ids.has(w.f[0])&&!ids.has(w.t[0]));
 let x0=1e9,y0=1e9,x1=-1e9;for(const n of ns){x0=Math.min(x0,n.x);y0=Math.min(y0,n.y);x1=Math.max(x1,n.x+(getDef(n)?.w||160));}
 const cg={nodes:clone(ns),wires:clone(inner)},cid=uid(),used=new Set(),uname=b=>{let s=b,i=2;while(used.has(s))s=b+i++;used.add(s);return s;};const outer=[];const nm=id=>byId(id);
 const gi={};inc.forEach(w=>{const k=w.f.join('|');const dn=nm(w.t[0]),s=ioOf(dn,getDef(dn)).im[w.t[1]];if(!gi[k]){const name=uname(s.k);const sn=nm(w.f[0]);const st=ioOf(sn,getDef(sn)).om[w.f[1]].t;const t=st==='trig'?'trig':(s.t==='ui'?'any':s.t);const c={id:uid(),type:'CIN',x:x0-220,y:y0+Object.keys(gi).length*70,p:{name,type:t}};cg.nodes.push(c);gi[k]={c,name};outer.push({f:w.f,name});}cg.wires.push({id:uid(),f:[gi[k].c.id,'out'],t:w.t});});
 const go={};outg.forEach(w=>{const k=w.f.join('|');const sn=nm(w.f[0]),s=ioOf(sn,getDef(sn)).om[w.f[1]];if(!go[k]){const name=uname(s.k);const c={id:uid(),type:'COUT',x:x1+80,y:y0+Object.keys(go).length*70,p:{name,type:s.t==='ui'?'any':s.t}};cg.nodes.push(c);go[k]={c,name};cg.wires.push({id:uid(),f:w.f,t:[c.id,'in']});}outer.push({t:w.t,name:go[k].name});});
 const count=Object.keys(P.chips).length+1;P.chips[cid]={id:cid,name:'Chip '+count,g:cg};
 G.nodes=G.nodes.filter(n=>!ids.has(n.id));G.wires=G.wires.filter(w=>!ids.has(w.f[0])&&!ids.has(w.t[0]));
 const cn={id:uid(),type:'X:'+cid,x:Math.round((x0+x1)/2-90),y:y0,p:{}};G.nodes.push(cn);
 for(const o of outer){if(o.f)G.wires.push({id:uid(),f:o.f,t:[cn.id,o.name]});else G.wires.push({id:uid(),f:[cn.id,o.name],t:o.t});}
 sel.clear();sel.add(cn.id);renderAll();changed();toast('Packaged as "Chip '+count+'". Rename it in the Inspector, or open it to edit what is inside.');}
function openChip(id){selR=null;if(!P.chips[id])return;editing=id;G=P.chips[id].g;sel.clear();selW=null;renderAll();requestAnimationFrame(fit);}
function closeChip(){selR=null;editing=null;G=P.g;sel.clear();selW=null;changed();renderAll();requestAnimationFrame(fit);}

/* ======================= INSPECTOR ======================= */
// ---- pickers: choose nodes and properties from lists instead of typing names
const nodeRef=ref=>{const l=idList(ref);if(!l.length)return null;return G.nodes.find(m=>l.includes(sfId(m).toLowerCase()))||G.nodes.find(m=>m.label&&l.includes(m.label.trim().toLowerCase()))||null;};
const TYN={bool:'on/off',num:'number',text:'text',color:'colour',trig:'trigger',any:'any value',ui:'UI',list:'list'};
const sTry=f=>{try{return f();}catch(e){return'';}};
function propsOf(m,all){const d=getDef(m);if(!d)return[];const io=ioOf(m,d);const r=!editing&&root&&root.R.get(m.id);const L=[];
 for(const s of io.ins)if(s.t!=='ui')L.push({k:s.k,l:lbl(s),t:s.t,s,now:r&&s.t!=='trig'?sTry(()=>show(get(r,s.k),s.t)):''});
 for(const x of STORE[m.type]||[])if(all||x[3])L.push({k:'state:'+x[0],l:x[0]+' (stored)',t:x[1],now:r?sTry(()=>shAny(x[2](r.c))):''});
 if(all)for(const s of io.outs)if(s.t!=='trig'&&s.t!=='ui')L.push({k:s.k,l:lbl(s)+' (output)',t:s.t,now:r?sTry(()=>show(pull(r,s.k),s.t)):''});return L;}
function pickedProp(n){const m=nodeRef(n.p.target);if(!m)return null;const k=pNorm(n.p.prop);return propsOf(m,1).find(x=>pNorm(x.k)===k||pNorm(x.l)===k)||null;}
function pickHTML(n,s,v){const pk=s.o.pick,F=`data-f="${esc(s.k)}"`;
 if(pk==='node'||pk==='rx'||pk==='tx'){const want=pk==='rx'?'RADIORX':pk==='tx'?'RADIOTX':null;const cur=nodeRef(v);
  const ns=G.nodes.filter(m=>m.id!==n.id&&(!want||m.type===want)&&!['NOTE'].includes(m.type)&&getDef(m));
  const nm=m=>{const d=getDef(m);return`<b>${esc(m.label||d.n)}</b><small>${esc((m.label?d.n+' · ':'')+sfId(m))}</small>`;};
  const none=pk==='rx'?'Choose a Receiver…':pk==='tx'?'Nobody (optional)':'Choose a node…';
  const cap=cur?nm(cur):v?`<b>${esc(v)}</b><small>not found</small>`:`<b class="ph">${none}</b>`;
  return`<div class="npk" data-npk="${esc(s.k)}"><button class="f npk-b" type="button">${cap}</button><div class="npk-l" hidden><div class="npk-i" data-v="">${esc(none)}</div>${ns.map(m=>`<div class="npk-i${cur===m?' on':''}" data-v="${esc(sfId(m))}" data-nid="${esc(m.id)}">${nm(m)}</div>`).join('')}</div></div>${want&&!ns.length?`<div class="pk-n">No ${pk==='rx'?'Receivers':'Transmitters'} on the board yet. Add one from the node list.</div>`:''}`;}
 if(pk==='prop'||pk==='propall'){const m=nodeRef(n.p.target);if(!m)return`<select class="f" disabled><option>Pick the node first</option></select>`;
  const L=propsOf(m,pk==='propall');const kk=pNorm(v);const has=L.some(x=>pNorm(x.k)===kk||pNorm(x.l)===kk);
  return`<select class="f" ${F}><option value="">Choose a property…</option>${v&&!has?`<option value="${esc(v)}" selected>${esc(v)} (not found)</option>`:''}${L.map(x=>`<option value="${esc(x.k)}"${pNorm(x.k)===kk||pNorm(x.l)===kk?' selected':''}>${esc(x.l+'  ·  '+(TYN[x.t]||x.t)+(x.now!==''?'  ·  now '+scTx(x.now,14):''))}</option>`).join('')}</select>`;}
 if(pk==='mode'){const pp=pickedProp(n),t=pp&&pp.t;const M=t==='bool'?['set','toggle']:t==='num'?['set','add','subtract']:t==='text'||t==='any'?['set','append']:['set'];
  if(t==='trig')return`<span class="wired">Apply fires this trigger</span>`;
  return`<select class="f" ${F}>${M.map(o=>`<option value="${o}"${o===(M.includes(v)?v:'set')?' selected':''}>${{set:'Set it to New value',toggle:'Flip it (on ↔ off)',add:'Add New value',subtract:'Subtract New value',append:'Add New value to the end'}[o]}</option>`).join('')}</select>`;}
 if(pk==='val'){const pp=pickedProp(n);if(!pp)return`<input class="f" ${F} value="${esc(v??'')}" placeholder="Pick a property first">`;const t=pp.t,so=pp.s&&pp.s.o.s;
  if(t==='trig')return`<span class="wired">Not needed: Apply fires ${esc(pp.l)}</span>`;
  if(n.p.mode==='toggle')return`<span class="wired">Not needed when flipping</span>`;
  if(so)return`<select class="f" ${F}>${so.map(o=>`<option${String(o)===String(v)?' selected':''}>${esc(o)}</option>`).join('')}</select>`;
  if(t==='bool'){const b=co(v,'bool');return`<select class="f" ${F} data-vt="bool"><option value="true"${b?' selected':''}>On</option><option value="false"${!b?' selected':''}>Off</option></select>`;}
  if(t==='num')return`<input class="f" type="number" step="any" ${F} data-vt="num" value="${esc(v===''||v==null?0:co(v,'num'))}">`;
  if(t==='color')return`<div class="cpk"><input type="color" ${F} value="${esc(co(v,'color'))}"><input class="f" ${F} data-hex value="${esc(co(v,'color'))}"></div>`;
  return`<input class="f" ${F} value="${esc(v??'')}" placeholder="${esc(TYN[t]||'value')}">`;}
 return null;}
function fieldHTML(n,s,isCfg){const v=n.p&&s.k in n.p?n.p[s.k]:s.d;const id='f_'+s.k;if(s.o.pick){const h=pickHTML(n,s,v);if(h!=null)return h;}
 if(s.t==='trig')return`<button class="fire" data-fire="${esc(s.k)}">▶ Fire now</button>`;
 if(s.t==='ui')return`<span class="wired">Wire a UI Composer's Panel here</span>`;
 if(s.o.s)return`<select class="f" id="${id}" data-f="${esc(s.k)}">${s.o.s.map(o=>`<option${o===v?' selected':''}>${esc(o)}</option>`).join('')}</select>`;
 if(s.t==='bool')return`<button class="tgb${v?' on':''}" data-f="${esc(s.k)}" data-bool>${v?'On':'Off'}</button>`;
 if(s.t==='num')return`<input class="f" type="number" step="any" id="${id}" data-f="${esc(s.k)}" value="${esc(v)}">`;
 if(s.t==='color')return`<div class="cpk"><input type="color" data-f="${esc(s.k)}" value="${esc(co(v,'color'))}" aria-label="${esc(lbl(s))}"><input class="f" data-f="${esc(s.k)}" data-hex value="${esc(co(v,'color'))}"></div>`;
 if(s.o.a)return`<textarea class="f" id="${id}" data-f="${esc(s.k)}" spellcheck="false">${esc(v)}</textarea>`;
 return`<input class="f" id="${id}" data-f="${esc(s.k)}" value="${esc(v)}">`;}
function renderInsp(){const el=$('#insp');
 if(selR){const r=(G.regions||[]).find(x=>x.id===selR);if(r){el.innerHTML=`<div class="ik">Organisation</div><div class="ih">Region</div><p class="idesc">Drag the title bar to move the region and every node inside it. Drag the bottom-right corner to resize. Regions don't affect the machine.</p><div class="row"><label>Title</label><input class="f" data-rt value="${esc(r.title||'')}"></div><div class="row"><label>Colour</label><div class="cpk"><input type="color" data-rc value="${esc(co(r.color,'color'))}" aria-label="Region colour"><input class="f" data-rc data-hex value="${esc(co(r.color,'color'))}"></div></div><div class="ibtns"><button class="hb red" data-act="del">Delete region</button></div>`;return;}selR=null;}
 if(selW){const w=G.wires.find(x=>x.id===selW);el.innerHTML=`<div class="ik">Wire</div><div class="ih">Cable</div><p class="idesc">Drag either end to move it, or press Delete to remove it.</p><div class="ibtns"><button class="hb red" data-act="del">Delete wire</button></div>`;return;}
 if(sel.size>1){el.innerHTML=`<div class="ik">Selection</div><div class="ih">${sel.size} nodes</div><p class="idesc">Package them into a reusable chip: wires that cross the edge become the chip's inputs and outputs.</p><div class="ibtns"><button class="hb on" data-act="chip">Make chip</button><button class="hb" data-act="dup">Duplicate</button><button class="hb red" data-act="del">Delete</button></div>`;return;}
 if(sel.size===1){const n=byId([...sel][0]);if(!n){sel.clear();return renderInsp();}const d=getDef(n);if(!d){el.innerHTML='<div class="ih">Missing chip</div><div class="ibtns"><button class="hb red" data-act="del">Delete</button></div>';return;}
  const io=ioOf(n,d),wired=new Set(G.wires.filter(w=>w.t[0]===n.id).map(w=>w.t[1]));const r=!editing&&root&&root.R.get(n.id);
  let h=`<div class="ik">${esc(CATS[d.cat])}</div><input class="f" data-label value="${esc(n.label||'')}" placeholder="${esc(d.n)}" aria-label="Node name" style="font:700 20px Rajdhani,sans-serif;height:38px;margin:4px 0"><div class="ntype">Node type: <b>${esc(d.n)}</b></div><div class="wid"><span title="This node's unique ID. Transmitters, Receivers, the Property Editor and the Property Reader list nodes by it, so they can reach this node with no wire.">Wireless ID</span><input class="f" data-wid value="${esc(sfId(n))}" placeholder="${esc(sfIdDef(n))}" aria-label="Wireless ID" spellcheck="false"><button class="hb" data-act="cpid" title="Copy the ID">Copy</button>${n.wid?`<button class="hb" data-act="widdef" title="Go back to ${esc(sfIdDef(n))}">Set to default</button>`:''}</div><p class="idesc">${esc(d.desc||'')}</p>`;
  if(d.chip)h+=`<div class="row"><label>Chip name</label><input class="f" data-chipname value="${esc(d.chip.name)}"></div><div class="ibtns"><button class="hb on" data-act="open">Open chip</button></div>`;
  h+=storeHTML(n,r);
  if(d.cfg.length)h+=`<div class="sec">Settings</div>`+d.cfg.map(s=>`<div class="row"><label title="${esc(s.o.h||'')}">${esc(lbl(s))}</label>${fieldHTML(n,s,1)}</div>`).join('');
  if(io.ins.length)h+=`<div class="sec">Inputs</div>`+io.ins.map(s=>`<div class="row t${s.t}"><label title="${esc(s.o.h||TYPES[s.t])}"><i></i>${esc(lbl(s))}</label>${wired.has(s.k)?`<span class="wired">wired${r&&s.t!=='trig'?` · now <b data-now="${esc(s.k)}">${esc(show(get(r,s.k),s.t))}</b>`:''}</span>`:fieldHTML(n,s)}</div>`).join('');
  h+=`<details class="pnames"><summary>All properties of this node</summary><div>${io.ins.filter(s=>s.t!=='ui').map(s=>`<span><b>${esc(lbl(s))}</b> ${esc(s.k)}</span>`).join('')}${io.outs.filter(s=>s.t!=='trig').map(s=>`<span class="o"><b>${esc(lbl(s))}</b> ${esc(s.k)} · output</span>`).join('')}</div></details>`;
  if(io.outs.length)h+=`<div class="sec">Outputs</div><p class="idesc" style="margin-top:0">${io.outs.map(s=>`<span class="t${s.t}" style="color:var(--wc)">■</span> ${esc(lbl(s))}`).join(' &nbsp; ')}</p>`;
  h+=`<div class="ibtns"><button class="hb" data-act="dup">Duplicate</button><button class="hb red" data-act="del">Delete</button></div>`;el.innerHTML=h;return;}
 el.innerHTML=`<div class="ik">${editing?'Chip':'Project'}</div><input class="f" data-pname value="${esc(editing?P.chips[editing].name:P.name||'')}" aria-label="Name" style="font:700 20px Rajdhani,sans-serif;height:38px;margin:4px 0">
<p class="idesc">${editing?'You are editing a chip. Chip Input and Chip Output nodes (in the Chips list) become its sockets. Every copy of the chip updates.':'Select a node to edit its properties. Double-click the board or press Space to search and add a node.'}</p>
${editing?'<div class="ibtns"><button class="hb on" data-act="back">Back to main board</button></div>':`<div class="sec">Display</div><div class="row"><label>Background</label><div class="cpk"><input type="color" data-dbg value="${esc(P.disp.bg||'#050809')}" aria-label="Display background"></div></div>`}
<div class="sec">Controls</div><pre class="ref">Drag empty board      box select
Right/middle drag     pan
Wheel                 zoom
Shift/Ctrl + drag     add to selection
Double-click / Space  add node
Drag wire to nothing  add + connect
Ctrl C / V / D        copy, paste, duplicate
Ctrl G                make chip
Del                   delete
Ctrl Z / Y            undo, redo
F                     fit view</pre>`;}
// ---- Stored data: live, editable state for nodes that remember things ----
const pAny=s=>{s=String(s);if(s.trim()!==''&&!isNaN(+s))return +s;if(s==='true'||s==='on')return true;if(s==='false'||s==='off')return false;return s;};
const shAny=v=>v===undefined||v===null?'':typeof v==='boolean'?(v?'on':'off'):typeof v==='number'?fmtN(v):typeof v==='object'?JSON.stringify(v):String(v);
const lines=s=>String(s).split('\n').filter((x,i,a)=>!(i===a.length-1&&x===''));
const STORE={
 CLOCK:[['Ticks','num',c=>c.st.n|0,(c,v)=>{c.st.n=v|0;}],['State','bool',c=>!!c.st.s,(c,v)=>{c.st.s=v;}]],
 DELAY:[['Waiting','num',c=>c.st.p|0]],
 GATE:[['Open','bool',c=>c.wired('open')?!!c.get('open'):!!(c.st.o??c.get('open')),(c,v)=>{c.st.o=v;}]],
 STEPR:[['Active lane','num',c=>(c.st.i|0)+1,(c,v)=>{c.st.i=clamp((v|0)-1,0,srN(c.n)-1);c.fire('stepped');}]],
 OSC:[['Phase (0-1)','num',c=>+((c.st.p||0)%1).toFixed(4),(c,v)=>{c.st.p=((v%1)+1)%1;}]],
 TWEEN:[['Progress (0-1)','num',c=>+clamp(c.st.t??1,0,1).toFixed(4),(c,v)=>{c.st.t=clamp(v,0,1);}],['Running','bool',c=>!!c.st.r,(c,v)=>{c.st.r=v?1:0;}]],
 SPRING:[['Value','num',c=>+(c.st.x??0).toFixed(4),(c,v)=>{c.st.x=v;c.st.v=0;}]],
 SERVO:[['Angle','num',c=>+(c.st.a??0).toFixed(3),(c,v)=>{c.st.a=v;}]],
 PISTON:[['Position (0-1)','num',c=>+(c.st.p||0).toFixed(4),(c,v)=>{c.st.p=clamp(v,0,1);}]],
 ROBOARM:[['Shoulder','num',c=>+(c.st.s??0).toFixed(2),(c,v)=>{c.st.s=v;}],['Elbow','num',c=>+(c.st.e??0).toFixed(2),(c,v)=>{c.st.e=v;}]],
 PHYS:[['Balls','num',c=>(c.st.b||[]).length],['Paddle hits','num',c=>c.st.hits|0,(c,v)=>{c.st.hits=v|0;}]],
 CONVEY:[['Delivered total','num',c=>c.st.n|0,(c,v)=>{c.st.n=v|0;}],['On belt','num',c=>(c.st.it||[]).length]],
 DROPPER:[['Dropped','num',c=>c.st.n|0,(c,v)=>{c.st.n=v|0;}]],
 BIN:[['Total','num',c=>c.st.n|0,(c,v)=>{c.st.n=v|0;}],['Sum of values','num',c=>c.st.sum||0,(c,v)=>{c.st.sum=v;}]],
 THERMO:[['Temperature','num',c=>+(c.st.t??20).toFixed(2),(c,v)=>{c.st.t=v;}]],
 TURBINE:[['Speed (turns/s)','num',c=>+(c.st.s||0).toFixed(3),(c,v)=>{c.st.s=v;}]],
 ENVSET:[['Objects in world','num',()=>WLD.objs.length]],
 SEQ:[['Step','num',c=>c.st.i|0,(c,v)=>{c.st.i=clamp(v|0,0,sqN(c)-1);}]],
 COUNTER:[['Value','num',c=>c.st.v??c.get('start'),(c,v)=>{c.st.v=v;}]],
 RANDOM:[['Value','num',c=>c.st.v??0,(c,v)=>{c.st.v=v;}]],
 TIMER:[['Elapsed (ms)','num',c=>Math.round(c.st.t||0),(c,v)=>{c.st.t=Math.max(0,v);}],['Running','bool',c=>!!c.st.r,(c,v)=>{c.st.r=v?1:0;}]],
 SWITCH:[['On','bool',c=>!!c.st.s,(c,v)=>swSet(c,v)]],
 SRL:[['Q','bool',c=>!!c.st.q,(c,v)=>{c.st.q=v?1:0;}]],
 DFF:[['Q','bool',c=>!!c.st.q,(c,v)=>{c.st.q=v;}]],
 TFF:[['Q','bool',c=>!!c.st.q,(c,v)=>{c.st.q=v;}]],
 SENDTXT:[['Last sent','text',c=>c.st.o??'',(c,v)=>{c.st.o=v;}]],
 SENDVAL:[['Last sent','any',c=>c.st.o??0,(c,v)=>{c.st.o=v;}]],
 VAR:[['Value','any',c=>{const nm=c.get('name');return nm in W.vars?W.vars[nm]:c.get('initial');},(c,v)=>setVar(c.get('name'),v)]],
 VARW:[['Variable now','any',c=>{const nm=c.get('name');return nm in W.vars?W.vars[nm]:varInit(nm);},(c,v)=>setVar(c.get('name'),v)]],
 LIST:[['Items (one per line)','list',c=>W.lists[c.get('name')]||[],(c,v)=>lst(c,a=>{a.length=0;a.push(...v);})]],
 RAM:[['Contents (address = value)','map',c=>c.st.m||[],(c,v)=>{c.st.m=v;}]],
 REG:[['Value','any',c=>c.st.v??'',(c,v)=>{c.st.v=v;}]],
 UITOG:[['On','bool',c=>!!c.st.on,(c,v)=>tgSet(c.r,v)]],
 UISLD:[['Value','num',c=>c.st.v??0,(c,v)=>{c.st.v=v;c.fire('changed');}]],
 UITB:[['Text','text',c=>c.st.t||'',(c,v)=>{c.st.t=v;c.st.sv=1;c.fire('changed');}]],
 UIREP:[['Last index','num',c=>c.st.i|0,(c,v)=>{c.st.i=v|0;}],['Last label','text',c=>c.st.l||'',(c,v)=>{c.st.l=v;}]],
 UICON:[['Lines','list',c=>c.st.l||[],(c,v)=>{c.st.l=v.map(String);c.st.d=1;}]],
 SCRIPT:[['Variables','json',c=>c.st.vars||{},(c,v)=>{c.st.vars=v;}],['Text out','text',c=>c.st.txt||'',(c,v)=>{c.st.txt=v;}],['Number out','num',c=>c.st.num||0,(c,v)=>{c.st.num=v;}],['Runs','num',c=>c.st.runs|0,(c,v)=>{c.st.runs=v|0;}]],
 KNOB:[['Value','num',c=>c.st.v??0,(c,v)=>knobSet(c,v)]],
 LEVER:[['On','bool',c=>!!c.st.s,(c,v)=>lvSet(c,v)]],
 ARCADE:[['Press count','num',c=>c.st.n|0,(c,v)=>{c.st.n=v|0;}]],
 NUMPAD:[['Entry','text',c=>c.st.e||'',(c,v)=>{c.st.e=String(v);}],['Last entered','text',c=>c.st.sb||'',(c,v)=>{c.st.sb=String(v);}]],
 FADER:[['Value','num',c=>c.st.v??0,(c,v)=>{c.st.v=+v||0;}]],
 TEXTIN:[['Text','text',c=>c.st.t||'',(c,v)=>{c.st.t=String(v);c.st.sync=1;}]],
 SELECT:[['Position','num',c=>c.st.i|0,(c,v)=>{c.st.i=v|0;}]],
 KEYPAD:[['Entry','text',c=>c.st.e||'',(c,v)=>{c.st.e=v;}],['Last key','text',c=>c.st.k||'',(c,v)=>{c.st.k=v;}]],
 DOOR:[['Position (0-1)','num',c=>c.st.p||0,(c,v)=>{c.st.p=clamp(v,0,1);}]],
 DICE:[['Value','num',c=>c.st.v|0,(c,v)=>{c.st.v=v|0;}]],
 FAN:[['Speed (turns/s)','num',c=>+(c.st.s||0).toFixed(3),(c,v)=>{c.st.s=v;}]],
};
function stShow(f,v){switch(f[1]){case'num':return fmtN(+v||0);case'bool':return v?'On':'Off';case'list':return v.map(shAny).join('\n');case'json':return JSON.stringify(v,null,1);case'map':return Object.keys(v).filter(k=>v[k]!==undefined&&v[k]!=='').map(k=>k+' = '+shAny(v[k])).join('\n');default:return f[1]==='any'?shAny(v):String(v);}}
function stParse(f,s){switch(f[1]){case'num':if(s.trim()===''||isNaN(+s))throw new Error('Enter a number');return +s;case'list':return lines(s).map(pAny);case'json':return s.trim()?JSON.parse(s):{};
 case'map':{const m=[];for(const ln of lines(s)){if(!ln.trim())continue;const i=ln.indexOf('=');if(i<0||isNaN(parseInt(ln.slice(0,i))))throw new Error('Use "address = value" on each line');m[parseInt(ln.slice(0,i))]=pAny(ln.slice(i+1).trim());}return m;}
 case'any':return pAny(s);default:return s;}}
function storeHTML(n,r){const F=STORE[n.type];if(!F)return'';if(editing)return'';
 if(n.off)return`<div class="sec">Stored data</div><p class="idesc">This node is disabled, so it holds nothing right now.</p>`;if(!r)return'';
 return`<div class="sec">Stored data <span class="live">live</span></div>`+F.map((f,i)=>{const v=stShow(f,f[2](r.c)),ro=!f[3];const big=['list','json','map'].includes(f[1]);
  const fld=f[1]==='bool'?`<button class="tgb${v==='On'?' on':''}" data-sdb="${i}"${ro?' disabled':''}>${v}</button>`:big?`<textarea class="f st" data-sd="${i}" spellcheck="false"${ro?' readonly':''}>${esc(v)}</textarea>`:`<input class="f" data-sd="${i}" value="${esc(v)}"${ro?' readonly':''}>`;
  return`<div class="row${big?' stbig':''}"><label>${esc(f[0])}</label>${fld}</div>`;}).join('')+`<p class="idesc sthint">Edit to change what it holds right now. Enter or click away to apply.</p>`;}
function storeSet(i,raw){const n=sel.size===1&&byId([...sel][0]);const r=n&&!editing&&root&&root.R.get(n.id);const f=r&&STORE[n.type]&&STORE[n.type][i];if(!f||!f[3])return;
 try{const v=typeof raw==='boolean'?raw:stParse(f,raw);bump();f[3](r.c,v);bump();toast(`${f[0]} set`);}catch(e){toast(e.message||'Could not read that value');}storeSync(1);}
function storeSync(force){const n=sel.size===1&&byId([...sel][0]);const r=n&&!editing&&root&&root.R.get(n.id);const F=n&&STORE[n.type];if(!r||!F)return;
 for(const el of $('#insp').querySelectorAll('[data-sd],[data-sdb]')){if(!force&&document.activeElement===el)continue;const f=F[+(el.dataset.sd??el.dataset.sdb)];if(!f)continue;const v=stShow(f,f[2](r.c));
  if(el.dataset.sdb!==undefined){if(el.textContent!==v){el.textContent=v;el.classList.toggle('on',v==='On');}}else if(el.value!==v)el.value=v;}}
$('#insp').addEventListener('change',e=>{const t=e.target;if(t.dataset.sd!==undefined)storeSet(+t.dataset.sd,t.value);});
$('#insp').addEventListener('keydown',e=>{const t=e.target;if(t.dataset.sd===undefined)return;if(e.key==='Enter'&&(t.tagName==='INPUT'||e.ctrlKey)){e.preventDefault();t.blur();}if(e.key==='Escape'){e.stopPropagation();storeSync(1);t.blur();}});
$('#insp').addEventListener('click',e=>{const b=e.target.closest('[data-sdb]');if(b)storeSet(+b.dataset.sdb,!b.classList.contains('on'));});
setInterval(()=>{if(sel.size===1&&!editing&&root)storeSync(0);},200);
let editSnap=null;
$('#insp').addEventListener('focusin',e=>{if(e.target.matches('[data-f],[data-label],[data-wid],[data-chipname],[data-pname],[data-rt],[data-rc]'))editSnap=snap();});
function setProp(n,k,v){if(editSnap){pushUndo(editSnap);editSnap=null;}n.p=n.p||{};n.p[k]=v;const d=getDef(n);const struct=d&&(d.io||d.cfg.some(s=>s.k===k));
 if(struct){const io=ioOf(n,d);G.wires=G.wires.filter(w=>!(w.t[0]===n.id&&!io.im[w.t[1]])&&!(w.f[0]===n.id&&!io.om[w.f[1]]));}
 rerenderNode(n);renderWires();changed(struct||editing);if(n.type==='CIN'||n.type==='COUT')for(const k in chipCache)delete chipCache[k];}
$('#insp').addEventListener('input',e=>{const t=e.target;
 if(selR&&t.matches('[data-rt],[data-rc]')){const r=(G.regions||[]).find(x=>x.id===selR);if(!r)return;if(editSnap){pushUndo(editSnap);editSnap=null;}if(t.matches('[data-rt]'))r.title=t.value;else{if(!/^#[0-9a-f]{6}$/i.test(t.value))return;r.color=t.value;t.parentNode.querySelectorAll('input').forEach(x=>{if(x!==t)x.value=t.value;});}renderRegions();save();return;}const n=sel.size===1&&byId([...sel][0]);
 if(t.matches('[data-pname]')){if(editing){P.chips[editing].name=t.value||'Chip';for(const k in chipCache)delete chipCache[k];}else P.name=t.value;renderCrumb();save();return;}
 if(t.matches('[data-dbg]')){P.disp.bg=t.value;$('#dscr').style.background=t.value;save();return;}
 if(!n)return;
 if(t.matches('[data-wid]')){const v=t.value.trim();if(editSnap){pushUndo(editSnap);editSnap=null;}if(!v||v===sfIdDef(n))delete n.wid;else n.wid=v;save();const db=$('#insp [data-act="widdef"]');if(!!n.wid!==!!db){const pos=t.selectionStart;renderInsp();const ni=$('#insp [data-wid]');if(ni){ni.focus();try{ni.setSelectionRange(pos,pos);}catch(e){}}}return;}
 if(t.matches('[data-label]')){if(editSnap){pushUndo(editSnap);editSnap=null;}n.label=t.value;rerenderNode(n);save();return;}
 if(t.matches('[data-chipname]')){const d=getDef(n);d.chip.name=t.value||'Chip';delete chipCache[d.chip.id];rerenderNode(n);renderLib();save();return;}
 if(!t.matches('[data-f]')||t.matches('[data-bool]'))return;const k=t.dataset.f,d=getDef(n),s=[...d.cfg,...ioOf(n,d).ins].find(x=>x.k===k);if(!s)return;
 let v=t.value;if(s.t==='num'||t.dataset.vt==='num'){if(v===''||isNaN(+v))return;v=+v;}if(t.dataset.vt==='bool')v=v==='true';if(s.t==='color'||t.type==='color'||t.matches('[data-hex]')){if(!/^#[0-9a-f]{6}$/i.test(v))return;const o=t.parentNode.querySelectorAll('input');o.forEach(x=>{if(x!==t)x.value=v;});}
 if(s.o.pick==='node'&&k==='target'&&n.p.target!==v){n.p.prop='';}
 if(n.type==='PROPSET'&&k==='prop'&&v){const m=nodeRef(n.p.target),pp=m&&propsOf(m,1).find(x=>x.k===v);const r=m&&!editing&&root&&root.R.get(m.id);if(pp&&r&&pp.t!=='trig'){try{const st=stOf(r,v);n.p.value=st?st[2](r.c):get(r,pp.k);}catch(e){}}}setProp(n,k,v);if(s.o.pick&&t.tagName==='SELECT')renderInsp();});
$('#insp').addEventListener('click',e=>{const t=e.target;const n=sel.size===1&&byId([...sel][0]);const a=t.closest('[data-act]');
 if(a){const act=a.dataset.act;if(act==='del')delSel();if(act==='chip')makeChip();if(act==='dup'){copySel();paste();}if(act==='open'&&n)openChip(getDef(n).chip.id);if(act==='back')closeChip();if(act==='widdef'&&n){pushUndo();delete n.wid;save();renderInsp();toast('Wireless ID is back to '+sfIdDef(n));}if(act==='cpid'&&n){const id=sfId(n);(navigator.clipboard?navigator.clipboard.writeText(id):Promise.reject()).then(()=>toast('Copied '+id),()=>toast('Wireless ID: '+id));}return;}
 if(!n)return;
 if(t.matches('[data-bool]')){editSnap=snap();const v=!t.classList.contains('on');setProp(n,t.dataset.f,v);t.classList.toggle('on',v);t.textContent=v?'On':'Off';}
 if(t.matches('[data-fire]')){const r=!editing&&root.R.get(n.id);if(r){bump();const h=r.d.on[t.dataset.fire];h&&h(r.c);}}});
// node picker: a custom list, so hovering a choice can light up that node on the board
function npkHL(id){document.body.classList.toggle('pk-on',!!id);nodesEl.querySelectorAll('.node.pk-hl').forEach(x=>x.classList.remove('pk-hl'));if(id){const el=nodesEl.querySelector(`.node[data-id="${CSS.escape(id)}"]`);if(el)el.classList.add('pk-hl');}}
function npkClose(){$('#insp').querySelectorAll('.npk-l').forEach(l=>l.hidden=true);npkHL(null);}
$('#insp').addEventListener('click',e=>{const b=e.target.closest('.npk-b');if(b){const l=b.nextElementSibling,open=l.hidden;npkClose();l.hidden=!open;if(open){const on=l.querySelector('.on');on&&on.scrollIntoView({block:'nearest'});}e.stopPropagation();return;}
 const it=e.target.closest('.npk-i');if(!it)return;e.stopPropagation();const n=sel.size===1&&byId([...sel][0]);const k=it.closest('.npk').dataset.npk;npkClose();if(!n)return;const v=it.dataset.v;
 editSnap=snap();if(k==='target'&&n.p.target!==v)n.p.prop='';setProp(n,k,v);renderInsp();},true);
$('#insp').addEventListener('mouseover',e=>{const it=e.target.closest('.npk-i');if(it)npkHL(it.dataset.nid||null);});
$('#insp').addEventListener('mouseleave',()=>npkHL(null));
document.addEventListener('pointerdown',e=>{if(!e.target.closest('.npk'))npkClose();},true);
setInterval(()=>{if(sel.size!==1||editing||!root)return;const r=root.R.get([...sel][0]);if(!r)return;bump();for(const b of $('#insp').querySelectorAll('[data-now]')){const s=r.io.im[b.dataset.now];if(s){const x=show(get(r,s.k),s.t);if(b.textContent!==x)b.textContent=x;}}},200);

/* ======================= POINTER ======================= */
function nodeTargets(nid){if(nid&&!sel.has(nid))selectOnly(nid);return G.nodes.filter(n=>sel.has(n.id));}
function openCtx(cx,cy,nid){closeCtx();const el=$('#ctx'),r=$('#mid').getBoundingClientRect();let h='';
 if(nid&&byId(nid)){const ns=nodeTargets(nid),many=ns.length>1,allOff=ns.every(n=>n.off),allMin=ns.every(n=>n.min);const sfx=many?` (${ns.length})`:'';
  h=`<b>${many?ns.length+' nodes':esc(ns[0].label||getDef(ns[0])?.n||'Node')}</b>${isTouchUI()&&!many?'<button data-cx="edit">Edit properties</button>':''}${isTouchUI()?'<button data-cx="selm">Select more…</button>':''}<button data-cx="dup">Duplicate${sfx}<small>Ctrl D</small></button><button data-cx="min">${allMin?'Expand':'Collapse'}${sfx}<small>dbl-click title</small></button><button data-cx="off">${allOff?'Enable':'Disable'}${sfx}</button>${!many&&!editing&&canPop(RT(ns[0].id)?.d)?(POPD.has(ns[0].id)?'<button data-cx="popb">Bring back to board</button>':'<button data-cx="pop">Open in its own window<small>drag off edge</small></button>'):''}${many?`<button data-cx="chip">Make chip<small>Ctrl G</small></button>`:''}<button data-cx="del" class="dz">Delete${sfx}<small>Del</small></button>`;}
 else{const p=toWorld(cx,cy);el._p=p;h=`<b>Board</b><button data-cx="add">Add node…<small>Space</small></button>${clipB?'<button data-cx="paste">Paste<small>Ctrl V</small></button>':''}<button data-cx="region">Add region</button><button data-cx="fit">Fit view<small>F</small></button>`;}
 el.innerHTML=h;el.classList.add('on');el.style.left=clamp(cx-r.left,4,r.width-210)+'px';el.style.top=clamp(cy-r.top,4,r.height-el.offsetHeight-6)+'px';el._c=[cx,cy];}
function closeCtx(){const el=$('#ctx');if(el)el.classList.remove('on');}
function toggleNodes(ns,k){if(!ns.length)return;pushUndo();const v=!ns.every(n=>n[k]);ns.forEach(n=>{n[k]=v;});renderNodes();renderWires();changed(k==='off');renderInsp();}
document.addEventListener('pointerdown',e=>{if(!e.target.closest('#ctx'))closeCtx();},true);
function selectOnly(id,add){if(selR){selR=null;renderRegions();}if(!add)sel.clear();if(id){if(add&&sel.has(id))sel.delete(id);else sel.add(id);}selW=null;nodesEl.querySelectorAll('.node').forEach(e=>e.classList.toggle('sel',sel.has(e.dataset.id)));renderWires();renderInsp();updStat();}
stage.addEventListener('contextmenu',e=>e.preventDefault());
stage.addEventListener('pointerdown',e=>{const t=e.target;
 {const ae=document.activeElement;if(ae&&ae!==document.body&&ae.matches&&ae.matches('input,textarea,select,[contenteditable]')&&!t.closest('.devhost'))ae.blur();}
 if(e.button===1||e.button===2){if(t.closest('input,textarea,select'))return;e.preventDefault();closeQA();closeCtx();drag={k:'pan',sx:e.clientX,sy:e.clientY,vx:view.x,vy:view.y,btn:e.button,nid:t.closest('.node')?.dataset.id};stage.classList.add('pan');return;}if(t.closest('input,textarea,select'))return;closeCtx();
 const xb=t.closest('[data-tog],[data-push]');if(xb){const r=!editing&&root.R.get(t.closest('.node').dataset.id);if(r&&W.run){bump();const h=r.d.on[xb.dataset.push!==undefined?'press':'toggle'];h&&h(r.c);live();}return;}
 if(t.closest('.devhost')&&t.closest('.devhost').firstChild){if(e.button===0)return;}
 if(t.closest('[data-pulse]')){const r=!editing&&root.R.get(t.closest('.node').dataset.id);if(r&&W.run){r.st.h=1;r.st.l=!r.st.l;r.st.until=W.now+Math.max(0,get(r,'hold'))*1000;bump();fire(r,'go');const up=()=>{r.st.h=0;r.st.until=W.now+Math.max(0,get(r,'hold'))*1000;bump();window.removeEventListener('pointerup',up);window.removeEventListener('pointercancel',up);};window.addEventListener('pointerup',up);window.addEventListener('pointercancel',up);}return;}
 if(t.closest('[data-cl]')){const n=byId(t.closest('.node').dataset.id);pushUndo();n.cl=!isCl(n,layout.get(n.id).io);rerenderNode(n);renderWires();save();return;}
 e.preventDefault();window.getSelection()?.removeAllRanges();closeQA();tipEl.classList.remove('on');const p=toWorld(e.clientX,e.clientY);
 const pin=t.closest('.pin');if(pin&&(t.closest('.sk')||(e.pointerType==='touch'&&!pin.closest('.node.min')))){const n=byId(pin.closest('.node').dataset.id),k=pin.dataset.k,key=pin.dataset.p,L=layout.get(n.id);const s=(k==='o'?L.io.om:L.io.im)[key];
  if(k==='o')drag={k:'wire',from:[n.id,key],t:s.t,anchor:sockPos(n,'o',key),pt:p,sx:e.clientX,sy:e.clientY};
  else{const ex=G.wires.find(w=>w.t[0]===n.id&&w.t[1]===key);if(ex&&e.pointerType==='touch'){const a=byId(ex.f[0]);drag={k:'wgrab',w:ex,near:'t',sx:e.clientX,sy:e.clientY,pa:sockPos(a,'o',ex.f[1]),pz:sockPos(n,'i',key),ta:layout.get(a.id).io.om[ex.f[1]]?.t||'any',tz:s.t};renderWires();return;}if(ex){const before=snap();G.wires=G.wires.filter(w=>w!==ex);const a=byId(ex.f[0]);const sa=layout.get(a.id).io.om[ex.f[1]];drag={k:'wire',from:ex.f,t:sa?sa.t:s.t,anchor:sockPos(a,'o',ex.f[1]),pt:p,before};changed();}
   else drag={k:'wire',to:[n.id,key],t:s.t,anchor:sockPos(n,'i',key),pt:p,sx:e.clientX,sy:e.clientY};}
  renderWires();return;}
 const nd=t.closest('.node');if(nd){const id=nd.dataset.id;if(e.shiftKey||e.ctrlKey||e.metaKey||selMode){selectOnly(id,true);return;}if(!sel.has(id))selectOnly(id);
  drag={k:'node',ids:[...sel],o:[...sel].map(i=>{const n=byId(i);return{n,x0:n.x,y0:n.y,dx:p.x-n.x,dy:p.y-n.y,el:nodesEl.querySelector(`[data-id="${i}"]`)};}),wp:inWires(sel),before:snap(),moved:false};return;}
 const wpd=t.closest('[data-wp]');if(wpd){const[wid,i]=wpd.dataset.wp.split(':');const w=G.wires.find(x=>x.id===wid);if(w){drag={k:'wpt',w,i:+i,before:snap(),moved:false};}return;}
 const wgp=t.closest('[data-w]');if(wgp){const w=G.wires.find(x=>x.id===wgp.dataset.w);if(w){const a=byId(w.f[0]),z=byId(w.t[0]),pa=sockPos(a,'o',w.f[1]),pz=sockPos(z,'i',w.t[1]);
  const dEnd=Math.min(Math.hypot(p.x-pa.x,p.y-pa.y),Math.hypot(p.x-pz.x,p.y-pz.y))*view.z;
  if(dEnd>45){drag={k:'wbend',w,p0:p,sx:e.clientX,sy:e.clientY,before:snap()};return;}
  drag={k:'wgrab',w,near:Math.hypot(p.x-pa.x,p.y-pa.y)<Math.hypot(p.x-pz.x,p.y-pz.y)?'f':'t',sx:e.clientX,sy:e.clientY,pa,pz,ta:layout.get(a.id).io.om[w.f[1]]?.t||'any',tz:layout.get(z.id).io.im[w.t[1]]?.t||'any'};}return;}
 const rg=t.closest('.reg');if(rg&&(t.closest('.rh')||t.closest('.rrs'))){const r=G.regions.find(x=>x.id===rg.dataset.r);if(r){sel.clear();selW=null;nodesEl.querySelectorAll('.node.sel').forEach(x=>x.classList.remove('sel'));selR=r.id;renderRegions();renderWires();renderInsp();updStat();
   if(t.closest('.rrs'))drag={k:'rres',r,sx:e.clientX,sy:e.clientY,w:r.w,h:r.h,before:snap()};
   else{const inside=G.nodes.filter(n=>{const L=layout.get(n.id);return L&&n.x>=r.x&&n.y>=r.y&&n.x+L.w<=r.x+r.w&&n.y+L.h<=r.y+r.h;});drag={k:'reg',r,p0:p,rx:r.x,ry:r.y,wp:inWires(new Set(inside.map(n=>n.id))),o:inside.map(n=>({n,x:n.x,y:n.y,el:nodesEl.querySelector(`[data-id="${n.id}"]`)})),before:snap(),moved:false};}}return;}
 if(e.pointerType==='touch'&&!e.shiftKey&&!selMode){selectOnly(null);drag={k:'pan',sx:e.clientX,sy:e.clientY,vx:view.x,vy:view.y};stage.classList.add('pan');return;}
 drag={k:'box',sx:e.clientX,sy:e.clientY,p0:p,add:e.shiftKey||e.ctrlKey||e.metaKey||selMode};});
window.addEventListener('pointermove',e=>{if(!drag)return;
 if(drag.k==='pan'){view.x=drag.vx+e.clientX-drag.sx;view.y=drag.vy+e.clientY-drag.sy;setView();}
 else if(drag.k==='node'){const p=toWorld(e.clientX,e.clientY);drag.moved=true;{const one=drag.o.length===1&&RT(drag.o[0].n.id),ok=one&&canPop(one.d);popHintShow(outside(e)?(ok?'Let go to give '+(drag.o[0].n.label||one.d.n)+' its own window':drag.o.length>1?'Drag one device at a time to give it its own window':'Only devices like lamps, screens and buttons can get their own window'):'');}for(const o of drag.o){o.n.x=p.x-o.dx;o.n.y=p.y-o.dy;if(o.el){o.el.style.left=o.n.x+'px';o.el.style.top=o.n.y+'px';}}if(drag.wp.length){const o=drag.o[0];shiftPts(drag.wp,o.n.x-o.x0,o.n.y-o.y0);}renderWires();}
 else if(drag.k==='wire'){drag.pt=toWorld(e.clientX,e.clientY);renderWires();}
 else if(drag.k==='wgrab'&&Math.hypot(e.clientX-drag.sx,e.clientY-drag.sy)>6){const g=drag,before=snap();G.wires=G.wires.filter(x=>x!==g.w);selW=null;changed();
  drag=g.near==='t'?{k:'wire',from:g.w.f,t:g.ta,anchor:g.pa,pt:toWorld(e.clientX,e.clientY),before}:{k:'wire',to:g.w.t,t:g.tz,anchor:g.pz,pt:toWorld(e.clientX,e.clientY),before};renderWires();}
 else if(drag.k==='wbend'&&Math.hypot(e.clientX-drag.sx,e.clientY-drag.sy)>5){const w=drag.w;w.pts=w.pts||[];const i=segIndex(w,drag.p0);w.pts.splice(i,0,{x:drag.p0.x,y:drag.p0.y});drag={k:'wpt',w,i,before:drag.before,moved:true};movePt(w,i,toWorld(e.clientX,e.clientY));renderWires();}
 else if(drag.k==='wpt'){drag.moved=true;movePt(drag.w,drag.i,toWorld(e.clientX,e.clientY));renderWires();}
 else if(drag.k==='reg'){const p=toWorld(e.clientX,e.clientY),dx=p.x-drag.p0.x,dy=p.y-drag.p0.y;drag.moved=true;drag.r.x=drag.rx+dx;drag.r.y=drag.ry+dy;const el=$('#regions').querySelector(`[data-r="${drag.r.id}"]`);if(el){el.style.left=drag.r.x+'px';el.style.top=drag.r.y+'px';}for(const o of drag.o){o.n.x=o.x+dx;o.n.y=o.y+dy;if(o.el){o.el.style.left=o.n.x+'px';o.el.style.top=o.n.y+'px';}}shiftPts(drag.wp,dx,dy);renderWires();}
 else if(drag.k==='rres'){drag.r.w=Math.max(160,drag.w+(e.clientX-drag.sx)/view.z);drag.r.h=Math.max(80,drag.h+(e.clientY-drag.sy)/view.z);const el=$('#regions').querySelector(`[data-r="${drag.r.id}"]`);if(el){el.style.width=drag.r.w+'px';el.style.height=drag.r.h+'px';}}
 else if(drag.k==='box'){const b=$('#selbox'),r=$('#mid').getBoundingClientRect();b.style.display='block';b.style.left=Math.min(e.clientX,drag.sx)-r.left+'px';b.style.top=Math.min(e.clientY,drag.sy)-r.top+'px';b.style.width=Math.abs(e.clientX-drag.sx)+'px';b.style.height=Math.abs(e.clientY-drag.sy)+'px';}
 else if(drag.k==='new'){drag.g.style.left=e.clientX+8+'px';drag.g.style.top=e.clientY+8+'px';if(Math.hypot(e.clientX-drag.sx,e.clientY-drag.sy)>6)drag.moved=true;}});
window.addEventListener('pointerup',e=>{if(!drag)return;const d=drag;drag=null;stage.classList.remove('pan');
 if(d.k==='pan'&&d.btn===2&&Math.hypot(e.clientX-d.sx,e.clientY-d.sy)<5){openCtx(e.clientX,e.clientY,d.nid);return;}
 if(d.k==='wpt'){if(d.moved){pushUndo(d.before);save();}else{selW=d.w.id;sel.clear();nodesEl.querySelectorAll('.node.sel').forEach(x=>x.classList.remove('sel'));renderInsp();}renderWires();}
 if(d.k==='wgrab'||d.k==='wbend'){selW=d.w.id;sel.clear();nodesEl.querySelectorAll('.node.sel').forEach(x=>x.classList.remove('sel'));renderWires();renderInsp();}
 if(d.k==='node')popHintShow('');
 if(d.k==='node'&&d.moved&&d.o.length===1&&outside(e)&&canPop(RT(d.o[0].n.id)?.d)){const o=d.o[0];o.n.x=o.x0;o.n.y=o.y0;if(o.el){o.el.style.left=o.n.x+'px';o.el.style.top=o.n.y+'px';}if(d.wp.length)shiftPts(d.wp,0,0);renderNodes();renderWires();devPop(o.n.id,e.screenX,e.screenY);return;}
 if(d.k==='node'&&d.moved){for(const o of d.o){o.n.x=Math.round(o.n.x/10)*10;o.n.y=Math.round(o.n.y/10)*10;if(o.el){o.el.style.left=o.n.x+'px';o.el.style.top=o.n.y+'px';}}if(d.wp.length){const o=d.o[0];shiftPts(d.wp,o.n.x-o.x0,o.n.y-o.y0);}pushUndo(d.before);renderWires();save();}
 if(d.k==='reg'&&d.moved){const sx=Math.round(d.r.x/10)*10-d.r.x,sy=Math.round(d.r.y/10)*10-d.r.y;d.r.x+=sx;d.r.y+=sy;for(const o of d.o){o.n.x+=sx;o.n.y+=sy;}shiftPts(d.wp,d.r.x-d.rx,d.r.y-d.ry);pushUndo(d.before);renderNodes();renderWires();save();}
 if(d.k==='rres'){d.r.w=Math.round(d.r.w/10)*10;d.r.h=Math.round(d.r.h/10)*10;pushUndo(d.before);renderRegions();save();}
 if(d.k==='box'){$('#selbox').style.display='none';if(Math.hypot(e.clientX-d.sx,e.clientY-d.sy)<4){if(!d.add)selectOnly(null);return;}const p1=toWorld(e.clientX,e.clientY),x0=Math.min(d.p0.x,p1.x),x1=Math.max(d.p0.x,p1.x),y0=Math.min(d.p0.y,p1.y),y1=Math.max(d.p0.y,p1.y);if(!d.add)sel.clear();selW=null;
  for(const n of G.nodes){const L=layout.get(n.id);if(L&&n.x<x1&&n.x+L.w>x0&&n.y<y1&&n.y+L.h>y0)sel.add(n.id);}selectOnly(null,true);}
 if(d.k==='wire'){const el=document.elementFromPoint(e.clientX,e.clientY);const pin=el&&el.closest&&el.closest('.pin');let done=false;
  if(pin&&stage.contains(pin)){const n=byId(pin.closest('.node').dataset.id),k=pin.dataset.k,key=pin.dataset.p,L=layout.get(n.id);const s=(k==='o'?L.io.om:L.io.im)[key];
   if(d.from&&k==='i'&&okLink(d.t,s.t)){pushUndo(d.before);link(d.from,[n.id,key]);done=true;}else if(d.to&&k==='o'&&okLink(s.t,d.t)){pushUndo(d.before);link([n.id,key],d.to);done=true;}}
  if(!done&&!d.before&&wireTapped(d,e)){return;}
  if(!done&&d.before)pushUndo(d.before);
  if(!done&&!d.before&&!(pin)&&stage.contains(el)){renderWires();changed();openQA(e.clientX,e.clientY,{from:d.from,to:d.to,t:d.t});return;}
  renderNodes();renderWires();changed();renderInsp();}
 if(d.k==='new'){d.g.remove();const r=stage.getBoundingClientRect();let p;if(d.moved&&e.clientX>r.left&&e.clientX<r.right&&e.clientY>r.top&&e.clientY<r.bottom)p=toWorld(e.clientX-20,e.clientY-10);else if(!d.moved){const k=G.nodes.length%6;p=toWorld(r.left+r.width*.35+k*16,r.top+r.height*.4+k*16);}if(p)addNode(d.type,p.x,p.y);closeDrawers();}});
stage.addEventListener('dblclick',e=>{const wpd=e.target.closest('[data-wp]');if(wpd){const[wid,i]=wpd.dataset.wp.split(':');const w=G.wires.find(x=>x.id===wid);if(w&&w.pts){pushUndo();w.pts.splice(+i,1);if(!w.pts.length)delete w.pts;renderWires();save();}return;}if(e.target.closest('.node,[data-w],.reg .rh')){return;}openQA(e.clientX,e.clientY);});
stage.addEventListener('wheel',e=>{e.preventDefault();{let dy=e.deltaY*(e.deltaMode===1?33:e.deltaMode===2?400:1);dy=clamp(dy,-120,120);zoomAt(Math.exp(-dy*.0012),e.clientX,e.clientY);};},{passive:false});
$('#libl').addEventListener('pointerdown',e=>{const b=e.target.closest('[data-type]');if(!b||e.button>0||e.pointerType==='touch')return;e.preventDefault();const g=b.cloneNode(true);g.className+=' ghost';Object.assign(g.style,{position:'fixed',zIndex:90,pointerEvents:'none',background:'var(--p2)',width:'180px',left:e.clientX+8+'px',top:e.clientY+8+'px',boxShadow:'0 0 0 2px var(--ac),0 12px 24px #0006',borderRadius:'10px'});document.body.appendChild(g);drag={k:'new',type:b.dataset.type,g,sx:e.clientX,sy:e.clientY,moved:false};});
document.addEventListener('dragstart',e=>e.preventDefault());
let mouse={x:0,y:0};window.addEventListener('pointermove',e=>{mouse={x:e.clientX,y:e.clientY};},{passive:true});
window.addEventListener('keydown',e=>{const inField=e.target.closest&&e.target.closest('input,textarea,select');
 if(keysOn&&!inField){if(e.key==='Escape'){setKeys(false);return;}if(keyEv(e,true)){e.preventDefault();return;}if(!e.ctrlKey&&!e.metaKey)return;}
 if(inField)return;const m=e.ctrlKey||e.metaKey,k=e.key.toLowerCase();
 if(e.key==='Delete'||e.key==='Backspace'){e.preventDefault();delSel();}
 else if(m&&k==='z'){e.preventDefault();e.shiftKey?redo():undo();}else if(m&&k==='y'){e.preventDefault();redo();}
 else if(m&&k==='c'){copySel();}else if(m&&k==='v'){e.preventDefault();paste(toWorld(mouse.x,mouse.y));}else if(m&&k==='d'){e.preventDefault();copySel();paste();}
 else if(m&&k==='g'){e.preventDefault();makeChip();}else if(m&&k==='a'){e.preventDefault();G.nodes.forEach(n=>sel.add(n.id));selectOnly(null,true);}
 else if(k==='f'&&!m)fit();else if(e.key===' '&&!m){const r=stage.getBoundingClientRect();if(mouse.x>r.left&&mouse.x<r.right&&mouse.y>r.top&&mouse.y<r.bottom){e.preventDefault();openQA(mouse.x,mouse.y);}}
 else if(e.key==='Escape'){if($('#ctx').classList.contains('on'))closeCtx();else if(!$('#modal').hidden)closeModal();else if(qa)closeQA();else pauseMenu();}});
window.addEventListener('keyup',e=>{if(keysOn)keyEv(e,false);});

/* ======================= TOOLTIPS ======================= */
const tipEl=$('#ptip');
function setTT(){const b=$('#hT');b.classList.toggle('on',!!PR.tt);b.textContent=PR.tt?'Tooltips on':'Tooltips off';if(!PR.tt)tipEl.classList.remove('on');}
$('#hT').onclick=()=>{PR.tt=PR.tt?0:1;save();setTT();};
nodesEl.addEventListener('pointerover',e=>{const pin=e.target.closest('.pin');if(!PR.tt||!pin||drag)return;const n=byId(pin.closest('.node').dataset.id);if(!n)return;const L=layout.get(n.id),k=pin.dataset.k,s=(k==='o'?L.io.om:L.io.im)[pin.dataset.p];if(!s)return;
 let v='';if(!editing&&root){const r=root.R.get(n.id);if(r&&s.t!=='trig'&&s.t!=='ui'){bump();v=show(k==='o'?pull(r,s.k):get(r,s.k),s.t);}}
 tipEl.innerHTML=`<b>${esc(lbl(s))}</b> <small>${k==='o'?'output':'input'} · ${TYPES[s.t]}</small><div>${esc(s.o.h||(s.t==='trig'?(k==='o'?'Sends a trigger when this happens.':'Wire a trigger here to make this happen.'):(k==='o'?'A value this node produces.':'Wire a value here, or set it in the Inspector.')))}</div>${v?`<small>Now: ${esc(v)}</small>`:''}`;
 const sk=pin.querySelector('.sk').getBoundingClientRect();tipEl.classList.add('on');const w=tipEl.offsetWidth,h=tipEl.offsetHeight;let x=k==='i'?sk.left-w-10:sk.right+10;if(x<4)x=sk.right+10;if(x+w>innerWidth-4)x=sk.left-w-10;tipEl.style.left=Math.max(4,x)+'px';tipEl.style.top=clamp(sk.top+6-h/2,4,innerHeight-h-4)+'px';});
nodesEl.addEventListener('pointerout',e=>{const pin=e.target.closest('.pin');if(pin&&!pin.contains(e.relatedTarget))tipEl.classList.remove('on');});

/* ======================= TOP BAR, DISPLAY WINDOW, MODALS ======================= */
function setRun(v){W.run=v;const b=$('#bRun');b.classList.toggle('on',v);b.textContent=v?'Running':'▶ Run machine';document.body.classList.toggle('stopped',!v);}
document.addEventListener('click',e=>{if(e.target.closest('[data-run]'))setRun(true);});
$('#bRun').onclick=()=>setRun(!W.run);
$('#bPlay').onclick=()=>setPlay(!playing);
$('#bReset').onclick=()=>{resetMachine();toast('Machine reset: state cleared and On Start fired.');};
const disp=$('#disp');
function placeDisp(){const D_=PR.disp;disp.hidden=!!D_.hidden||!!popWin;$('#bDisp').classList.toggle('on',!D_.hidden||!!popWin);if(D_.x!=null){disp.style.left=D_.x+'px';disp.style.top=D_.y+'px';disp.style.right='auto';}disp.style.width=D_.w+'px';disp.style.height=D_.h+'px';}
$('#bDisp').onclick=()=>{if(popWin&&!popWin.closed){popWin.close();popBack();return;}PR.disp.hidden=!PR.disp.hidden;placeDisp();save();};
$('#dHide').onclick=()=>{PR.disp.hidden=true;placeDisp();save();};
// ---- Pop the Display out into its own window
function popBack(){if(!popWin)return;popWin=null;if(dscr.ownerDocument!==document||!dscr.isConnected||dscr.parentNode!==disp){$('#dh').after(dscr);}placeDisp();}
function popOut(sx,sy){if(popWin&&!popWin.closed){popWin.focus();return;}let w=null;try{w=window.open('','sfdisplay','width='+Math.max(320,dscr.clientWidth||600)+',height='+Math.max(240,dscr.clientHeight||380)+(sx!=null?',left='+Math.round(sx)+',top='+Math.round(sy):''));}catch(e){}
 if(!w){toast('This page can\'t open new windows, so the Display stays in the app. You can still drag it, resize it or press Expand.');return;}
 let d;try{d=w.document;d.open();d.write('<!DOCTYPE html><html><head><meta charset="utf-8"><title>Signal Foundry · Display</title></head><body></body></html>');d.close();}catch(e){try{w.close();}catch(x){}toast('This page can\'t open new windows, so the Display stays in the app. You can still drag it, resize it or press Expand.');return;}
 const th=document.documentElement.dataset.theme;if(th)d.documentElement.dataset.theme=th;
 for(const st of document.querySelectorAll('style,link[rel=stylesheet]'))d.head.appendChild(d.importNode(st,true));
 const css=d.createElement('style');css.textContent='html,body{margin:0;height:100%;overflow:hidden;background:#000}body>#dscr{position:fixed!important;inset:0!important;border-radius:0!important;width:auto!important;height:auto!important;box-shadow:none!important}';d.head.appendChild(css);
 popWin=w;d.body.appendChild(dscr);disp.hidden=true;$('#bDisp').classList.add('on');
 const kd=e=>{if(e.target.closest&&e.target.closest('input,textarea,select'))return;KH.add(e.code);if(keyEv(e,true))e.preventDefault();},ku=e=>{KH.delete(e.code);keyEv(e,false);};
 w.addEventListener('keydown',kd);w.addEventListener('keyup',ku);w.addEventListener('blur',()=>KH.clear());
 w.addEventListener('pagehide',()=>{if(popWin===w)popBack();});
 const chk=setInterval(()=>{if(w.closed){clearInterval(chk);if(popWin===w)popBack();}},500);
 toast('The Display is in its own window now. Close that window to bring it back.');}
window.addEventListener('beforeunload',()=>{try{popWin&&popWin.close();}catch(e){}});
$('#dPop').onclick=()=>popOut();
/* ===== v6.10: drag a device (or the Display) past the edge of the window to give it its own window ===== */
const NOPOP=new Set(['SCENE','CHIN','CHOUT','PLAYER','COIN','SPIKES','ENEMY','GOAL','CHECKPT','ZONE','PLATFORM','BIN','PLATE','LASER','BUMPER','DROPPER','MAGNET']);
const canPop=d=>isBoardDev(d)&&!NOPOP.has(d.id);
const outside=e=>e.clientX<=2||e.clientY<=2||e.clientX>=innerWidth-3||e.clientY>=innerHeight-3;
const popHint=document.createElement('div');popHint.id='popHint';document.body.appendChild(popHint);
function popHintShow(t){if(t){popHint.textContent=t;popHint.classList.add('on');}else popHint.classList.remove('on');}
function popHold(nd,id,on){let h=nd.querySelector(':scope>.pophold');if(!on){if(h)h.remove();return;}
 if(!h){h=document.createElement('div');h.className='pophold';h.innerHTML='<b>⧉</b><span>Popped out</span><button data-popback>Bring back</button>';nd.appendChild(h);h.querySelector('button').onclick=ev=>{ev.stopPropagation();devBack(id);};h.addEventListener('pointerdown',ev=>{if(ev.target.closest('button'))ev.stopPropagation();});}}
function popDoc(w,title,css){const d=w.document;d.open();d.write('<!DOCTYPE html><html><head><meta charset="utf-8"><title>'+esc(title)+'</title></head><body></body></html>');d.close();
 const th=document.documentElement.dataset.theme;if(th)d.documentElement.dataset.theme=th;
 for(const st of document.querySelectorAll('style,link[rel=stylesheet]'))d.head.appendChild(d.importNode(st,true));
 const c=d.createElement('style');c.textContent=css;d.head.appendChild(c);
 const kd=e=>{if(e.target.closest&&e.target.closest('input,textarea,select'))return;KH.add(e.code);if(keyEv(e,true))e.preventDefault();},ku=e=>{KH.delete(e.code);keyEv(e,false);};
 w.addEventListener('keydown',kd);w.addEventListener('keyup',ku);w.addEventListener('blur',()=>KH.clear());return d;}
function devPop(id,sx,sy){const r=RT(id),n=byId(id);if(!r||!n||!canPop(r.d))return false;const old=POPD.get(id);if(old&&!old.w.closed){old.w.focus();return true;}
 const src=nodesEl.querySelector(`.node[data-id="${id}"]`),ew=Math.max(280,(src&&src.offsetWidth||200)+110),eh=Math.max(220,(src&&src.offsetHeight||160)+110);
 let w=null;try{w=window.open('','sfdev-'+id,'width='+ew+',height='+eh+(sx!=null?',left='+Math.round(sx-ew/2)+',top='+Math.round(sy-20):''));}catch(x){}
 if(!w)return devFloat(id,sx,sy);
 let d;try{d=popDoc(w,(n.label||r.d.n)+' · Signal Foundry','html,body{margin:0;height:100%;overflow:hidden}body{background-color:var(--stage);background-image:radial-gradient(circle,var(--dot) 1.2px,transparent 1.6px);background-size:24px 24px;color:var(--ink);font:13px system-ui,sans-serif}.pwrap{position:fixed;inset:0;display:flex;align-items:safe center;justify-content:safe center;overflow:auto;padding:36px 30px 30px;box-sizing:border-box;z-index:1}.pwrap>.node{position:relative!important;left:0!important;top:0!important;flex:none;cursor:default}.pwrap>.node .nh{cursor:default}.pglow{position:fixed;pointer-events:none;border-radius:50%;display:none;z-index:0}.pback{position:fixed;top:8px;right:8px;z-index:5;font:600 12px system-ui;border:1px solid var(--ln);background:var(--p2);color:var(--ink);border-radius:8px;padding:4px 10px;cursor:pointer;box-shadow:0 4px 12px #0005}');}
 catch(x){try{w.close();}catch(y){}return devFloat(id,sx,sy);}
 d.body.innerHTML='<div class="pglow"></div><div class="pwrap"></div><button class="pback">Back to board</button>';
 d.body.classList.toggle('stopped',!W.run);d.body.querySelector('.pback').onclick=()=>devBack(id);
 const P_={w,wrap:d.body.querySelector('.pwrap'),glow:d.body.querySelector('.pglow'),host:null,src:null,card:null};P_.host=P_.wrap;POPD.set(id,P_);
 w.addEventListener('pagehide',()=>{if(POPD.get(id)===P_)devBack(id,true);});
 P_.chk=setInterval(()=>{if(w.closed&&POPD.get(id)===P_)devBack(id,true);},500);
 bump();renderUI();
 setTimeout(()=>{try{if(w.closed||!P_.card)return;const dx=P_.card.offsetWidth+70-w.innerWidth,dy=P_.card.offsetHeight+76-w.innerHeight;if(dx>0||dy>0)w.resizeBy(Math.max(0,dx),Math.max(0,dy));}catch(x){}},150);
 toast((n.label||r.d.n)+' is in its own window now. Its wires still work. Close that window to bring it back.');return true;}
// Keep the popped-out copy of the node card in step with the real one on the board, and draw its light or heat.
function popSync(id,pp,r){let d;try{d=pp.inapp?document:pp.w.document;}catch(x){return pp.host;}const src=editing?null:nodesEl.querySelector(`.node[data-id="${id}"]`);
 if(src&&pp.src!==src){pp.src=src;const cl=d.importNode(src,true);cl.classList.remove('sel','pk-hl');cl.removeAttribute('data-id');const ph=cl.querySelector('.pophold');if(ph)ph.remove();
  const dh=cl.querySelector('.devhost');if(dh)dh.textContent='';if(pp.card)pp.card.replaceWith(cl);else pp.wrap.appendChild(cl);pp.card=cl;pp.host=dh||pp.wrap;
  pp.sp=[...src.querySelectorAll('.pin')];pp.cp=[...cl.querySelectorAll('.pin')];pp.su=[...src.querySelectorAll('.nh,.nh *')];pp.cu=[...cl.querySelectorAll('.nh,.nh *')];}
 if(src&&pp.card){const k=src.className.replace(/\b(sel|pk-hl)\b/g,'').trim();if(pp.card.className!==k)pp.card.className=k;
  for(let i=0;i<pp.sp.length;i++){const a=pp.sp[i],b=pp.cp[i];if(!b)continue;if(b.className!==a.className)b.className=a.className;
   const as=a.querySelector('.sk'),bs=b.querySelector('.sk');if(as&&bs&&bs.className!==as.className)bs.className=as.className;
   const au=a.querySelector('u'),bu=b.querySelector('u');if(au&&bu){if(bu.textContent!==au.textContent)bu.textContent=au.textContent;if(bu.className!==au.className)bu.className=au.className;}}}
 let col=null,I=0,R=0;
 if(W.run&&r.d.id==='LAMP'&&get(r,'on')){I=clamp(+get(r,'brightness')||0,0,2);R=Math.max(20,+get(r,'range')||0);col=co(get(r,'color'),'color');}
 else if(W.run&&r.d.id==='HEATER'&&get(r,'power')){I=clamp((+get(r,'heat')||0)/8,0,.9);R=Math.max(20,+get(r,'range')||0);col='#ff5a2a';}
 const g=pp.glow,e=UIE.get(id);
 if(!col||I<=0||!e||!e.isConnected||e.ownerDocument!==d){if(g.style.display!=='none')g.style.display='none';}
 else{const b=e.getBoundingClientRect(),o=pp.inapp?pp.el.getBoundingClientRect():{left:0,top:0},cx=b.left+b.width/2-o.left,cy=b.top+b.height/2-o.top;
  Object.assign(g.style,{display:'block',left:(cx-R)+'px',top:(cy-R)+'px',width:2*R+'px',height:2*R+'px',opacity:String(Math.min(1,I)),
   background:`radial-gradient(circle closest-side,color-mix(in srgb,${col} 55%,transparent) 0%,color-mix(in srgb,${col} 18%,transparent) 35%,transparent 100%)`});}
 return pp.host;}
function devBack(id,quiet){const P_=POPD.get(id);if(!P_)return;POPD.delete(id);clearInterval(P_.chk);if(P_.inapp){const e=UIE.get(id);if(e){e.remove();UIE.delete(id);}P_.el.remove();const nd=nodesEl.querySelector(`[data-id="${id}"] .devhost`);if(nd)popHold(nd,id,false);bump();renderUI();return;}const e=UIE.get(id);if(e){e.remove();UIE.delete(id);}try{if(!P_.w.closed)P_.w.close();}catch(x){}
 const nd=nodesEl.querySelector(`[data-id="${id}"] .devhost`);if(nd)popHold(nd,id,false);bump();renderUI();}
window.addEventListener('beforeunload',()=>{for(const P_ of POPD.values())try{P_.w&&P_.w.close();}catch(e){}});
// When a real window can't open (a browser that blocks pop-ups, or an older desktop app), the device floats inside the app instead.
// It looks the same and can be dragged anywhere over the app, side panels included.
function devFloat(id,sx,sy){const r=RT(id),n=byId(id);if(!r||!n)return false;const src=nodesEl.querySelector(`.node[data-id="${id}"]`);
 const el=document.createElement('div');el.className='sfloat'+(W.run?'':' stopped');el.innerHTML='<div class="pglow"></div><div class="pwrap"></div><button class="pback">Back to board</button><i class="sfrs"></i>';
 const fw=Math.max(260,(src&&src.offsetWidth||200)+90),fh=Math.max(200,(src&&src.offsetHeight||160)+90);
 let x=sx!=null?sx-window.screenX-fw/2:innerWidth/2-fw/2,y=sy!=null?sy-window.screenY-(outerHeight-innerHeight)-30:innerHeight/2-fh/2;
 x=clamp(x,8,innerWidth-fw-8);y=clamp(y,8,innerHeight-fh-8);Object.assign(el.style,{left:x+'px',top:y+'px',width:fw+'px',height:fh+'px'});document.body.appendChild(el);
 const P_={w:null,inapp:true,el,wrap:el.querySelector('.pwrap'),glow:el.querySelector('.pglow'),host:null,src:null,card:null};P_.host=P_.wrap;POPD.set(id,P_);
 el.querySelector('.pback').onclick=()=>devBack(id);
 el.addEventListener('pointerdown',e=>{if(e.button!==0||e.target.closest('.pback'))return;const rs=e.target.closest('.sfrs');if(!rs&&e.target.closest('.devhost>.u'))return;e.preventDefault();
  document.querySelectorAll('.sfloat').forEach(f=>f.style.zIndex=150);el.style.zIndex=151;const b=el.getBoundingClientRect(),sx0=e.clientX,sy0=e.clientY;el.setPointerCapture?.(e.pointerId);
  const mv=m=>{if(rs){el.style.width=Math.max(200,b.width+m.clientX-sx0)+'px';el.style.height=Math.max(150,b.height+m.clientY-sy0)+'px';}else{el.style.left=clamp(b.left+m.clientX-sx0,-b.width+60,innerWidth-60)+'px';el.style.top=clamp(b.top+m.clientY-sy0,0,innerHeight-40)+'px';}},
   up=()=>{el.removeEventListener('pointermove',mv);el.removeEventListener('pointerup',up);el.removeEventListener('pointercancel',up);};
  el.addEventListener('pointermove',mv);el.addEventListener('pointerup',up);el.addEventListener('pointercancel',up);});
 bump();renderUI();
 toast(DESK?(n.label||r.d.n)+' is floating over the app. To drag devices fully outside it, install the newest desktop app once from the Releases page.':(n.label||r.d.n)+' is floating over the app now. Drag it anywhere; its wires still work.');return true;}

new MutationObserver(()=>{const th=document.documentElement.dataset.theme,st=document.body.classList.contains('stopped');
 const ws=[...POPD.values()].filter(p=>!p.inapp).map(p=>p.w);if(popWin)ws.push(popWin);for(const w of ws){try{if(w.closed)continue;const d=w.document;if(th)d.documentElement.dataset.theme=th;else delete d.documentElement.dataset.theme;d.body.classList.toggle('stopped',st);}catch(e){}}}).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme'],subtree:false});
new MutationObserver(()=>{const st=document.body.classList.contains('stopped');for(const p of POPD.values())try{(p.inapp?p.el:p.w.document.body).classList.toggle('stopped',st);}catch(e){}}).observe(document.body,{attributes:true,attributeFilter:['class']});

$('#dMax').onclick=()=>{disp.classList.toggle('max');$('#dMax').textContent=disp.classList.contains('max')?'Shrink':'Expand';};
function setKeys(v){if(!v&&playing){setPlay(false);return;}keysOn=v;$('#dFocus').classList.toggle('on',v);dscr.classList.toggle('focus',v);if(v)toast('Keys go to the machine now. Press Esc to give them back to the editor.');}
$('#dFocus').onclick=()=>setKeys(!keysOn);
let arrange=false,ad=null;const coordEl=document.createElement('div');coordEl.className='dcoord';
$('#dArr').onclick=()=>{arrange=!arrange;$('#dArr').classList.toggle('on',arrange);dscr.classList.toggle('arr',arrange);if(arrange)toast('Arrange mode: drag anything on the display to move it. Click Arrange again to use it normally.');};
dscr.addEventListener('pointerdown',e=>{if(!arrange)return;let el=e.target;while(el&&el!==dscr&&!(el._id&&el.classList.contains('u')&&getComputedStyle(el).position==='absolute'))el=el.parentElement;
 e.stopPropagation();e.preventDefault();if(!el||el===dscr)return;const n=P.g.nodes.find(x=>x.id===el._id),r=RT(el._id);if(!n||!r)return;
 if(r.iw.x||r.iw.y){toast('Its X or Y is wired, so a node controls where it sits.');return;}
 if(!editing){sel.clear();sel.add(n.id);selectOnly(n.id);}
 ad={n,r,el,sx:e.clientX,sy:e.clientY,x0:co(get(r,'x'),'num'),y0:co(get(r,'y'),'num'),before:snap()};dscr.setPointerCapture?.(e.pointerId);dscr.appendChild(coordEl);},true);
dscr.addEventListener('pointermove',e=>{if(!ad)return;const x=Math.round((ad.x0+e.clientX-ad.sx)/5)*5,y=Math.round((ad.y0+e.clientY-ad.sy)/5)*5;ad.n.p.x=x;ad.n.p.y=y;ad.moved=true;bump();
 coordEl.textContent=`X ${x}  Y ${y}`;coordEl.style.left=ad.el.offsetLeft+'px';coordEl.style.top=Math.max(0,ad.el.offsetTop-20)+'px';});
const adEnd=()=>{if(!ad)return;if(ad.moved){pushUndo(ad.before);save();if(!editing){rerenderNode(ad.n);renderInsp();}}coordEl.remove();ad=null;};
dscr.addEventListener('pointerup',adEnd);dscr.addEventListener('pointercancel',adEnd);
let dd=null;
$('#dh').addEventListener('pointerdown',e=>{if(e.target.closest('button')||disp.classList.contains('max'))return;const r=disp.getBoundingClientRect(),m=$('#mid').getBoundingClientRect();dd={k:'m',sx:e.clientX,sy:e.clientY,x:r.left-m.left,y:r.top-m.top};e.preventDefault();});
$('#drs').addEventListener('pointerdown',e=>{dd={k:'r',sx:e.clientX,sy:e.clientY,w:disp.offsetWidth,h:disp.offsetHeight};e.preventDefault();e.stopPropagation();});
window.addEventListener('pointermove',e=>{if(!dd)return;const m=$('#mid').getBoundingClientRect();if(dd.k==='m'){popHintShow(outside(e)?'Let go to give the Display its own window':'');PR.disp.x=clamp(dd.x+e.clientX-dd.sx,-disp.offsetWidth+80,m.width-80);PR.disp.y=clamp(dd.y+e.clientY-dd.sy,0,m.height-30);}else{PR.disp.w=Math.max(200,dd.w+e.clientX-dd.sx);PR.disp.h=Math.max(140,dd.h+e.clientY-dd.sy);}placeDisp();});
window.addEventListener('pointerup',e=>{if(dd){const k=dd.k;dd=null;popHintShow('');if(k==='m'&&outside(e)){PR.disp.x=null;placeDispSafe();popOut(e.screenX-200,e.screenY-20);}save();}});
function placeDispSafe(){const m=$('#mid').getBoundingClientRect();if(PR.disp.x==null){PR.disp.x=Math.max(0,m.width-PR.disp.w-20);PR.disp.y=60;}placeDisp();}
const DESK=window.sfDesktop||null;let pm=null;
function pauseMenu(msg){if(!pm){pm={wasRun:W.run};setRun(false);}
 modal(`<h2>Paused</h2><p class="pmv" id="pmVer">${DESK?'Signal Foundry desktop':'Signal Foundry · web version'}</p>${msg?`<p class="pmm">${esc(msg)}</p>`:''}
<div class="pmb"><button class="hb on" data-pm="resume">Resume</button>
<div class="row"><label>Project name</label><div style="display:flex;gap:6px"><input class="f" id="pmName" value="${esc(P.name||'My machine')}" spellcheck="false"><button class="hb on" data-pm="save">Save</button></div></div>
<button class="hb" data-pm="settings">Settings &amp; theme</button>
<button class="hb" data-pm="folder">Open save location</button>
<button class="hb" data-pm="update">Check for updates</button><div id="pmUpd"></div>
${DESK?'<button class="hb red" data-pm="quit">Quit game</button>':''}</div>`);
 if(DESK)DESK.version().then(v=>{const e=$('#pmVer');if(e)e.textContent='Signal Foundry v'+v;}).catch(()=>{});}
async function pmAct(a){const k=a.dataset.pm,u=()=>$('#pmUpd');
 if(k==='resume'){closeModal();return;}
 if(k==='settings'){const w=pm.wasRun;pm=null;setRun(w);settingsModal();return;}
 if(k==='save'){const nm=($('#pmName').value||'').trim()||'My machine';P.name=nm;const s=slots();s[nm]=clone(P);setSlots(s);save();renderCrumb();renderInsp();
  if(DESK){try{const f=await DESK.saveProject(nm,JSON.stringify(P));pauseMenu('Saved "'+nm+'" to '+f);}catch(e){pauseMenu('Saved "'+nm+'" in the game, but the file could not be written.');}}
  else pauseMenu('Saved "'+nm+'". Find it under Projects.');return;}
 if(k==='folder'){if(DESK){const r=await DESK.openFolder();if(r&&r.error)pauseMenu('Could not open the folder. Your saves are in '+r.path);else pauseMenu('Opened '+(r?r.path:'the save folder')+'.');}
  else pauseMenu('The web version keeps saves inside the browser, so there is no folder to open. Use Projects → Export to copy a project out.');return;}
 if(k==='update'){if(!DESK){u().innerHTML='<p class="pmm">The web version always runs the newest build.</p>';return;}u().innerHTML='<p class="pmm">Checking…</p>';
  const r=await DESK.checkUpdates();
  if(r.error)u().innerHTML=`<p class="pmm">${esc(r.error)}</p>`;
  else if(r.none)u().innerHTML=`<p class="pmm">No releases have been published yet. You have v${esc(r.current)}.</p>`;
  else if(r.newer&&r.inApp&&DESK.applyUpdate)u().innerHTML=`<p class="pmm">Version ${esc(r.latest)} is out (you have ${esc(r.current)}).</p><div class="rw"><button class="hb on" data-pm="apply">Update now</button><button class="hb" data-pm="link" data-url="${esc(r.page)}">See what's new</button></div><p class="pmm" style="font-size:12px">Downloads the new game files and reloads. No new .exe needed, and your projects stay.</p>`;
  else if(r.newer)u().innerHTML=`<p class="pmm">Version ${esc(r.latest)} is out (you have ${esc(r.current)}).${r.needExe?' This one changes the app itself, so it needs the new .exe.':''}</p><div class="rw">${r.exe?`<button class="hb on" data-pm="link" data-url="${esc(r.exe)}">Download v${esc(r.latest)}</button>`:''}<button class="hb" data-pm="link" data-url="${esc(r.page)}">See what's new</button></div><p class="pmm" style="font-size:12px">Close the game, then run the new .exe. Your saved projects carry over.</p>`;
  else u().innerHTML=`<p class="pmm">You're up to date (v${esc(r.current)}).</p>`;return;}
 if(k==='link'&&DESK){DESK.openLink(a.dataset.url);return;}
 if(k==='apply'&&DESK){save();const s0=slots();s0['Before update ('+new Date().toLocaleDateString()+')']=clone(P);setSlots(s0);u().innerHTML='<p class="pmm">Downloading the update…</p>';const r=await DESK.applyUpdate();
  u().innerHTML=r&&r.ok?`<p class="pmm">Updated to v${esc(r.version)}. Reloading…</p>`:`<p class="pmm">${esc(r&&r.error||'Update failed.')}</p>`;return;}
 if(k==='quit'&&DESK){save();DESK.quit();}}
function settingsModal(){modal(`<h2>Settings</h2><p>Theme</p><div class="thl">${THEMES.map(t=>`<button class="thc${(PR.theme||'scifi')===t.id?' on':''}" data-theme-pick="${t.id}"><div class="pv" style="background:${t.pv[0]}"><i style="left:10px;top:12px;width:56px;height:40px;background:${t.pv[1]};box-shadow:0 0 0 1px ${t.pv[2]}"></i><i style="left:12px;top:12px;width:52px;height:8px;background:${t.pv[2]}"></i><i style="left:84px;top:22px;width:50px;height:30px;background:${t.pv[1]};box-shadow:0 0 0 1px ${t.pv[3]}"></i><i style="left:66px;top:34px;width:18px;height:3px;background:${t.pv[4]}"></i></div><b>${esc(t.n)}</b><small>${esc(t.d)}</small></button>`).join('')}</div>
<div class="row"><label>Socket tooltips</label><button class="tgb${PR.tt?' on':''}" data-st="tt">${PR.tt?'On':'Off'}</button></div>
<div class="rw"><button class="hb on" data-close>Done</button></div>`);}
function modal(h){$('#mc').innerHTML=h;$('#modal').hidden=false;}
function closeModal(){$('#modal').hidden=true;if(pm){const w=pm.wasRun;pm=null;setRun(w);}}
let toastT=0;function toast(t){const w=$('#warn');w.textContent=t;w.classList.add('on','toast');clearTimeout(toastT);toastT=setTimeout(()=>{w.classList.remove('on','toast');},3200);}
function projModal(msg){const s=slots();modal(`<h2>Projects</h2><p>${msg?esc(msg):'Your board saves automatically in this browser. Keep named copies here, start from an example, or move a project between computers with Export and Import.'}</p>
<div class="row"><label>Save as</label><div style="display:flex;gap:6px"><input class="f" id="pnm" value="${esc(P.name||'My machine')}"><button class="hb on" data-pa="save">Save</button></div></div>
<div class="plist">${Object.keys(s).map(k=>`<div><span>${esc(k)}</span><button data-pa="load" data-k="${esc(k)}">Load</button><button data-pa="delslot" data-k="${esc(k)}">Delete</button></div>`).join('')||'<div><span style="color:var(--dim)">No saved projects yet</span></div>'}</div>
${DESK?'<p style="margin-bottom:4px">Saved files</p><div class="plist" id="pfiles"><div><span style="color:var(--dim)">Loading…</span></div></div>':''}<p style="margin-bottom:4px">Examples</p><div class="plist">${Object.entries(EX).map(([k,x])=>`<div><span>${esc(x.name)}</span><button data-pa="ex" data-k="${k}">Open</button></div>`).join('')}</div>
<div class="rw"><button class="hb" data-pa="export">Export</button><button class="hb" data-pa="import">Import</button><button class="hb" data-close>Close</button></div>`);}
$('#bProj').onclick=()=>projModal();
const _pm0=projModal;projModal=function(msg){_pm0(msg);if(DESK)DESK.listProjects().then(l=>{const e=$('#pfiles');if(e)e.innerHTML=l.map(f=>`<div><span>${esc(f.name)}</span><button data-pa="file" data-k="${esc(f.file)}">Load</button></div>`).join('')||'<div><span style="color:var(--dim)">No files yet. Save from the pause menu (Esc).</span></div>';}).catch(()=>{});};
$('#bMenu').onclick=()=>pauseMenu();
$('#ctx').addEventListener('click',e=>{const b=e.target.closest('[data-cx]');if(!b)return;const k=b.dataset.cx,el=$('#ctx');closeCtx();if(k==='edit'){openSheet('insp');return;}if(k==='selm'){setSelMode(true);return;}const ns=G.nodes.filter(n=>sel.has(n.id));if(k==='pop'&&ns[0]){devPop(ns[0].id);return;}if(k==='popb'&&ns[0]){devBack(ns[0].id);return;}
 if(k==='dup'){copySel();paste();}else if(k==='del')delSel();else if(k==='min')toggleNodes(ns,'min');else if(k==='off')toggleNodes(ns,'off');else if(k==='chip')makeChip();
 else if(k==='add')openQA(el._c[0],el._c[1]);else if(k==='paste')paste(el._p);else if(k==='region')addNode('REGION',el._p.x,el._p.y);else if(k==='fit')fit();});
nodesEl.addEventListener('dblclick',e=>{const h=e.target.closest('.nh');if(!h||e.target.closest('button'))return;const n=byId(h.closest('.node').dataset.id);if(n)toggleNodes([n],'min');});
$('#bSet').onclick=()=>settingsModal();
$('#mc').addEventListener('keydown',e=>{if(e.key==='Enter'&&e.target.id==='pmName'){e.preventDefault();pmAct($('[data-pm="save"]'));}if(e.key==='Escape'){e.stopPropagation();closeModal();}});
$('#modal').addEventListener('click',e=>{const t=e.target;if(t.closest('[data-guide]')){closeModal();guideOpen();return;}if(t.id==='modal'||t.closest('[data-close]')){closeModal();return;}const tp=t.closest('[data-theme-pick]');if(tp){PR.theme=tp.dataset.themePick;save();applyTheme();document.querySelectorAll('.thc').forEach(x=>x.classList.toggle('on',x===tp));renderWires();return;}const stt=t.closest('[data-st]');if(stt){PR.tt=PR.tt?0:1;save();setTT();stt.classList.toggle('on',!!PR.tt);stt.textContent=PR.tt?'On':'Off';return;}const pa=t.closest('[data-pm]');if(pa){pmAct(pa);return;}const a=t.closest('[data-pa]');if(!a)return;const s=slots(),k=a.dataset.k;
 switch(a.dataset.pa){case'save':{const nm=$('#pnm').value.trim()||'My machine';P.name=nm;s[nm]=clone(P);setSlots(s);save();renderCrumb();projModal('Saved "'+nm+'".');break;}
  case'load':if(s[k]){pushUndo();loadProject(clone(s[k]));closeModal();}break;
  case'delslot':delete s[k];setSlots(s);projModal('Deleted "'+k+'".');break;
  case'ex':pushUndo();loadProject(EX[k].make());closeModal();break;
  case'file':if(DESK)DESK.readProject(k).then(t=>{const p=JSON.parse(t);if(!p||!p.g)throw 0;pushUndo();loadProject(p);closeModal();}).catch(()=>projModal('That file could not be loaded.'));break;
  case'export':modal(`<h2>Export</h2><p>Copy this text and keep it, or paste it into Import on another computer.</p><textarea id="exT" readonly>${esc(JSON.stringify(P))}</textarea><div class="rw"><button class="hb on" data-pa="copy">Copy</button><button class="hb" data-close>Close</button></div>`);break;
  case'copy':{const tx=$('#exT');tx.select();navigator.clipboard?.writeText(tx.value).then(()=>{a.textContent='Copied';},()=>{a.textContent='Press Ctrl+C';});break;}
  case'import':modal(`<h2>Import</h2><p>Paste exported project text below. It replaces the current board (Undo brings it back).</p><textarea id="imT" spellcheck="false"></textarea><div class="rw"><button class="hb on" data-pa="doimp">Load it</button><button class="hb" data-close>Cancel</button></div>`);break;
  case'doimp':try{const p=JSON.parse($('#imT').value);if(!p||!p.g||!Array.isArray(p.g.nodes))throw 0;pushUndo();loadProject(p);closeModal();}catch(err){a.textContent='That text is not a project';}break;}});
$('#bHelp').onclick=()=>modal(`<h2>How it works</h2><div class="rw" style="margin:0 0 10px"><button class="hb on" data-guide>📖 Open the full Guide</button></div>
<p><b>The board is a world.</b> Gadgets in the World and Devices lists have real bodies where they sit on the board. Droppers make balls and crates that fall, roll and bounce; platforms, pistons, arms, conveyors and doors push them around; collectors, pressure plates and lasers sense them. Lamps light up the area around them, heaters warm it and fans blow wind. Grab any ball with the mouse and throw it. Open <b>Projects → Gadget World</b> to see it all working together.</p><p><b>Make games.</b> The Game kit adds a Player you control, plus Coins, Spikes, Patrollers, Checkpoints, Goal Flags, Trigger Zones, a Particle Emitter, Sound FX and a Camera. Press <b>Play</b> in the top bar: the editor hides, only the gadgets stay on screen, the camera follows the Player and the keyboard drives it (arrows or A / D to run, Space to jump, Esc to leave). Open <b>Projects → Coin Runner</b> for a complete level with score, lives, a clock and a restart button.</p><p><b>Wires carry two kinds of thing.</b> White arrow sockets are <b>triggers</b>: moments, like a button press or a clock tick. Coloured sockets carry <b>values</b> that are always there: cyan on/off, orange numbers, green text, pink colours, violet UI panels. Values of different kinds convert automatically; triggers only join triggers.</p>
<p><b>Every property is a socket.</b> Set it in the Inspector, or wire something into it to drive it live. A button's colour, a clock's interval, a label's text: all wireable.</p>
<p><b>The Display</b> shows every UI node. Wire UI nodes into a UI Composer's Panel to group them, and set its layout to row, column or grid. Turn on Keys to send the keyboard to On Key nodes.</p>
<p><b>Chips.</b> Select nodes and press Make chip. Wires crossing the selection become the chip's sockets. Open a chip to edit it; add Chip Input and Chip Output nodes to give it more sockets. Chips can hold chips, so you can build adders, registers, a CPU.</p>
<p><b>Script commands:</b> print "text", clear, out number, emit (fires Emit), store name = value (writes a shared variable), x = value, if … else … end, repeat n … end (i counts), while … end. Reads a, b, t, runs and any shared variable. Functions: len, str, num, rand, chr, code, upper, lower, min, max, abs, floor, round, sqrt, time.</p>
<div class="rw"><button class="hb on" data-close>Close</button></div>`);
$('#hU').onclick=undo;$('#hR').onclick=redo;$('#hD').onclick=delSel;$('#hF').onclick=fit;$('#hZi').onclick=()=>zoomAt(1.2);$('#hZo').onclick=()=>zoomAt(1/1.2);$('#hC').onclick=makeChip;
$('#top').addEventListener('click',e=>{if(e.target.id==='cBack')closeChip();});
const closeDrawers=()=>{$('#lib').classList.remove('open');$('#insp').classList.remove('open');};
$('#bLib').onclick=()=>{$('#insp').classList.remove('open');$('#lib').classList.toggle('open');};
$('#bInsp').onclick=()=>{$('#lib').classList.remove('open');$('#insp').classList.toggle('open');};
/* ======================= v6.1: TOUCH & MOBILE ======================= */
// Two-finger pinch zoom, long-press menus, double-tap, tap-to-wire, sheets for the node list and inspector,
// and an on-screen game pad in Play mode.
const isTouchUI=()=>document.body.classList.contains('touch');
window.addEventListener('pointerdown',e=>{if(e.pointerType==='touch')document.body.classList.add('touch');else if(e.pointerType==='mouse')document.body.classList.remove('touch');},true);
const TP=new Map();let pinch=null,lp=null,lastTap=null,pendW=null;
function cancelLP(){if(lp){clearTimeout(lp.t);lp=null;}}
stage.addEventListener('pointerdown',e=>{if(e.pointerType!=='touch')return;TP.set(e.pointerId,{x:e.clientX,y:e.clientY});
 if(TP.size===2){cancelLP();if(drag&&drag.k==='node'&&drag.moved){for(const o of drag.o){o.n.x=o.x0;o.n.y=o.y0;}renderNodes();}if(drag&&drag.g)drag.g.remove();drag=null;stage.classList.remove('pan');$('#selbox').style.display='none';
  const[a,b]=[...TP.values()],r=stage.getBoundingClientRect(),mx=(a.x+b.x)/2,my=(a.y+b.y)/2;pinch={d0:Math.hypot(a.x-b.x,a.y-b.y)||1,z0:view.z,w:toWorld(mx,my),rl:r.left,rt:r.top};e.stopImmediatePropagation();e.preventDefault();return;}
 if(TP.size>2){e.stopImmediatePropagation();return;}
 const t=e.target;if(t.closest('.devhost')&&t.closest('.devhost').firstChild)return;
 const nd=t.closest('.node'),onSk=t.closest('.sk');if(onSk)return;
 lp={t:setTimeout(()=>{if(!lp)return;const x=lp.x,y=lp.y,nid=lp.nid;lp=null;if(drag&&drag.k==='node'&&drag.moved)return;if(drag&&drag.k==='box')$('#selbox').style.display='none';drag=null;stage.classList.remove('pan');if(nid&&!sel.has(nid))selectOnly(nid);try{navigator.vibrate&&navigator.vibrate(12);}catch(_){}openCtx(x,y,nid);},520),x:e.clientX,y:e.clientY,nid:nd?.dataset.id};},true);
window.addEventListener('pointermove',e=>{if(e.pointerType!=='touch'||!TP.has(e.pointerId))return;TP.set(e.pointerId,{x:e.clientX,y:e.clientY});
 if(lp&&Math.hypot(e.clientX-lp.x,e.clientY-lp.y)>9)cancelLP();
 if(pinch&&TP.size>=2){const[a,b]=[...TP.values()],d=Math.hypot(a.x-b.x,a.y-b.y),mx=(a.x+b.x)/2,my=(a.y+b.y)/2;view.z=clamp(pinch.z0*d/pinch.d0,.2,2.5);view.x=mx-pinch.rl-pinch.w.x*view.z;view.y=my-pinch.rt-pinch.w.y*view.z;setView();e.stopImmediatePropagation();}},true);
const tpEnd=e=>{if(e.pointerType!=='touch')return;TP.delete(e.pointerId);cancelLP();if(pinch){if(TP.size<2){pinch=null;drag=null;}e.stopImmediatePropagation();}};
window.addEventListener('pointerup',tpEnd,true);window.addEventListener('pointercancel',tpEnd,true);
// double-tap: empty board opens Add node, a node title opens its properties
stage.addEventListener('pointerup',e=>{if(e.pointerType!=='touch'||pinch)return;const now=performance.now(),nd=e.target.closest('.node'),key=nd?nd.dataset.id:'board';
 if(lastTap&&now-lastTap.t<320&&Math.hypot(e.clientX-lastTap.x,e.clientY-lastTap.y)<30&&lastTap.k===key){lastTap=null;if(nd){if(!e.target.closest('.devhost')){selectOnly(nd.dataset.id);openSheet('insp');}}else if(!e.target.closest('[data-w],.reg'))openQA(e.clientX,e.clientY);return;}
 lastTap={t:now,x:e.clientX,y:e.clientY,k:key};});
// tap-to-wire: tap a socket, then tap the socket to connect it to
function sockAt(t){const pin=t&&t.closest&&t.closest('.pin');if(!pin||!stage.contains(pin))return null;const n=byId(pin.closest('.node').dataset.id);if(!n)return null;const k=pin.dataset.k,key=pin.dataset.p,L=layout.get(n.id);return{n,k,key,s:(k==='o'?L.io.om:L.io.im)[key],pin};}
function setPend(p){nodesEl.querySelectorAll('.pin.pend').forEach(x=>x.classList.remove('pend'));pendW=p;document.body.classList.toggle('wiring',!!p);if(p){const el=nodesEl.querySelector(`[data-id="${p.nid}"] .pin[data-k="${p.k}"][data-p="${CSS.escape(p.key)}"]`);el&&el.classList.add('pend');}}
stage.addEventListener('pointerdown',e=>{if(!pendW||TP.size>1)return;const q=sockAt(e.target);
 if(q&&q.s){e.stopImmediatePropagation();e.preventDefault();const p=pendW;setPend(null);
  if(q.n.id===p.nid&&q.key===p.key&&q.k===p.k)return;
  if(p.k==='o'&&q.k==='i'&&okLink(p.t,q.s.t)){pushUndo();link([p.nid,p.key],[q.n.id,q.key]);renderNodes();renderWires();changed();renderInsp();return;}
  if(p.k==='i'&&q.k==='o'&&okLink(q.s.t,p.t)){pushUndo();link([q.n.id,q.key],[p.nid,p.key]);renderNodes();renderWires();changed();renderInsp();return;}
  toast('Those sockets don\'t fit together. Match the colours: tap an output, then an input.');return;}
 setPend(null);},true);
function wireTapped(d,e){if(Math.hypot(e.clientX-(d.sx??e.clientX),e.clientY-(d.sy??e.clientY))>10)return false;const end=d.from||d.to;setPend({nid:end[0],key:end[1],k:d.from?'o':'i',t:d.t});renderWires();toast(d.from?'Now tap an input to connect it.':'Now tap an output to connect it.');return true;}
// sheets
function openSheet(k){const o=k==='lib'?'insp':'lib';$('#'+o).classList.remove('open');$('#'+k).classList.add('open');}
$('#libl').addEventListener('click',e=>{if(!isTouchUI())return;const b=e.target.closest('[data-type]');if(!b)return;const r=stage.getBoundingClientRect(),k=G.nodes.length%6;const p=toWorld(r.left+r.width*.4+k*16,r.top+r.height*.42+k*16);addNode(b.dataset.type,p.x,p.y);closeDrawers();toast('Added. Drag it into place, double-tap its title to edit it.');});
// on-screen game pad
(function(){const pad=document.createElement('div');pad.id='gpad';pad.innerHTML='<div class="gp-l"><button data-k="ArrowLeft" aria-label="Left"><svg viewBox="0 0 24 24" width="30" height="30"><path d="M15 5 8 12l7 7" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg></button><button data-k="ArrowRight" aria-label="Right"><svg viewBox="0 0 24 24" width="30" height="30"><path d="m9 5 7 7-7 7" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg></button></div><div class="gp-r"><button data-k="KeyR" class="gp-s" aria-label="Restart">R</button><button data-k="Space" class="gp-j" aria-label="Jump"><svg viewBox="0 0 24 24" width="34" height="34"><path d="M5 15l7-7 7 7" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg></button></div>';
 document.body.appendChild(pad);
 const press=(b,down)=>{const k=b.dataset.k;b.classList.toggle('dn',down);if(down)KH.add(k);else KH.delete(k);if(k==='KeyR'||k==='Space'){const ev={code:k,key:k==='Space'?' ':'r',ctrlKey:false,metaKey:false};try{if(keysOn&&root)keyEv(ev,down);}catch(_){}}};
 pad.addEventListener('pointerdown',e=>{const b=e.target.closest('button');if(!b)return;e.preventDefault();b.setPointerCapture?.(e.pointerId);press(b,true);try{navigator.vibrate&&navigator.vibrate(6);}catch(_){}});
 const up=e=>{const b=e.target.closest('button');if(b)press(b,false);};pad.addEventListener('pointerup',up);pad.addEventListener('pointercancel',up);pad.addEventListener('contextmenu',e=>e.preventDefault());})();
let selMode=false;function setSelMode(v){selMode=!!v;const b=$('#hS');if(b){b.classList.toggle('on',selMode);b.textContent=selMode?'Done selecting':'Select';}document.body.classList.toggle('selmode',selMode);if(selMode)toast(isTouchUI()?'Select mode: tap nodes to add or remove them, or drag a box around several. Tap Done selecting when finished.':'Select mode: click nodes to add or remove them, or drag a box. Click Done selecting when finished.');}
$('#hS').onclick=()=>setSelMode(!selMode);
// keep the page itself from zooming or scrolling: only the board zooms, the menus stay put
['gesturestart','gesturechange','gestureend'].forEach(t=>document.addEventListener(t,e=>e.preventDefault(),{passive:false}));
document.addEventListener('touchmove',e=>{if(e.touches.length>1){e.preventDefault();return;}if(!e.target.closest('aside,#qal,#modal,#ctx,#hud,textarea,.u-con,.d-txs'))e.preventDefault();},{passive:false});
$('#libX').onclick=closeDrawers;$('#inspX').onclick=closeDrawers;$('#shade').onclick=closeDrawers;

/* ======================= LOOP & BOOT ======================= */
let lastT=performance.now(),lastLive=0;
function loop(t){const dt=Math.min(100,t-lastT);lastT=t;
 if(W.run&&root){W.now+=dt;W.depth=0;try{root.frame(dt);}catch(e){}try{worldStep(dt);}catch(e){console.error(e)}try{camStep(dt);}catch(e){}
  if(W.q.length){const due=W.q.filter(q=>q.t<=W.now);if(due.length){W.q=W.q.filter(q=>q.t>W.now);for(const q of due){if(q.dec)q.r.st.p=Math.max(0,(q.r.st.p|0)-1);bump();fire(q.r,q.k);}}}}
 try{renderUI();}catch(e){}try{worldRender();}catch(e){console.error(e)}
 if(t-lastLive>90){lastLive=t;try{live();}catch(e){}}
 requestAnimationFrame(loop);}
/* ======================= CHALLENGE MODE ======================= */
const TIERS=['Beginner','Easy','Intermediate','Advanced','Expert'];
const NOCALC=['SCRIPT','FUNC','COND','COMPARE','MATH','BITW','TOBITS','FROMBITS','CHOOSE','TEQ','PASSFAIL','XOR','XNOR'];
const CHAL=[
 // ---- Beginner
 {id:'light',tier:0,t:'Let there be light',ins:[['A','bool']],outs:[['Lamp','bool']],f:i=>({Lamp:i.A}),
  goal:'Make the Lamp turn on when Switch A is on, and off when Switch A is off.',
  how:'A wire carries a signal from an output (right side of a node) to an input (left side). An on/off signal is called a boolean. Whatever the switch says, the lamp will copy.',
  hint:'Drag from the A socket on the Test Input to the Lamp socket on the Test Output. No other nodes needed.'},
 {id:'inv',tier:0,t:'Lights out',ins:[['A','bool']],outs:[['Lamp','bool']],f:i=>({Lamp:!i.A}),
  goal:'The Lamp should be on when Switch A is OFF, and off when Switch A is ON.',
  how:'A NOT gate (also called an inverter) flips a signal: on becomes off and off becomes on. Night lights work this way: light sensor on (daytime) means lamp off.',
  hint:'Add a NOT node from Logic. Wire A → NOT → Lamp.'},
 {id:'signal',tier:0,t:'Railway signal',ins:[['Clear','bool']],outs:[['Green','bool'],['Red','bool']],f:i=>({Green:i.Clear,Red:!i.Clear}),
  goal:'When Clear is on, show Green. When Clear is off, show Red. Exactly one lamp should be lit at a time.',
  how:'One output can feed many inputs. Here the same signal goes straight to Green and, through a NOT, to Red, so they are always opposites.',
  hint:'Wire Clear to Green directly, and Clear → NOT → Red.'},
 {id:'and',tier:0,t:'Two keys',ins:[['A','bool'],['B','bool']],outs:[['Vault','bool']],f:i=>({Vault:i.A&&i.B}),
  goal:'A bank vault opens only when both Key A and Key B are turned. Light Vault only when A and B are both on.',
  how:'An AND gate is on only when every input is on. Two people must agree before anything happens. Truth table: off+off=off, on+off=off, off+on=off, on+on=on.',
  hint:'Use one AND node. A goes into its first input, B into its second.'},
 {id:'or',tier:0,t:'Either door',ins:[['Front','bool'],['Back','bool']],outs:[['Chime','bool']],f:i=>({Chime:i.Front||i.Back}),
  goal:'Sound the Chime when the Front door OR the Back door is open (or both).',
  how:'An OR gate is on when at least one input is on. It is how many sensors can share a single alarm.',
  hint:'One OR node does it.'},
 // ---- Easy
 {id:'nand',tier:1,t:'Safety interlock',ins:[['A','bool'],['B','bool']],outs:[['Power','bool']],f:i=>({Power:!(i.A&&i.B)}),
  goal:'A machine keeps its Power on unless BOTH guard sensors A and B trip at the same time.',
  how:'NAND means NOT-AND: it is the AND gate flipped. It is off only when every input is on. Computer chips are often built entirely from NAND gates.',
  hint:'Use a NAND node, or an AND followed by a NOT.'},
 {id:'nor',tier:1,t:'All clear',ins:[['Smoke','bool'],['Heat','bool']],outs:[['AllClear','bool']],f:i=>({AllClear:!(i.Smoke||i.Heat)}),
  goal:'Light All clear only when NEITHER Smoke NOR Heat is detected.',
  how:'NOR means NOT-OR: it is on only when every input is off. Think of it as "nothing is happening".',
  hint:'A NOR node, or an OR followed by a NOT.'},
 {id:'xor',tier:1,t:'Hallway light',ins:[['Top','bool'],['Bottom','bool']],outs:[['Light','bool']],f:i=>({Light:i.Top!==i.Bottom}),
  goal:'A staircase light has a switch at the top and the bottom. Flipping EITHER switch must change the light. Light is on when exactly one switch is on.',
  how:'XOR (exclusive OR) is on when the inputs are different. That is why flipping either switch always changes the result.',
  hint:'Try the XOR node.'},
 {id:'xnor',tier:1,t:'Matching pair',ins:[['A','bool'],['B','bool']],outs:[['Match','bool']],f:i=>({Match:i.A===i.B}),
  goal:'Light Match when A and B are the same: both on or both off.',
  how:'XNOR is XOR flipped: on when the inputs agree. It is a one-bit equality checker; computers chain them to compare whole numbers.',
  hint:'XNOR, or XOR followed by NOT.'},
 {id:'alarm',tier:1,t:'Burglar alarm',ins:[['Armed','bool'],['Door','bool'],['Window','bool']],outs:[['Siren','bool']],f:i=>({Siren:i.Armed&&(i.Door||i.Window)}),
  goal:'The Siren goes off when the system is Armed AND either the Door or the Window is open.',
  how:'Gates can be chained. First an OR asks "is anything open?", then an AND asks "and are we armed?".',
  hint:'Door and Window into an OR. The OR output and Armed into an AND.'},
 {id:'maj',tier:1,t:'Majority vote',ins:[['A','bool'],['B','bool'],['C','bool']],outs:[['Pass','bool']],f:i=>({Pass:(i.A+i.B+i.C)>=2}),
  goal:'Three judges vote. Pass when at least two of A, B and C are on.',
  how:'"At least two" means one of the pairs A+B, A+C or B+C is fully on. Check each pair with an AND, then OR the three answers.',
  hint:'Three AND nodes (AB, AC, BC) into a 3-input OR (set OR inputs to 3 in its Settings).'},
 // ---- Intermediate
 {id:'nandnot',tier:2,t:'Universal gate: NOT',allow:['NAND'],ins:[['A','bool']],outs:[['Out','bool']],f:i=>({Out:!i.A}),
  goal:'Build a NOT using only NAND gates.',
  how:'NAND is "universal": every other gate can be built from it. If both inputs of a NAND get the same signal, it acts as a NOT.',
  hint:'Wire A into BOTH inputs of a single NAND.'},
 {id:'nandor',tier:2,t:'Universal gate: OR',allow:['NAND'],ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A||i.B}),
  goal:'Build an OR using only NAND gates.',
  how:'De Morgan\'s law: A OR B equals NOT(NOT A AND NOT B). With NAND that is: NAND(NOT A, NOT B), where each NOT is a NAND with its inputs tied together.',
  hint:'Three NANDs: one inverts A, one inverts B, and the third NANDs those two results.'},
 {id:'xorscratch',tier:2,t:'XOR from scratch',ban:NOCALC,ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A!==i.B}),
  goal:'Build XOR without the XOR or XNOR gates (or any calculating nodes). Use AND, OR, NOT, NAND and NOR.',
  how:'XOR means "A or B, but not both". So: (A OR B) AND NOT (A AND B).',
  hint:'OR(A,B) and NAND(A,B) both go into an AND.'},
 {id:'mux',tier:2,t:'Track switch',ban:NOCALC,ins:[['Sel','bool'],['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.Sel?i.B:i.A}),
  goal:'A railway points switch: when Sel is off, Out follows A. When Sel is on, Out follows B. Build it from basic gates.',
  how:'This is a multiplexer. Pass A only when Sel is off (A AND NOT Sel), pass B only when Sel is on (B AND Sel), then OR the two lanes together.',
  hint:'NOT(Sel) AND A, plus Sel AND B, into an OR.'},
 {id:'half',tier:2,t:'Half adder',ban:NOCALC,ins:[['A','bool'],['B','bool']],outs:[['Sum','bool'],['Carry','bool']],f:i=>({Sum:i.A!==i.B,Carry:i.A&&i.B}),
  goal:'Add two one-bit numbers. Sum is the ones digit, Carry is the twos digit. 1+1 = binary 10, so Sum off, Carry on.',
  how:'Adding bits: 0+0=0, 0+1=1, 1+0=1, 1+1=10. The ones digit is XOR, the carry is AND. This is the first step of every calculator.',
  hint:'Build XOR from gates (see XOR from scratch) for Sum; one AND for Carry.'},
 {id:'double',tier:2,t:'Number doubler',ins:[['X','num']],outs:[['Out','num']],cases:[{X:0},{X:3},{X:-4},{X:2.5},{X:100}],f:i=>({Out:i.X*2}),
  goal:'Output twice the number that comes in.',
  how:'Numbers flow through wires just like on/off signals. Math nodes take numbers in and give a new number out.',
  hint:'A Math node set to ×, with B = 2.'},
 {id:'thermo',tier:2,t:'Thermostat',ins:[['Temp','num']],outs:[['Heater','bool']],cases:[{Temp:10},{Temp:17.9},{Temp:18},{Temp:25},{Temp:-5}],f:i=>({Heater:i.Temp<18}),
  goal:'Turn the Heater on when Temp is below 18, and off at 18 or above.',
  how:'A Compare node turns a number question ("is it less than 18?") into an on/off answer you can wire to anything.',
  hint:'Compare: A = Temp, op <, B = 18.'},
 {id:'range',tier:2,t:'Safe zone',ins:[['X','num']],outs:[['Safe','bool']],cases:[{X:5},{X:10},{X:15},{X:20},{X:21},{X:9.99}],f:i=>({Safe:i.X>=10&&i.X<=20}),
  goal:'Light Safe when X is between 10 and 20 (including 10 and 20).',
  how:'Two questions joined with AND: "is X at least 10?" and "is X at most 20?".',
  hint:'Two Compare nodes (≥ 10, ≤ 20) into an AND.'},
 {id:'greet',tier:2,t:'Greeter',ins:[['Name','text']],outs:[['Message','text']],cases:[{Name:'Ada'},{Name:'Sam'},{Name:'World'}],f:i=>({Message:'Hello, '+i.Name+'!'}),
  goal:'Turn a Name into a greeting. "Ada" must become exactly "Hello, Ada!".',
  how:'Text flows through wires too. Join or Format nodes glue pieces of text together.',
  hint:'A Join node: "Hello, " + Name + "!" (mind the space after the comma).'},
 // ---- Advanced
 {id:'toggle',tier:3,t:'Push to toggle',ins:[['Press','trig']],outs:[['Lamp','bool']],
  steps:[{expect:{Lamp:false}},{pulse:'Press',expect:{Lamp:true}},{pulse:'Press',expect:{Lamp:false}},{pulse:'Press',expect:{Lamp:true}}],
  goal:'Each press of the button flips the Lamp: press once for on, again for off.',
  how:'Triggers are instant pulses, not on/off levels. To remember something between pulses you need memory. A T flip-flop flips its stored bit every time it is triggered.',
  hint:'Press → T Flip-Flop (Toggle) → Q → Lamp. A Switch node with its Toggle input also works.'},
 {id:'sr',tier:3,t:'Start / stop',ins:[['Start','trig'],['Stop','trig']],outs:[['Motor','bool']],
  steps:[{expect:{Motor:false}},{pulse:'Start',expect:{Motor:true}},{pulse:'Start',expect:{Motor:true}},{pulse:'Stop',expect:{Motor:false}},{pulse:'Stop',expect:{Motor:false}},{pulse:'Start',expect:{Motor:true}}],
  goal:'A Start button turns the Motor on and keeps it on. A Stop button turns it off. Pressing Start twice keeps it on.',
  how:'An SR latch (Set/Reset) is one bit of memory: Set stores on, Reset stores off. Factory machines use this for start/stop buttons.',
  hint:'SR Latch: Start → Set, Stop → Reset, Q → Motor.'},
 {id:'count',tier:3,t:'Click counter',ins:[['Press','trig'],['Reset','trig']],outs:[['Count','num']],
  steps:[{expect:{Count:0}},{pulse:['Press','Press','Press'],expect:{Count:3}},{pulse:'Reset',expect:{Count:0}},{pulse:'Press',expect:{Count:1}}],
  goal:'Count how many times Press fires. Reset puts the count back to 0.',
  how:'A Counter adds one each time its input is triggered and keeps the total in memory.',
  hint:'Counter: Press → Inc, Reset → Reset, Value → Count.'},
 {id:'edge',tier:3,t:'Rising edge',ins:[['A','bool']],outs:[['Pulse','trig']],
  steps:[{set:{A:false},wait:100,expect:{Pulse:0}},{set:{A:true},expect:{Pulse:1}},{wait:300,expect:{Pulse:0}},{set:{A:false},expect:{Pulse:0}},{set:{A:true},expect:{Pulse:1}}],
  goal:'Fire Pulse once each time A turns ON. Nothing while it stays on, and nothing when it turns off.',
  how:'Converting a level (on/off) into an event (pulse) is called edge detection. A rising edge is the moment off becomes on.',
  hint:'Edge Detect node: A → In, Rise → Pulse.'},
 {id:'latch',tier:3,t:'Data latch',ins:[['D','bool'],['Store','trig']],outs:[['Q','bool']],
  steps:[{expect:{Q:false}},{set:{D:true},expect:{Q:false}},{pulse:'Store',expect:{Q:true}},{set:{D:false},expect:{Q:true}},{pulse:'Store',expect:{Q:false}}],
  goal:'Q copies D, but only at the moment Store fires. In between, Q keeps its old value even if D changes.',
  how:'A D flip-flop takes a snapshot of D on each clock pulse. Billions of these make up computer memory and registers.',
  hint:'D Flip-Flop: D → D, Store → Clock, Q → Q.'},
 {id:'bell',tier:3,t:'Doorbell delay',ins:[['Press','trig']],outs:[['Ring','trig']],
  steps:[{wait:100,expect:{Ring:0}},{pulse:'Press',wait:500,expect:{Ring:0}},{wait:700,expect:{Ring:1}}],
  goal:'When Press fires, Ring should fire once, 1 second later (not right away).',
  how:'Time is a signal too. A Delay node holds a pulse for a while, then lets it out.',
  hint:'Delay node set to 1 second: Press → In, Out → Ring.'},
 {id:'blink',tier:3,t:'Blinker',ins:[['Enabled','bool']],outs:[['Lamp','bool']],
  steps:[{set:{Enabled:false},wait:300},{wait:1200,expect:{Lamp:{changes:[0,0]}}},{set:{Enabled:true},wait:2050,expect:{Lamp:{changes:[3,5]}}}],
  goal:'While Enabled is on, the Lamp blinks: it switches on or off every half second. While Enabled is off, it stays still.',
  how:'A Clock fires a pulse at a steady rate. Feed those pulses into something that toggles and you get blinking, like a car indicator.',
  hint:'Clock (interval 500 ms, Enabled wired to Enabled) → T Flip-Flop → Lamp. The Clock\'s State output also works.'},
 // ---- Expert
 {id:'full',tier:4,t:'Full adder',ban:NOCALC,ins:[['A','bool'],['B','bool'],['Cin','bool']],outs:[['Sum','bool'],['Cout','bool']],f:i=>{const s=i.A+i.B+i.Cin;return{Sum:s%2===1,Cout:s>=2};},
  goal:'Add three bits: A, B and a carry-in. Sum is the ones digit, Cout is the carry out. Gates only.',
  how:'A full adder is two half adders: add A and B, then add Cin to that sum. Carry out is on if either half adder carried. Chain these to add numbers of any size.',
  hint:'S1 = A XOR B (built from gates). Sum = S1 XOR Cin. Cout = (A AND B) OR (S1 AND Cin).'},
 {id:'add2',tier:4,t:'2-bit adder',ban:NOCALC,ins:[['A0','bool'],['A1','bool'],['B0','bool'],['B1','bool']],outs:[['S0','bool'],['S1','bool'],['S2','bool']],
  f:i=>{const s=(i.A0+2*i.A1)+(i.B0+2*i.B1);return{S0:!!(s&1),S1:!!(s&2),S2:!!(s&4)};},
  goal:'Add two 2-bit numbers (A1 A0) + (B1 B0) and show the 3-bit result S2 S1 S0. Example: 3 + 1 = 4 → S2 on, S1 off, S0 off. Gates only.',
  how:'Bit 0 uses a half adder. Bit 1 uses a full adder that takes the carry from bit 0. Its carry out becomes S2. Make a chip out of your adder to keep things tidy!',
  hint:'Half adder on A0,B0 → S0 and C0. Full adder on A1,B1,C0 → S1 and S2.'},
 {id:'bin',tier:4,t:'Binary decoder',ban:['TOBITS','FROMBITS','SCRIPT','FUNC','BITW'],ins:[['B0','bool'],['B1','bool'],['B2','bool'],['B3','bool']],outs:[['Value','num']],
  f:i=>({Value:i.B0*1+i.B1*2+i.B2*4+i.B3*8}),
  goal:'Turn four bits into a number. B0 is worth 1, B1 worth 2, B2 worth 4, B3 worth 8. Value is the total.',
  how:'Binary is base 2: each bit is worth double the one before. Pick each bit\'s worth with a Select node (on → its worth, off → 0) and add them up with Math.',
  hint:'Four Select nodes (If on: 1, 2, 4, 8, If off: 0) and three Math + nodes.'},
 {id:'third',tier:4,t:'Every third press',ins:[['Press','trig']],outs:[['Out','trig']],
  steps:[{pulse:['Press','Press'],expect:{Out:0}},{pulse:'Press',expect:{Out:1}},{pulse:['Press','Press'],expect:{Out:0}},{pulse:'Press',expect:{Out:1}},{pulse:['Press','Press','Press','Press','Press','Press'],expect:{Out:2}}],
  goal:'Out fires on every third Press: the 3rd, 6th, 9th…',
  how:'This is a frequency divider. Count presses, and when the count reaches 3, fire and start over.',
  hint:'Counter (max 3, wrap on, start 0) and Compare, or use the Counter\'s Hit max output.'},
 {id:'traffic',tier:4,t:'Traffic sequencer',ins:[['Tick','trig']],outs:[['State','num']],
  steps:[{expect:{State:0}},{pulse:'Tick',expect:{State:1}},{pulse:'Tick',expect:{State:2}},{pulse:'Tick',expect:{State:3}},{pulse:'Tick',expect:{State:0}},{pulse:['Tick','Tick'],expect:{State:2}}],
  goal:'Each Tick moves State to the next step: 0 → 1 → 2 → 3 → back to 0. (Wire State into a Traffic Light to see it work!)',
  how:'A state machine walks through a fixed list of states. A counter that wraps around is the simplest one.',
  hint:'Counter with Min 0, Max 3 and Wrap on.'},
 {id:'lock',tier:4,t:'Combination lock',ins:[['Code','num'],['Enter','trig']],outs:[['Unlocked','bool']],
  steps:[{expect:{Unlocked:false}},{set:{Code:123},pulse:'Enter',expect:{Unlocked:false}},{set:{Code:427},expect:{Unlocked:false}},{pulse:'Enter',expect:{Unlocked:true}},{set:{Code:5},expect:{Unlocked:true}},{pulse:'Enter',expect:{Unlocked:false}}],
  goal:'Unlock only when Enter is pressed while Code is 427. Typing 427 without pressing Enter must not unlock it, and a wrong code + Enter locks it again.',
  how:'The comparison "is the code 427?" is live, but the lock should only change when Enter is pressed. Store the comparison result in memory at the Enter moment.',
  hint:'Compare (Code = 427) → D of a D Flip-Flop, Enter → Clock, Q → Unlocked.'},
];
// ---- v6.5: many more challenges. pre = nodes already on the board: {key:[type,props,x,y,label]}, w = wires ('IN:A', 'OUT:Lamp', 'key.port')
const DV=(dev,prop,p)=>({dev,prop,p:p||{}});
const GATES_ONLY=NOCALC;
CHAL.push(
 // ================= BEGINNER
 {id:'cross',tier:0,t:'Crossed wires',ins:[['A','bool'],['B','bool']],outs:[['X','bool'],['Y','bool']],f:i=>({X:i.B,Y:i.A}),
  goal:'Swap the signals: X should copy B, and Y should copy A.',how:'Wires can cross over each other. Where a wire goes matters, not how it gets there.',hint:'B → X and A → Y. No nodes needed.'},
 {id:'fan3',tier:0,t:'One switch, three lamps',ins:[['A','bool']],outs:[['L1','bool'],['L2','bool'],['L3','bool']],f:i=>({L1:i.A,L2:i.A,L3:!i.A}),
  goal:'Switch A lights L1 and L2. L3 is the warning lamp: it is on only when A is off.',how:'One output can feed as many inputs as you like. This is called fan-out.',hint:'Drag three wires out of A. One of them goes through a NOT.'},
 {id:'reallamp',tier:0,t:'A real lamp',ins:[['A','bool']],outs:[['Lamp','bool',DV('LAMP','on',{color:'#ffd84a',size:40})]],f:i=>({Lamp:i.A}),
  goal:'This time the output is a real Lamp device. Make it shine when A is on.',how:'Devices are nodes with a body on the board: lamps, doors, fans, screens. Their inputs work like any other node.',hint:'Wire A into the Lamp\'s On input.'},
 {id:'autodoor',tier:0,t:'Automatic door',ins:[['Sensor','bool']],outs:[['Door','bool',DV('DOOR','open',{w:120,h:80})]],f:i=>({Door:i.Sensor}),
  goal:'Open the sliding Door whenever the Sensor sees someone.',how:'The Door device slides open while its Open input is on, and closes when it turns off.',hint:'Sensor → Door\'s Open input.'},
 {id:'shownum',tier:0,t:'Show a number',ins:[['X','num']],outs:[['Screen','num',DV('SEG7','value',{digits:3,size:34})]],cases:[{X:7},{X:42},{X:105}],f:i=>({Screen:i.X}),
  goal:'Show the number X on the 7-segment display.',how:'Numbers travel through wires too. The 7-segment display draws whatever number arrives at its Value input.',hint:'X → Value on the display. Click + and − on X to try it.'},
 {id:'notnot',tier:0,t:'Complete: double negative',pre:{n:{n1:['NOT',{},300,40]},w:[['IN:A','n1.in']]},ins:[['A','bool']],outs:[['Lamp','bool']],f:i=>({Lamp:i.A}),
  goal:'One NOT is already placed, which flips A. Finish the circuit so the Lamp ends up matching A exactly.',how:'Two NOTs in a row cancel out: flipping something twice puts it back where it started.',hint:'Add a second NOT after the first, then wire it to the Lamp.'},
 {id:'fixor',tier:0,t:'Fix: wrong gate',fix:1,pre:{n:{g:['AND',{},320,40]},w:[['IN:Front','g.a'],['IN:Back','g.b'],['g.out','OUT:Chime']]},ins:[['Front','bool'],['Back','bool']],outs:[['Chime','bool']],f:i=>({Chime:i.Front||i.Back}),
  goal:'Someone wired this doorbell so it only chimes when BOTH doors open at once. Fix it so either door rings the Chime.',how:'Picking the right gate is half the job. AND needs everything; OR needs anything.',hint:'Replace the AND with an OR (delete it, add an OR, and rewire).'},
 {id:'alwayson',tier:0,t:'Always on',ins:[['A','bool']],outs:[['Lamp','bool']],f:()=>({Lamp:true}),
  goal:'The Lamp must stay on no matter what Switch A does.',how:'A signal ORed with its own opposite is always on, because one of the two is always true. A Number node set to 1 also counts as on.',hint:'A OR (NOT A). Or a Number node with value 1.'},
 // ================= EASY
 {id:'and3',tier:1,t:'Three-key vault',ins:[['A','bool'],['B','bool'],['C','bool']],outs:[['Vault','bool']],f:i=>({Vault:i.A&&i.B&&i.C}),
  goal:'The vault opens only when all three keys A, B and C are turned.',how:'Gates can have more than two inputs. Select an AND and change its Inputs setting to 3.',hint:'One AND with 3 inputs, or two ANDs chained.'},
 {id:'or4',tier:1,t:'Any of four',ins:[['A','bool'],['B','bool'],['C','bool'],['D','bool']],outs:[['Alarm','bool']],f:i=>({Alarm:i.A||i.B||i.C||i.D}),
  goal:'Four sensors guard a museum. Sound the Alarm if any one of them is tripped.',how:'An OR with four inputs, or a chain of ORs. Both give the same truth table.',hint:'OR node, Inputs = 4 in its Settings.'},
 {id:'aonly',tier:1,t:'Only A',ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A&&!i.B}),
  goal:'Out is on when A is on and B is off. Nothing else.',how:'"And not" is a very common pattern: allow something unless something else blocks it.',hint:'B → NOT, then AND it with A.'},
 {id:'seatbelt',tier:1,t:'Seatbelt chime',ins:[['Engine','bool'],['Moving','bool'],['Buckled','bool']],outs:[['Chime','bool']],f:i=>({Chime:i.Engine&&i.Moving&&!i.Buckled}),
  goal:'Chime when the Engine is on and the car is Moving but the seatbelt is not Buckled.',how:'Three conditions joined with AND, one of them flipped by a NOT.',hint:'AND with 3 inputs: Engine, Moving, NOT Buckled.'},
 {id:'odd3',tier:1,t:'Odd one out',ins:[['A','bool'],['B','bool'],['C','bool']],outs:[['Odd','bool']],f:i=>({Odd:(i.A+i.B+i.C)%2===1}),
  goal:'Light Odd when an odd number of A, B and C are on (one or all three).',how:'XOR is a parity checker: chaining XORs tells you whether the count of on inputs is odd.',hint:'XOR with 3 inputs, or (A XOR B) XOR C.'},
 {id:'allsame',tier:1,t:'All or nothing',ins:[['A','bool'],['B','bool'],['C','bool']],outs:[['Agree','bool']],f:i=>({Agree:i.A===i.B&&i.B===i.C}),
  goal:'Agree is on when A, B and C all match: all on, or all off.',how:'"All on" is an AND. "All off" is a NOR. Agree is either of those.',hint:'AND(A,B,C) OR NOR(A,B,C).'},
 {id:'porch',tier:1,t:'Porch light',ins:[['Dark','bool'],['Motion','bool'],['Override','bool']],outs:[['Light','bool']],f:i=>({Light:(i.Dark&&i.Motion)||i.Override}),
  goal:'The porch Light turns on when it is Dark and Motion is seen, or any time the Override switch is on.',how:'Mix gates: an AND for the automatic part, then an OR for the manual override.',hint:'AND(Dark, Motion) → OR with Override.'},
 {id:'parking',tier:1,t:'Parking sensors',ins:[['Front','bool'],['Back','bool'],['Side','bool']],outs:[['Beep','bool'],['Stop','bool']],f:i=>({Beep:i.Front||i.Back||i.Side,Stop:i.Front&&i.Back&&i.Side}),
  goal:'Beep when any sensor sees something. Show Stop only when all three do.',how:'The same inputs can feed different gates at once. Two outputs, two answers.',hint:'A 3-input OR for Beep, a 3-input AND for Stop.'},
 {id:'cplalarm',tier:1,t:'Complete: four-zone alarm',pre:{n:{o:['OR',{inputs:3},320,60]},w:[['IN:Door','o.a'],['IN:Window','o.b'],['IN:Motion','o.c']]},ins:[['Armed','bool'],['Door','bool'],['Window','bool'],['Motion','bool']],outs:[['Siren','bool']],f:i=>({Siren:i.Armed&&(i.Door||i.Window||i.Motion)}),
  goal:'The OR that watches Door, Window and Motion is already built. Finish it so the Siren only sounds while the system is Armed.',how:'Build on what is there: the OR answers "is anything happening?", you add "and are we armed?".',hint:'AND the OR\'s output with Armed, then wire to Siren.'},
 {id:'fixnor',tier:1,t:'Fix: inverted logic',fix:1,pre:{n:{g:['OR',{},320,40]},w:[['IN:Smoke','g.a'],['IN:Heat','g.b'],['g.out','OUT:Safe']]},ins:[['Smoke','bool'],['Heat','bool']],outs:[['Safe','bool']],f:i=>({Safe:!(i.Smoke||i.Heat)}),
  goal:'The Safe lamp is lit exactly when it should be dark! Safe should be on only when there is no Smoke and no Heat.',how:'An OR tells you "danger". Flip it and you get "safe". NOR does both in one gate.',hint:'Add a NOT after the OR, or swap the OR for a NOR.'},
 {id:'onegate',tier:1,t:'Efficiency: one gate only',maxNodes:1,ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:!i.A&&!i.B}),
  goal:'Out is on only when A and B are both off. You may use just ONE node.',how:'NOT A AND NOT B is exactly what a NOR gate does. Knowing your gates saves parts.',hint:'A single NOR.'},
 {id:'stairs3',tier:1,t:'Three-way switch',ins:[['A','bool'],['B','bool'],['C','bool']],outs:[['Light','bool']],f:i=>({Light:(i.A+i.B+i.C)%2===1}),
  goal:'A long hallway has three switches. Flipping ANY one of them must change the Light.',how:'This is the hallway light with three switches. Each flip changes the parity, so XOR handles it.',hint:'Chain two XORs, or use a 3-input XOR.'},
 // ================= INTERMEDIATE
 {id:'nandand',tier:2,t:'Universal gate: AND',allow:['NAND'],ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A&&i.B}),
  goal:'Build an AND using only NAND gates.',how:'NAND is AND followed by NOT. Undo the NOT with a second NAND used as an inverter.',hint:'NAND(A,B) → a NAND with both inputs tied to that.'},
 {id:'nornot',tier:2,t:'NOR is universal too',allow:['NOR'],ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A||i.B}),
  goal:'Build an OR using only NOR gates.',how:'NOR is OR followed by NOT, so a second NOR (inputs tied together) flips it back.',hint:'NOR(A,B) → NOR(x,x).'},
 {id:'xor4',tier:2,t:'Efficiency: XOR in four NANDs',allow:['NAND'],maxNodes:4,ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A!==i.B}),
  goal:'Build XOR from NAND gates, using no more than four of them.',how:'A classic chip design: M = NAND(A,B). Then NAND(A,M) and NAND(B,M) feed one last NAND.',hint:'M = NAND(A,B); P = NAND(A,M); Q = NAND(B,M); Out = NAND(P,Q).'},
 {id:'fixxor',tier:2,t:'Fix: broken XOR',fix:1,ban:GATES_ONLY,pre:{n:{o:['OR',{},300,0],n:['AND',{},300,140],a:['AND',{},520,60]},w:[['IN:A','o.a'],['IN:B','o.b'],['IN:A','n.a'],['IN:B','n.b'],['o.out','a.a'],['n.out','a.b'],['a.out','OUT:Out']]},ins:[['A','bool'],['B','bool']],outs:[['Out','bool']],f:i=>({Out:i.A!==i.B}),
  goal:'This XOR was built from gates, but one gate is wrong, so the lamp never lights. Find it and fix it.',how:'XOR = (A OR B) AND NOT (A AND B). Check each gate against that formula.',hint:'The lower gate should be a NAND, not an AND.'},
 {id:'halfsub',tier:2,t:'Half subtractor',ban:GATES_ONLY,ins:[['A','bool'],['B','bool']],outs:[['Diff','bool'],['Borrow','bool']],f:i=>({Diff:i.A!==i.B,Borrow:!i.A&&i.B}),
  goal:'Subtract bits: A − B. Diff is the result bit, Borrow is on when you have to borrow (0 − 1).',how:'Like the half adder, the difference bit is XOR. A borrow happens only when A is 0 and B is 1.',hint:'Diff = A XOR B (from gates). Borrow = (NOT A) AND B.'},
 {id:'cmp1',tier:2,t:'Bit comparator',ban:GATES_ONLY,ins:[['A','bool'],['B','bool']],outs:[['Greater','bool'],['Equal','bool'],['Less','bool']],f:i=>({Greater:i.A&&!i.B,Equal:i.A===i.B,Less:!i.A&&i.B}),
  goal:'Compare two bits. Exactly one of Greater (A>B), Equal or Less (A<B) is on.',how:'A>B only when A=1, B=0. A<B only when A=0, B=1. Equal is when neither of those is true.',hint:'Greater = A AND NOT B. Less = NOT A AND B. Equal = NOR(Greater, Less).'},
 {id:'dec2',tier:2,t:'2-to-4 decoder',ban:GATES_ONLY,ins:[['A1','bool'],['A0','bool']],outs:[['Y0','bool'],['Y1','bool'],['Y2','bool'],['Y3','bool']],f:i=>{const v=i.A1*2+i.A0;return{Y0:v===0,Y1:v===1,Y2:v===2,Y3:v===3};},
  goal:'The 2-bit number A1 A0 picks one of four lamps. Light only Y0 for 00, Y1 for 01, Y2 for 10 and Y3 for 11.',how:'A decoder turns a binary number into "one lamp lit". Computers use them to pick memory addresses.',hint:'Make NOT A1 and NOT A0, then four ANDs, one per combination.'},
 {id:'gray3',tier:2,t:'Gray code',ins:[['B2','bool'],['B1','bool'],['B0','bool']],outs:[['G2','bool'],['G1','bool'],['G0','bool']],f:i=>({G2:i.B2,G1:i.B2!==i.B1,G0:i.B1!==i.B0}),
  goal:'Turn a 3-bit binary number into Gray code: G2 = B2, G1 = B2 XOR B1, G0 = B1 XOR B0.',how:'In Gray code only one bit changes between neighbouring numbers. Rotary encoders use it so they never misread.',hint:'B2 straight through, and two XOR gates.'},
 {id:'bigger',tier:2,t:'The bigger number',ins:[['X','num'],['Y','num']],outs:[['Max','num']],cases:[{X:3,Y:9},{X:12,Y:4},{X:-2,Y:-7},{X:5,Y:5}],f:i=>({Max:Math.max(i.X,i.Y)}),
  goal:'Max shows whichever of X and Y is larger.',how:'Math can do it in one step (max), or Compare and Select can choose between them.',hint:'Math node, op = max. Or Compare X > Y → Select.'},
 {id:'average',tier:2,t:'Average',ins:[['X','num'],['Y','num']],outs:[['Avg','num']],cases:[{X:2,Y:4},{X:10,Y:0},{X:-3,Y:3},{X:7,Y:8}],f:i=>({Avg:(i.X+i.Y)/2}),
  goal:'Avg is the average of X and Y.',how:'Add them, then divide by 2. Math nodes chain like a calculator.',hint:'Math (+) → Math (÷ 2).'},
 {id:'f2c',tier:2,t:'Fahrenheit to Celsius',ins:[['F','num']],outs:[['C','num']],cases:[{F:32},{F:212},{F:-40},{F:50}],f:i=>({C:(i.F-32)*5/9}),
  goal:'Convert F (Fahrenheit) to C (Celsius): C = (F − 32) × 5 ÷ 9.',how:'Formulas become chains of Math nodes, one step at a time, just like on a calculator.',hint:'Math (− 32) → Math (× 5) → Math (÷ 9).'},
 {id:'evenodd',tier:2,t:'Odd or even',ins:[['N','num']],outs:[['Even','bool']],cases:[{N:0},{N:1},{N:6},{N:13},{N:100}],f:i=>({Even:i.N%2===0}),
  goal:'Light Even when the whole number N is even.',how:'mod gives the remainder after dividing. An even number divided by 2 leaves 0.',hint:'Math N mod 2 → Compare = 0.'},
 {id:'grades',tier:2,t:'Exam results',ins:[['Score','num']],outs:[['Pass','bool'],['Distinction','bool']],cases:[{Score:12},{Score:49},{Score:50},{Score:79},{Score:80},{Score:100}],f:i=>({Pass:i.Score>=50,Distinction:i.Score>=80}),
  goal:'Pass is on for a Score of 50 or more. Distinction is on for 80 or more.',how:'Two Compare nodes looking at the same number with different thresholds.',hint:'Compare ≥ 50 and Compare ≥ 80.'},
 {id:'limiter',tier:2,t:'Volume limiter',ins:[['X','num']],outs:[['Volume','num']],cases:[{X:-5},{X:0},{X:4},{X:10},{X:25}],f:i=>({Volume:Math.min(10,Math.max(0,i.X))}),
  goal:'Pass X through to Volume, but never below 0 or above 10.',how:'Clamping keeps a value inside a safe range. Speakers, motors and game health bars all use it.',hint:'The Clamp node (Min 0, Max 10).'},
 {id:'coolfan',tier:2,t:'Cooling fan',ins:[['Temp','num']],outs:[['Fan','bool',DV('FAN','power',{size:70})]],cases:[{Temp:20},{Temp:30},{Temp:31},{Temp:45}],f:i=>({Fan:i.Temp>30}),
  goal:'Spin the real Fan when Temp is above 30.',how:'Sensors give numbers, devices want on/off. Compare is the bridge between them.',hint:'Compare Temp > 30 → the Fan\'s Power input.'},
 {id:'fuel',tier:2,t:'Fuel gauge',ins:[['Litres','num']],outs:[['Gauge','num',DV('GAUGE','value',{label:'FUEL %',size:110})]],cases:[{Litres:0},{Litres:25},{Litres:50},{Litres:13}],f:i=>({Gauge:i.Litres*2}),
  goal:'The tank holds 50 litres. Show the fuel level on the Gauge as a percentage (0 to 100).',how:'Scaling: 50 litres is 100%, so multiply by 2. A Map node can also scale one range to another.',hint:'Math × 2, or Map 0–50 to 0–100.'},
 {id:'shout',tier:2,t:'Shout it',ins:[['Text','text']],outs:[['Loud','text']],cases:[{Text:'hello'},{Text:'Go team'},{Text:'abc'}],f:i=>({Loud:i.Text.toUpperCase()+'!'}),
  goal:'Turn the Text into capitals and add an exclamation mark: "hello" becomes "HELLO!".',how:'Text nodes chain too: change the case, then join on the "!".',hint:'Case (upper) → Join with "!" (separator empty).'},
 {id:'pwlen',tier:2,t:'Password check',ins:[['Password','text']],outs:[['Strong','bool']],cases:[{Password:'cat'},{Password:'1234567'},{Password:'12345678'},{Password:'correcthorse'}],f:i=>({Strong:i.Password.length>=8}),
  goal:'Strong is on when the Password is at least 8 characters long.',how:'Length turns text into a number, and Compare turns that number into an answer.',hint:'Length → Compare ≥ 8.'},
 {id:'spam',tier:2,t:'Spam filter',ins:[['Message','text']],outs:[['Spam','bool']],cases:[{Message:'Lunch at noon?'},{Message:'Get a FREE phone'},{Message:'free pizza inside'},{Message:'See you soon'}],f:i=>({Spam:i.Message.toLowerCase().includes('free')}),
  goal:'Flag the Message as Spam if it contains the word "free", in any capitals.',how:'Contains searches text. Lower-case everything first so FREE and free look the same.',hint:'Case (lower) → Contains "free".'},
 {id:'fixthermo',tier:2,t:'Fix: backwards thermostat',fix:1,pre:{n:{c:['COMPARE',{op:'>',b:18},320,30]},w:[['IN:Temp','c.a'],['c.out','OUT:Heater']]},ins:[['Temp','num']],outs:[['Heater','bool']],cases:[{Temp:5},{Temp:17},{Temp:18},{Temp:30}],f:i=>({Heater:i.Temp<18}),
  goal:'This heater turns ON when it is already warm. Fix it so it heats only below 18.',how:'Bugs are often one setting, not the wiring. Check what each node is actually asking.',hint:'Change the Compare\'s op from > to <.'},
 {id:'crossing',tier:2,t:'Pedestrian crossing',ins:[['Walk','bool']],outs:[['Signal','num',DV('TRAFFIC','state',{size:26})]],cases:[{Walk:false},{Walk:true}],f:i=>({Signal:i.Walk?0:2}),
  goal:'When the Walk button is on, show red to cars (state 0). Otherwise show green (state 2).',how:'The Traffic Light takes a number: 0 red, 1 red+amber, 2 green, 3 amber. Select picks one value or another based on on/off.',hint:'Select: Cond = Walk, If on = 0, If off = 2.'},
 // ================= ADVANCED
 {id:'stretch',tier:3,t:'Stretch the pulse',ins:[['Press','trig']],outs:[['Lamp','bool']],
  steps:[{expect:{Lamp:false}},{pulse:'Press',expect:{Lamp:true}},{wait:600,expect:{Lamp:true}},{wait:700,expect:{Lamp:false}}],
  goal:'A press is instant, but the Lamp should stay on for 1 second after each Press, then turn off by itself.',how:'Set a latch when the press arrives, and let a Delay reset it a second later.',hint:'Press → SR Latch Set, and Press → Delay (1 s) → Latch Reset. Q → Lamp.'},
 {id:'kitchen',tier:3,t:'Kitchen timer',ins:[['Start','trig']],outs:[['Cooking','bool'],['Ding','trig']],
  steps:[{expect:{Cooking:false,Ding:0}},{pulse:'Start',wait:900,expect:{Cooking:true,Ding:0}},{wait:1300,expect:{Cooking:false,Ding:1}}],
  goal:'Start begins a 2-second timer. Cooking is on while it counts, and Ding fires once when time is up.',how:'The Delay node has a Waiting output that is on while it counts down.',hint:'Delay 2 s: Start → In, Waiting → Cooking, Out → Ding.'},
 {id:'gatetrig',tier:3,t:'Safety catch',ins:[['Fire','trig'],['Safety','bool']],outs:[['Shot','trig']],
  steps:[{set:{Safety:true},pulse:'Fire',expect:{Shot:0}},{set:{Safety:false},pulse:'Fire',expect:{Shot:1}},{pulse:['Fire','Fire'],expect:{Shot:2}},{set:{Safety:true},pulse:'Fire',expect:{Shot:0}}],
  goal:'Pulses from Fire should reach Shot only while the Safety is off.',how:'Triggers can be gated: a Trigger Gate passes pulses only while it is open. Branch can also route them.',hint:'Trigger Gate: Fire → In, NOT Safety → Open.'},
 {id:'sorter',tier:3,t:'Parcel sorter',ins:[['Parcel','trig'],['Heavy','bool']],outs:[['Truck','trig'],['Van','trig']],
  steps:[{set:{Heavy:true},pulse:'Parcel',expect:{Truck:1,Van:0}},{set:{Heavy:false},pulse:['Parcel','Parcel'],expect:{Truck:0,Van:2}},{set:{Heavy:true},pulse:'Parcel',expect:{Truck:1,Van:0}}],
  goal:'Each Parcel goes to the Truck if it is Heavy, or the Van if not.',how:'Branch sends a trigger down one of two paths depending on an on/off condition. That is an if/else for events.',hint:'Branch: Parcel → In, Heavy → Cond, Yes → Truck, No → Van.'},
 {id:'triple',tier:3,t:'Triple tap',ins:[['Press','trig']],outs:[['Out','trig']],
  steps:[{pulse:'Press',expect:{Out:3}},{pulse:['Press','Press'],expect:{Out:6}}],
  goal:'Every Press makes Out fire three times.',how:'Repeat fires its output a set number of times for each trigger in. Loops for events.',hint:'Repeat node, Times = 3.'},
 {id:'anybtn',tier:3,t:'Any button',ins:[['A','trig'],['B','trig'],['C','trig']],outs:[['Bell','trig']],
  steps:[{pulse:'A',expect:{Bell:1}},{pulse:['B','C'],expect:{Bell:2}},{expect:{Bell:0}}],
  goal:'Ring the Bell once for every press of A, B or C.',how:'Several trigger sources can be merged into one stream. Any Trigger does this neatly.',hint:'Any Trigger: A, B and C in, Out → Bell.'},
 {id:'score',tier:3,t:'Scoreboard',ins:[['Goal','trig'],['Penalty','trig'],['Reset','trig']],outs:[['Score','num',DV('SEG7','value',{digits:2,size:34})]],
  steps:[{expect:{Score:0}},{pulse:['Goal','Goal','Goal'],expect:{Score:3}},{pulse:'Penalty',expect:{Score:2}},{pulse:'Reset',expect:{Score:0}},{pulse:'Goal',expect:{Score:1}}],
  goal:'Goal adds a point, Penalty takes one away, Reset clears it. Show the Score on the 7-segment display.',how:'A Counter counts up and down. Wire its Value to the display.',hint:'Counter: Goal → Inc, Penalty → Dec, Reset → Reset, Value → display.'},
 {id:'remember',tier:3,t:'Remember the number',ins:[['X','num'],['Save','trig']],outs:[['Saved','num']],
  steps:[{set:{X:7},expect:{Saved:0}},{pulse:'Save',expect:{Saved:7}},{set:{X:3},expect:{Saved:7}},{pulse:'Save',expect:{Saved:3}}],
  goal:'Saved keeps the value X had the last time Save fired, even when X changes later.',how:'A Register stores any value on a trigger, like a D flip-flop for numbers.',hint:'Register: X → Data, Save → Store.'},
 {id:'countdown',tier:3,t:'Countdown',ins:[['Load','trig'],['Tick','trig']],outs:[['Count','num'],['Liftoff','bool']],
  steps:[{pulse:'Load',expect:{Count:5,Liftoff:false}},{pulse:['Tick','Tick'],expect:{Count:3,Liftoff:false}},{pulse:['Tick','Tick','Tick'],expect:{Count:0,Liftoff:true}},{pulse:'Tick',expect:{Count:0,Liftoff:true}},{pulse:'Load',expect:{Count:5,Liftoff:false}}],
  goal:'Load sets Count to 5. Each Tick counts down by one, never below 0. Liftoff is on when Count reaches 0.',how:'The Counter has Set, Set to, Dec and a Min. Compare spots zero.',hint:'Counter (Set to 5, Min 0): Load → Set, Tick → Dec. Compare Value = 0 → Liftoff.'},
 {id:'chaser',tier:3,t:'Light chaser',ins:[['Tick','trig']],outs:[['L1','bool'],['L2','bool'],['L3','bool']],
  steps:[{expect:{L1:true,L2:false,L3:false}},{pulse:'Tick',expect:{L1:false,L2:true,L3:false}},{pulse:'Tick',expect:{L1:false,L2:false,L3:true}},{pulse:'Tick',expect:{L1:true,L2:false,L3:false}}],
  goal:'One light at a time runs along L1 → L2 → L3 → L1 with each Tick. L1 starts lit.',how:'A wrapping Counter makes 0, 1, 2, 0… and a Compare per lamp lights the one that matches.',hint:'Counter (Max 2, Wrap). Three Compares: = 0, = 1, = 2.'},
 {id:'twopress',tier:3,t:'Press twice to arm',ins:[['Arm','trig'],['Disarm','trig']],outs:[['Armed','bool']],
  steps:[{pulse:'Arm',expect:{Armed:false}},{pulse:'Arm',expect:{Armed:true}},{pulse:'Arm',expect:{Armed:true}},{pulse:'Disarm',expect:{Armed:false}},{pulse:'Arm',expect:{Armed:false}},{pulse:'Arm',expect:{Armed:true}}],
  goal:'The alarm arms only on the second press of Arm, so a single bump does nothing. Disarm resets it.',how:'Count the presses and compare: armed means "2 or more". Disarm resets the count.',hint:'Counter: Arm → Inc, Disarm → Reset. Compare Value ≥ 2 → Armed.'},
 {id:'cpltoggle',tier:3,t:'Complete: on / off buttons',pre:{n:{l:['SRL',{},320,40]},w:[['l.q','OUT:Lamp']]},ins:[['On','trig'],['Off','trig']],outs:[['Lamp','bool']],
  steps:[{expect:{Lamp:false}},{pulse:'On',expect:{Lamp:true}},{pulse:'Off',expect:{Lamp:false}},{pulse:['Off','On'],expect:{Lamp:true}}],
  goal:'The SR Latch is already connected to the Lamp. Wire the two buttons so On and Off work.',how:'Set stores on, Reset stores off. Memory you can control with two buttons.',hint:'On → Set, Off → Reset.'},
 {id:'fixcount',tier:3,t:'Fix: counting by twos',fix:1,pre:{n:{c:['COUNTER',{step:2},320,40]},w:[['IN:Press','c.inc'],['c.value','OUT:Count']]},ins:[['Press','trig']],outs:[['Count','num']],
  steps:[{pulse:'Press',expect:{Count:1}},{pulse:['Press','Press'],expect:{Count:3}}],
  goal:'This counter jumps by 2 each press. Fix it so it counts 1, 2, 3…',how:'Check every setting on a node, not just the wires.',hint:'Select the Counter and set Step to 1.'},
 {id:'airlock',tier:3,t:'Airlock',ins:[['OpenInner','bool'],['OpenOuter','bool']],outs:[['Inner','bool',DV('DOOR','open',{w:90,h:70,color:'#3d9bff'})],['Outer','bool',DV('DOOR','open',{w:90,h:70,color:'#ff9442',direction:'right'})]],
  f:i=>({Inner:i.OpenInner&&!i.OpenOuter,Outer:i.OpenOuter&&!i.OpenInner}),
  goal:'A space station airlock: each door opens on request, but never both at once. If both are requested, both stay shut.',how:'An interlock. Each door says "I may open if I am asked and the other one is not".',hint:'Inner = OpenInner AND NOT OpenOuter. Outer = OpenOuter AND NOT OpenInner.'},
 // ================= EXPERT
 {id:'mux4',tier:4,t:'4-way selector',ban:GATES_ONLY,ins:[['S1','bool'],['S0','bool'],['D0','bool'],['D1','bool'],['D2','bool'],['D3','bool']],outs:[['Out','bool']],f:i=>({Out:[i.D0,i.D1,i.D2,i.D3][i.S1*2+i.S0]}),
  goal:'S1 S0 is a 2-bit number that picks which of D0…D3 reaches Out. Gates only.',how:'Decode S1 S0 into four "select" lines (like the 2-to-4 decoder), AND each with its D, then OR the four results.',hint:'Four 3-input ANDs (one per Dn with the right S combination), then a 4-input OR.'},
 {id:'prio',tier:4,t:'Priority encoder',ban:GATES_ONLY,ins:[['D3','bool'],['D2','bool'],['D1','bool'],['D0','bool']],outs:[['Y1','bool'],['Y0','bool'],['Valid','bool']],
  f:i=>{const k=i.D3?3:i.D2?2:i.D1?1:i.D0?0:-1;return{Y1:k>=2,Y0:k===3||k===1,Valid:k>=0};},
  goal:'Y1 Y0 gives the number of the highest input that is on (D3 wins over D2, and so on). Valid is on when any input is on.',how:'Y1 is on if D3 or D2 is on. Y0 is on for D3, or for D1 when D2 is off.',hint:'Y1 = D3 OR D2. Y0 = D3 OR (D1 AND NOT D2). Valid = OR of all four.'},
 {id:'cmp2',tier:4,t:'2-bit comparator',ban:GATES_ONLY,ins:[['A1','bool'],['A0','bool'],['B1','bool'],['B0','bool']],outs:[['Greater','bool'],['Equal','bool']],
  f:i=>{const a=i.A1*2+i.A0,b=i.B1*2+i.B0;return{Greater:a>b,Equal:a===b};},
  goal:'Compare the 2-bit numbers A1 A0 and B1 B0. Greater means A > B; Equal means they match. Gates only.',how:'The top bits decide first. Only when they are equal do the low bits matter.',hint:'Greater = (A1 AND NOT B1) OR (A1 XNOR B1 AND A0 AND NOT B0). Equal = (A1 XNOR B1) AND (A0 XNOR B0), XNOR built from gates.'},
 {id:'mult2',tier:4,t:'2-bit multiplier',ban:GATES_ONLY,ins:[['A1','bool'],['A0','bool'],['B1','bool'],['B0','bool']],outs:[['P3','bool'],['P2','bool'],['P1','bool'],['P0','bool']],
  f:i=>{const p=(i.A1*2+i.A0)*(i.B1*2+i.B0);return{P3:!!(p&8),P2:!!(p&4),P1:!!(p&2),P0:!!(p&1)};},
  goal:'Multiply two 2-bit numbers. P3 P2 P1 P0 is the 4-bit product (3 × 3 = 9 = 1001). Gates only.',how:'Long multiplication in binary: each partial product is an AND, then half adders add up the columns.',hint:'P0 = A0·B0. P1 = A1·B0 XOR A0·B1 (carry c = their AND). P2 = A1·B1 XOR c. P3 = A1·B1 AND c.'},
 {id:'parity4',tier:4,t:'Efficiency: parity bit',maxNodes:3,ins:[['B3','bool'],['B2','bool'],['B1','bool'],['B0','bool']],outs:[['Parity','bool']],f:i=>({Parity:(i.B3+i.B2+i.B1+i.B0)%2===1}),
  goal:'Parity is on when an odd number of the four bits are on. Use at most 3 nodes.',how:'Error-checking codes add a parity bit so a single flipped bit can be spotted. XOR chains compute it.',hint:'Three 2-input XORs in a tree, or one 4-input XOR.'},
 {id:'cpladd2',tier:4,t:'Complete: 2-bit adder',ban:GATES_ONLY,pre:{n:{o:['OR',{},300,0],n:['NAND',{},300,130],x:['AND',{},500,60],c0:['AND',{},300,260]},w:[['IN:A0','o.a'],['IN:B0','o.b'],['IN:A0','n.a'],['IN:B0','n.b'],['o.out','x.a'],['n.out','x.b'],['x.out','OUT:S0'],['IN:A0','c0.a'],['IN:B0','c0.b']]},
  ins:[['A1','bool'],['A0','bool'],['B1','bool'],['B0','bool']],outs:[['S2','bool'],['S1','bool'],['S0','bool']],f:i=>{const s=(i.A0+2*i.A1)+(i.B0+2*i.B1);return{S0:!!(s&1),S1:!!(s&2),S2:!!(s&4)};},
  goal:'Bit 0 is done: a half adder makes S0, and its carry comes out of the bottom AND. Build bit 1 (a full adder using A1, B1 and that carry) for S1 and S2.',how:'Real adders are a chain of these stages. Each stage passes its carry to the next.',hint:'Full adder: S1 = A1 XOR B1 XOR carry. S2 = (A1 AND B1) OR ((A1 XOR B1) AND carry).'},
 {id:'reaction',tier:4,t:'Reaction timer',ins:[['Start','trig'],['Stop','trig']],outs:[['Seconds','num']],
  steps:[{pulse:'Start',wait:1000},{pulse:'Stop',expect:{Seconds:{range:[0.9,1.2]}}},{wait:500,expect:{Seconds:{range:[0.9,1.2]}}}],
  goal:'Measure the time between Start and Stop, in seconds. After Stop the reading must hold still.',how:'A Stopwatch runs while started and keeps its value when stopped.',hint:'Stopwatch: Start → Start (and Reset), Stop → Stop, Seconds → Seconds.'},
 {id:'code42',tier:4,t:'Two-digit code',ins:[['Digit','num'],['Enter','trig']],outs:[['Open','bool']],
  steps:[{set:{Digit:4},pulse:'Enter',expect:{Open:false}},{set:{Digit:2},pulse:'Enter',expect:{Open:true}},{set:{Digit:2},pulse:'Enter',expect:{Open:false}},{set:{Digit:1},pulse:'Enter'},{set:{Digit:2},pulse:'Enter',expect:{Open:false}},{set:{Digit:4},pulse:'Enter'},{set:{Digit:2},pulse:'Enter',expect:{Open:true}}],
  goal:'Digits arrive one at a time with Enter. Open only when the last two digits entered were 4 then 2. Any other entry closes it.',how:'You need to remember the previous digit. A Register stores it; on each Enter, first check (previous = 4 AND digit = 2), then store the new digit.',hint:'Compare Digit = 2 and Compare Register = 4 → AND → D Flip-Flop D. Enter → flip-flop Clock first, then → Register Store (wire them in that order).'},
 {id:'seqlock',tier:4,t:'Light sequencer',ins:[['Tick','trig']],outs:[['Screen','text']],
  steps:[{expect:{Screen:'RED'}},{pulse:'Tick',expect:{Screen:'AMBER'}},{pulse:'Tick',expect:{Screen:'GREEN'}},{pulse:'Tick',expect:{Screen:'RED'}}],
  goal:'Screen shows RED, then AMBER, then GREEN, then RED again, moving on with each Tick.',how:'A Sequencer steps through a list of values. Turn Loop on so it wraps around.',hint:'Sequencer with Steps set to 3 (in its Settings), values RED,AMBER,GREEN and Loop on. Tick → Next, Value → Screen.'},
);

CHAL.forEach((c,i)=>c._o=i);CHAL.sort((a,b)=>a.tier-b.tier||a._o-b._o);
const chKind=c=>c.fix?['fix','Fix the bug']:c.pre?['cpl','Complete it']:c.outs.some(o=>o[2])?['dev','Real device']:c.maxNodes?['eff','Efficiency']:c.allow?['lim','Gate limit']:c.steps?['seq','Memory & time']:null;
const chalById=id=>CHAL.find(c=>c.id===id);
PR.chal=PR.chal||{};
const CHSAVE='signal-foundry-chal-v1';
const chSaves=()=>{try{return JSON.parse(localStorage.getItem(CHSAVE))||{};}catch(e){return{};}};
function chStash(){if(!P||!P.chal)return;const s=chSaves();s[P.chal]=clone(P);try{localStorage.setItem(CHSAVE,JSON.stringify(s));}catch(e){}}
function chBuild(ch){const{g,N,L}=mk();const pre=ch.pre||{n:{},w:[]};const pk=Object.keys(pre.n);const S=scSpec(ch);const look=nm=>S.it.find(i=>i.nm===nm)||{};
 const preX=pk.length?Math.max(...pk.map(k=>pre.n[k][2]??300)):300;const outX=Math.max(740,preX+300);
 const ids={},ins={},outs={};ch.ins.forEach(([nm,t],i)=>{const l=look(nm);ins[nm]=N('CHIN',0,i*(l.a?190:120),{name:nm,type:t,skin:l.a,col:l.col},nm);});
 let oy=0;ch.outs.forEach(([nm,t,dv])=>{let n;const l=look(nm);if(dv){n=N(dv.dev,outX,oy,Object.assign({},dv.p),nm);n.chOut=nm;n.chProp=dv.prop;oy+=230;}else{n=N('CHOUT',outX,oy,{name:nm,type:t,look:'lamp',skin:l.a,col:l.col},nm);oy+=190;}outs[nm]=n;});
 const scW=500,scX=Math.round((outX+170)/2-scW/2);N('SCENE',scX,-400,{},S.B.l);
 pk.forEach((k,i)=>{const[t,p,x,y,lb]=pre.n[k];ids[k]=N(t,x??300,y??i*130,Object.assign({},p||{}),lb);ids[k].chPre=1;ids[k].chKey=k;});
 const end=e=>e.startsWith('IN:')?[ins[e.slice(3)],'out']:e.startsWith('OUT:')?(()=>{const o=outs[e.slice(4)];return[o,o.chProp||'in'];})():(()=>{const[a,b]=e.split('.');return[ids[a],b];})();
 for(const[f,t]of pre.w){const a=end(f),z=end(t);g.wires.push({id:uid(),f:[a[0].id,a[1]],t:[z[0].id,z[1]]});}
 const H=Math.max(ch.ins.length*120,oy,...pk.map(k=>(pre.n[k][3]??0)+140));
 g.regions=[{id:uid(),title:S.B.l+' · '+ch.t,color:S.B.c,x:-60,y:-460,w:outX+340,h:H+520}];
 return{v:2,name:'Challenge: '+ch.t,g,chips:{},disp:{bg:'#050809'},chal:ch.id};}
function startChal(id,fresh){const ch=chalById(id);if(!ch)return;scStop();
 if(!P.chal&&G.nodes.length&&!(P.name==='Hello World'&&G.nodes.length<=4)){const s=slots();const nm=(P.name||'My machine')+' (before challenges)';s[nm]=clone(P);setSlots(s);toast('Your board was saved in Projects as "'+nm+'".');}
 chStash();const sv=!fresh&&chSaves()[id];if(!PR.disp.hidden){PR.disp.hidden=true;placeDisp();}pushUndo();loadProject(sv&&sv.g?sv:chBuild(ch));chRes=null;closeModal();renderChal();setTimeout(fit,30);}
let chRes=null;
function chList(){const done=Object.keys(PR.chal).filter(k=>chalById(k)).length;
 modal(`<h2>Challenges</h2><p>Learn circuits one step at a time, from your first wire to a working adder. Each challenge gives you test inputs and outputs: build the circuit between them, then press <b>Check</b>. ${done} of ${CHAL.length} passed.</p><div class="chl">${TIERS.map((tn,ti)=>`<div class="chl-t t${ti}"><h3>${tn}</h3><div>${CHAL.filter(c=>c.tier===ti).map(c=>`<button data-chal="${c.id}" class="${PR.chal[c.id]?'ok':''}${P.chal===c.id?' cur':''}"><b>${PR.chal[c.id]?'✓':CHAL.indexOf(c)+1}</b><span>${esc(c.t)}${chKind(c)?`<small class="k-${chKind(c)[0]}">${chKind(c)[1]}</small>`:''}</span></button>`).join('')}</div></div>`).join('')}</div><div class="mb"><button class="hb" data-chx>Close</button></div>`);}
$('#mc').addEventListener('click',e=>{const b=e.target.closest('[data-chal]');if(b){startChal(b.dataset.chal);return;}if(e.target.closest('[data-chx]'))closeModal();});
function chFmt(t,v){if(t==='bool')return co(v,'bool')?'on':'off';if(t==='num')return fmtN(co(v,'num'));if(t==='trig')return(v|0)+'×';return'"'+String(v??'')+'"';}
function chCases(ch){if(ch.steps)return ch.steps;const ins=ch.ins;let rows;if(ch.cases)rows=ch.cases;else{rows=rg(1<<ins.length).map(m=>Object.fromEntries(ins.map(([nm],j)=>[nm,!!(m>>(ins.length-1-j)&1)])));}
 return rows.map(r=>({set:r,expect:ch.f(r),table:1}));}
function simRun(ms){let t=0;while(t<ms){const d=Math.min(16,ms-t);t+=d;W.now+=d;W.depth=0;bump();try{root.frame(d);}catch(e){}
 if(W.q.length){const due=W.q.filter(q=>q.t<=W.now);if(due.length){W.q=W.q.filter(q=>q.t>W.now);for(const q of due){if(q.dec)q.r.st.p=Math.max(0,(q.r.st.p|0)-1);bump();fire(q.r,q.k);}}}}}
function typesIn(g,seen=new Set()){const out=[];for(const n of g.nodes){out.push(n.type);const cp=P.chips[n.type];if(cp&&!seen.has(n.type)){seen.add(n.type);out.push(...typesIn(cp.g,seen));}}return out;}
function runChal(){const ch=chalById(P.chal);if(!ch)return;if(editing)closeChip();
 const free=['CHIN','CHOUT','NOTE','REGION','SCENE'];const ty=typesIn(G.nodes.some(n=>n.chOut)?{nodes:G.nodes.filter(n=>!n.chOut)}:G).filter(t=>!free.includes(t)&&!P.chips[t]);
 if(ch.maxNodes&&ty.length>ch.maxNodes){chRes={err:'Too many parts: this challenge allows at most '+ch.maxNodes+' node'+(ch.maxNodes>1?'s':'')+' (not counting the test inputs and outputs). You have '+ty.length+'.'};renderChal();return;}
 if(ch.allow){const bad=[...new Set(ty.filter(t=>!ch.allow.includes(t)))];if(bad.length){chRes={err:'This challenge only allows '+ch.allow.map(x=>D[x]?.n||x).join(', ')+'. Remove: '+bad.map(x=>D[x]?.n||x).join(', ')+'.'};renderChal();return;}}
 if(ch.ban){const bad=[...new Set(ty.filter(t=>ch.ban.includes(t)))];if(bad.length){chRes={err:'Not allowed in this challenge: '+bad.map(x=>D[x]?.n||x).join(', ')+'. Build it from basic gates instead.'};renderChal();return;}}
 const wasRun=W.run;W.run=true;resetMachine();
 const fi=nm=>{let f=null;root.each(r=>{if(!f&&r.d.id==='CHIN'&&r.n.p.name===nm)f=r;});return f;},fo=nm=>{let f=null;root.each(r=>{if(!f&&((r.d.id==='CHOUT'&&r.n.p.name===nm)||r.n.chOut===nm))f=r;});return f;};
 const miss=[...ch.ins.filter(([n])=>!fi(n)).map(([n])=>'input '+n),...ch.outs.filter(([n])=>!fo(n)).map(([n])=>'output '+n)];
 if(miss.length){chRes={err:'Missing test '+miss.join(', ')+'. Press Restart to get them back.'};W.run=wasRun;renderChal();return;}
 const tmap=Object.fromEntries([...ch.ins,...ch.outs].map(([n,t])=>[n,t]));const rows=[];let pass=true;
 const clearCounts=()=>root.each(r=>{if(r.d.id==='CHOUT'){r.st.n=0;r.st.ch=0;}});
 simRun(50);clearCounts();
 for(const s of chCases(ch)){
  if(s.set)for(const k in s.set){const r=fi(k);if(r)r.st.v=s.set[k];}bump();
  if(s.pulse)for(const k of[].concat(s.pulse)){const r=fi(k);if(r){r.st.pc=(r.st.pc|0)+1;bump();fire(r,'out');simRun(20);}}
  simRun(s.wait??60);
  if(s.expect){const got={},ok={};for(const k in s.expect){const r=fo(k),t=tmap[k],e=s.expect[k];let g,o;
    if(e&&typeof e==='object'&&e.changes){g=r.st.ch|0;o=g>=e.changes[0]&&g<=e.changes[1];got[k]=g+' changes';}
    else if(t==='trig'){g=r.st.n|0;o=g===e;got[k]=chFmt(t,g);}
    else if(e&&typeof e==='object'&&e.range){g=co(get(r,r.n.chProp||'in'),'num');o=g>=e.range[0]&&g<=e.range[1];got[k]=fmtN(+g.toFixed(3));}
    else{g=get(r,r.n.chProp||'in');o=t==='bool'?co(g,'bool')===!!e:t==='num'?Math.abs(co(g,'num')-e)<1e-6:co(g,'text')===String(e);got[k]=chFmt(t,g);}
    ok[k]=o;if(!o)pass=false;}
   const sn={v:{},n:{}};for(const[nm,t]of ch.ins){const r=fi(nm);if(t==='trig'){sn.v[nm]=!!(s.pulse&&[].concat(s.pulse).includes(nm));sn.n[nm]=r.st.pc|0;}else sn.v[nm]=r.st.v;}
   for(const[nm,t]of ch.outs){const r=fo(nm);if(t==='trig'){sn.n[nm]=r.d.id==='CHOUT'?r.st.n|0:0;sn.v[nm]=sn.n[nm]>0;}else{const g=get(r,r.n.chProp||'in');sn.v[nm]=t==='bool'?co(g,'bool'):t==='num'?(g===undefined?undefined:co(g,'num')):g;}}
   rows.push({s,got,ok,sn});}clearCounts();}
 resetMachine();W.run=wasRun;
 chRes={pass,rows};if(pass&&!PR.chal[ch.id]){PR.chal[ch.id]=1;save();}renderChal();if(pass)toast('Challenge passed! 🎉');scPlayResults(ch);}
// ---- scene playback: the goal demo and the test results
let scTimer=null;
function scStop(){clearTimeout(scTimer);scTimer=null;scPlay=null;const b=$('#chal [data-chg]');if(b)b.textContent='▶ Show me the goal';}
function scRun(ch,frames,gap,endCap,endMark){scStop();if(!frames.length)return;let k=0;
 const step=()=>{if(k>=frames.length){scPlay={id:ch.id,vals:frames[frames.length-1].vals,mark:endMark,cap:endCap};scTimer=setTimeout(scStop,2200);return;}
  const f=frames[k++];scPlay={id:ch.id,vals:f.vals,mark:f.mark,cap:f.cap};scTimer=setTimeout(step,f.gap||gap);};step();
 const b=$('#chal [data-chg]');if(b)b.textContent='■ Stop';}
function scGoal(ch){const cur={},cnt={},outv={},outn={};for(const[nm,t]of ch.ins)cur[nm]=t==='num'?0:t==='text'?'':false;const fr=[];const cs=chCases(ch);const ne=cs.filter(s=>s.expect).length;let ei=0;
 for(const s of cs){const pul=s.pulse?[].concat(s.pulse):[];if(s.set)Object.assign(cur,s.set);for(const p of pul)cnt[p]=(cnt[p]|0)+1;
  for(const[nm,t]of ch.outs)if(t==='trig')outn[nm]=0;
  if(s.expect){ei++;for(const k in s.expect){const e=s.expect[k],t=(ch.outs.find(o=>o[0]===k)||[])[1];if(e&&typeof e==='object'){if(e.range)outv[k]=(e.range[0]+e.range[1])/2;}else if(t==='trig'){outn[k]=e;outv[k]=e>0;}else outv[k]=e;}}
  const v={...cur,...outv};for(const[nm,t]of ch.ins)if(t==='trig')v[nm]=pul.includes(nm);
  fr.push({vals:{v,n:{...cnt,...outn}},mark:'goal',cap:s.expect?`Goal ${ei} of ${ne}`:pul.length?'Press '+pul.join(', '):'Set up',gap:ch.steps?(s.wait>700?1300:900):1100});}
 return fr;}
function scPlayResults(ch){if(!chRes||!chRes.rows)return;let rs=chRes.rows.map((r,i)=>({r,i}));const bad=rs.filter(x=>!Object.values(x.r.ok).every(Boolean));
 if(rs.length>12)rs=bad.length?bad.slice(0,8):rs.slice(0,8);
 const fr=rs.map(({r,i})=>{const good=Object.values(r.ok).every(Boolean);return{vals:r.sn,mark:good?'ok':'bad',cap:`Test ${i+1} of ${chRes.rows.length} ${good?'✓':'✗ '+Object.keys(r.ok).filter(k=>!r.ok[k]).join(', ')+' wrong'}`};});
 scRun(ch,fr,750,chRes.pass?'All tests passed ✓':bad.length+' test'+(bad.length>1?'s':'')+' failed',chRes.pass?'ok':'bad');}
function chExpStr(ch,e){return Object.entries(e).map(([k,v])=>{const t=(ch.outs.find(o=>o[0]===k)||[])[1];return`<b>${esc(k)}</b> ${v&&typeof v==='object'?esc(v.range?v.range[0]+' to '+v.range[1]:v.changes[0]+'–'+v.changes[1]+' changes'):esc(chFmt(t,v))}`;}).join(', ');}
function chStepStr(ch,s){const p=[];if(s.set)p.push(Object.entries(s.set).map(([k,v])=>`<b>${esc(k)}</b> ${esc(chFmt((ch.ins.find(o=>o[0]===k)||[])[1],v))}`).join(', '));if(s.pulse)p.push('press '+[].concat(s.pulse).map(esc).join(', '));if(s.wait&&!s.table)p.push('wait '+(s.wait>=1000?(s.wait/1000)+' s':s.wait+' ms'));return p.join(' · ')||'start';}
function renderChal(){const el=$('#chal');const ch=P&&chalById(P.chal);$('#bChal').classList.toggle('on',!!ch);if(!ch){el.hidden=true;return;}el.hidden=false;
 const idx=CHAL.indexOf(ch),nx=CHAL[idx+1];const cases=chCases(ch).filter(s=>s.expect);
 let tests='';if(chRes&&chRes.err)tests=`<div class="ch-err">${esc(chRes.err)}</div>`;
 const many=cases.length>10;const nbad=chRes&&chRes.rows?chRes.rows.filter(r=>!Object.values(r.ok).every(Boolean)).length:0;
 tests+=`<div class="ch-tests"><div class="ch-th">${ch.steps?'Test steps':'Every case is tested'}${many?` · ${cases.length} cases${chRes&&chRes.rows?` · ${cases.length-nbad} passed`:''}`:''}</div>${cases.map((s,i)=>{const r=chRes&&chRes.rows&&chRes.rows[i];const st=r?(Object.values(r.ok).every(Boolean)?'ok':'bad'):'';if(many&&st!=='bad'&&i>=(nbad?0:6))return'';
  return`<div class="ch-row ${st}"><i>${st==='ok'?'✓':st==='bad'?'✗':i+1}</i><span>${chStepStr(ch,s)} <em>→</em> ${chExpStr(ch,s.expect)}${st==='bad'?`<small>got ${Object.entries(r.got).filter(([k])=>!r.ok[k]).map(([k,v])=>esc(k)+' '+esc(v)).join(', ')}</small>`:''}</span></div>`;}).join('')}${many&&!nbad?`<div class="ch-row more"><i>…</i><span>and ${cases.length-6} more cases${chRes&&chRes.pass?', all passed':''}</span></div>`:''}</div>`;
 const rules=ch.allow?`<div class="ch-rule">Only allowed: ${ch.allow.map(x=>esc(D[x]?.n||x)).join(', ')}</div>`:ch.ban===NOCALC?`<div class="ch-rule">Gates only: build it with AND, OR, NOT, NAND and NOR. Calculating nodes like Math, Compare, Script and XOR are switched off.</div>`:ch.ban?`<div class="ch-rule">Not allowed: ${[...new Set(ch.ban)].map(x=>esc(D[x]?.n||x)).join(', ')}</div>`:'';
 el.innerHTML=`<div class="ch-h"><span class="ch-tier t${ch.tier}">${TIERS[ch.tier]} · ${idx+1}/${CHAL.length}</span>${PR.chal[ch.id]?'<span class="ch-done">✓ Passed</span>':''}<button class="ch-min" data-chm title="Collapse">${el.classList.contains('min')?'▸':'▾'}</button></div>
<h3>${esc(ch.t)}</h3>${chKind(ch)?`<span class="ch-kind k-${chKind(ch)[0]}">${chKind(ch)[1]}</span>`:''}${ch.maxNodes?`<div class="ch-rule">Use at most ${ch.maxNodes} node${ch.maxNodes>1?'s':''}.</div>`:''}<div class="ch-body"><p class="ch-goal">${esc(ch.goal)}</p>${rules}
<div class="ch-show"><button class="hb on" data-chg>${scPlay&&scPlay.id===ch.id?'■ Stop':'▶ Show me the goal'}</button><span>Watch the scene on the board act it out.</span></div>
<details class="ch-how"><summary>How it works</summary><p>${esc(ch.how)}</p></details><details class="ch-hint"><summary>Hint</summary><p>${esc(ch.hint)}</p></details>
${chRes&&chRes.pass?'<div class="ch-pass">All tests passed! Nicely done.</div>':''}${tests}
<div class="ch-btns"><button class="hb on" data-chk>Check my circuit</button>${chRes&&chRes.pass&&nx?`<button class="hb on" data-chn>Next: ${esc(nx.t)} →</button>`:''}<button class="hb" data-chl>All challenges</button><button class="hb" data-chr>Restart</button><button class="hb" data-chq>Leave</button></div></div>`;}
$('#chal').addEventListener('click',e=>{const t=e.target.closest('button');if(!t)return;const ch=chalById(P.chal);
 if(t.matches('[data-chg]')){if(scPlay||scTimer)scStop();else if(ch){scRun(ch,scGoal(ch),1000,'That is the goal. Now build it!','goal');}return;}
 if(t.matches('[data-chk]'))runChal();else if(t.matches('[data-chl]'))chList();else if(t.matches('[data-chn]')){const nx=CHAL[CHAL.indexOf(ch)+1];if(nx)startChal(nx.id);}
 else if(t.matches('[data-chr]')){if(ch){scStop();chRes=null;pushUndo();loadProject(chBuild(ch));renderChal();setTimeout(fit,30);}}
 else if(t.matches('[data-chq]')){scStop();chStash();pushUndo();loadProject(EX.hello.make());chRes=null;renderChal();setTimeout(fit,30);}
 else if(t.matches('[data-chm]')){$('#chal').classList.toggle('min');renderChal();}});
$('#chal').addEventListener('pointerdown',e=>e.stopPropagation());
$('#bChal').onclick=()=>chList();

/* ======================= v6.6: CHALLENGE SCENES ======================= */
// Every challenge is set in an illustrated place (a vault, a railway, a launch pad...). The scene sits on the board,
// shows the test inputs and outputs as real things (keys, sensors, sirens, rockets), reacts live to your circuit,
// can be clicked to work the inputs, and plays back the goal and the test results.
const SCX={};
const scTag=(t,y=46)=>`<g class="sc-tag" transform="translate(0 ${y})"><rect x="${-Math.max(18,t.length*3.6+8)}" y="-9" width="${Math.max(36,t.length*7.2+16)}" height="18" rx="9"/><text y="4">${esc(t)}</text></g>`;
const scB=(n,y=-30,x=28)=>`<g transform="translate(${x} ${y})"><circle r="11" fill="#ff4d3f" stroke="#fff" stroke-width="2"/><text y="4" class="sc-n">${n|0}</text></g>`;
const glow=(r,c,y=0)=>`<circle cy="${y}" r="${r}" fill="${c}" opacity=".18"/><circle cy="${y}" r="${r*.62}" fill="${c}" opacity=".28"/>`;
const scTx=(s,n)=>{s=String(s??'');return s.length>n?s.slice(0,n-1)+'…':s;};
// ---- inputs
Object.assign(SCX,{
 switch:v=>`<rect x="-16" y="-25" width="32" height="50" rx="5" fill="#ece6d8" stroke="#9b9384" stroke-width="1.5"/><rect x="-7" y="-15" width="14" height="30" rx="3" fill="#bdb4a2"/><rect x="-6" y="${v?-14:1}" width="12" height="13" rx="2" fill="${v?'#44c479':'#6f6a60'}"/>`,
 key:v=>`<circle r="20" fill="#b9bec6" stroke="#6d737c" stroke-width="2"/><circle r="13" fill="#9aa0a9"/><g transform="rotate(${v?90:0})"><rect x="-2.5" y="-6" width="5" height="12" fill="#1a1d22"/><rect x="-3" y="-38" width="6" height="30" rx="2" fill="#e2b740"/><circle cy="-40" r="9" fill="#f3c84a" stroke="#a37d1c" stroke-width="2"/><circle cy="-40" r="3" fill="#b9bec6"/></g><circle cx="17" cy="17" r="5" fill="${v?'#44c479':'#ff4d3f'}" stroke="#222"/>`,
 lever:v=>`<rect x="-24" y="8" width="48" height="16" rx="4" fill="#3d444d" stroke="#1b1f24" stroke-width="2"/><g transform="translate(0 12) rotate(${v?35:-35})"><rect x="-3" y="-40" width="6" height="40" rx="3" fill="#c6ccd4"/><circle cy="-42" r="9" fill="${v?'#44c479':'#ff4d3f'}" stroke="#1b1f24" stroke-width="2"/></g>`,
 button:(v,o)=>`<rect x="-24" y="2" width="48" height="16" rx="5" fill="#2e3338"/><rect x="-17" y="${v?-4:-12}" width="34" height="${v?10:18}" fill="${o.col||'#ff4d3f'}" opacity=".75"/><ellipse cy="${v?-4:-12}" rx="17" ry="7" fill="${o.col||'#ff4d3f'}" stroke="#0006"/>`,
 push:(v,o)=>`${v?glow(34,o.col||'#ff4d3f',-6):''}<ellipse cy="12" rx="28" ry="10" fill="#1c2026"/><rect x="-28" y="2" width="56" height="10" fill="#2a3038"/><ellipse cy="2" rx="28" ry="10" fill="#3a424c"/><rect x="-19" y="${v?-6:-14}" width="38" height="${v?8:16}" fill="${o.col||'#ff4d3f'}" opacity=".8"/><ellipse cy="${v?-6:-14}" rx="19" ry="7" fill="${o.col||'#ff4d3f'}" stroke="#0005"/><ellipse cx="-6" cy="${v?-8:-16}" rx="7" ry="2.5" fill="#fff" opacity=".45"/>`,
 reset:v=>`<circle r="17" fill="#2a3038" stroke="#0008" stroke-width="2"/><circle r="12" cy="${v?1:-2}" fill="${v?'#d9dde3':'#9aa3ad'}"/><path d="M-5 -4a6 6 0 1 0 6 -2" fill="none" stroke="#2a3038" stroke-width="2.5"/><path d="M1 -9l3 3-4 2z" fill="#2a3038"/>`,
 motion:v=>`<path d="M-14 -34a14 14 0 0 1 28 0z" fill="#e8e8ea" stroke="#8a8f96" stroke-width="1.5"/><rect x="-16" y="-36" width="32" height="4" fill="#8a8f96"/>${v?'<path d="M-20 -20q20 14 40 0M-28 -12q28 20 56 0" fill="none" stroke="#ff6a6a" stroke-width="2.5" class="sc-blink"/>':''}<g opacity="${v?1:.18}" transform="translate(0 6)"><circle cy="-6" r="7" fill="#2b3340"/><path d="M-11 30v-18q0-10 11-10t11 10v18z" fill="#2b3340"/></g>`,
 doorsens:v=>`<rect x="-21" y="-36" width="42" height="72" fill="#3b2a1e"/>${v?'<rect x="-17" y="-32" width="34" height="68" fill="#ffe9a8"/><path d="M-17 -32l20 -6v80l-20 -6z" fill="#b07a4a" stroke="#6e4a2a"/><circle cx="-2" cy="2" r="2.5" fill="#e2b740"/>':'<rect x="-17" y="-32" width="34" height="68" fill="#b07a4a" stroke="#6e4a2a"/><circle cx="10" cy="2" r="3" fill="#e2b740"/>'}<rect x="-24" y="-40" width="10" height="7" rx="2" fill="${v?'#ff4d3f':'#44c479'}"/>`,
 window:v=>`<rect x="-26" y="-26" width="52" height="46" fill="#3b2a1e"/><rect x="-22" y="-22" width="44" height="38" fill="#9bd0ff"/>${v?'<path d="M-22 -22l18 -6v50l-18 -6z" fill="#c9e7ff" stroke="#3b2a1e" stroke-width="2"/><text x="10" y="4" class="sc-big" fill="#ff4d3f">!</text>':'<path d="M0 -22v38M-22 -3h44" stroke="#3b2a1e" stroke-width="3"/>'}`,
 smoke:v=>`<ellipse cy="-34" rx="18" ry="5" fill="#f1f1f1" stroke="#999"/><circle cy="-30" r="3" fill="${v?'#ff4d3f':'#44c479'}"/>${v?'<g fill="#8d939b" opacity=".85" class="sc-float"><circle cx="-10" cy="6" r="12"/><circle cx="6" cy="0" r="14"/><circle cx="16" cy="12" r="10"/><circle cx="-2" cy="16" r="11"/></g>':''}`,
 heat:v=>v?`${glow(30,'#ff7a1a')}<path d="M0 -30c12 14 18 22 18 34a18 18 0 0 1-36 0c0-8 6-14 8-22c4 8 6 10 10 12c0-8-2-16 0-24z" fill="#ff7a1a"/><path d="M0 -4c6 6 8 10 8 14a8 8 0 0 1-16 0c0-4 4-8 8-14z" fill="#ffd84a"/>`:`<path d="M0 -30c12 14 18 22 18 34a18 18 0 0 1-36 0c0-8 6-14 8-22c4 8 6 10 10 12c0-8-2-16 0-24z" fill="#3a4450" opacity=".6"/>`,
 dark:v=>v?`<circle r="26" fill="#121a3a"/><circle r="15" fill="#f3efd6"/><circle cx="7" cy="-5" r="13" fill="#121a3a"/><circle cx="-16" cy="-14" r="1.5" fill="#fff"/><circle cx="14" cy="14" r="1.5" fill="#fff"/>`:`<circle r="26" fill="#8fd0ff"/><g stroke="#ffc531" stroke-width="3" stroke-linecap="round"><path d="M0 -22v6M0 16v6M-22 0h6M16 0h6M-15 -15l4 4M11 11l4 4M15 -15l-4 4M-11 11l-4 4"/></g><circle r="10" fill="#ffd84a"/>`,
 belt:v=>`<path d="M-18 30v-46q0-12 12-12h8q10 0 10 12v46z" fill="#4a3a60"/><rect x="-22" y="20" width="44" height="14" rx="4" fill="#3a2c4c"/>${v?'<path d="M10 -18L-14 24" stroke="#e0c040" stroke-width="6"/><rect x="-18" y="18" width="12" height="9" rx="2" fill="#c9ccd2"/>':'<path d="M12 -18l4 34" stroke="#8a8f96" stroke-width="6"/><rect x="10" y="14" width="12" height="9" rx="2" fill="#c9ccd2"/>'}`,
 engine:v=>`<rect x="-24" y="-14" width="48" height="30" rx="5" fill="${v?'#2c4a2e':'#2a2f36'}" stroke="#0007" stroke-width="2"/><rect x="-16" y="-24" width="8" height="10" fill="#555c66"/><rect x="-2" y="-24" width="8" height="10" fill="#555c66"/><rect x="12" y="-22" width="6" height="8" fill="#555c66"/><text y="6" class="sc-sm" fill="${v?'#8fe35a':'#6b7380'}">${v?'RUNNING':'OFF'}</text>`,
 wheel:v=>`<g class="${v?'sc-spin':''}"><circle r="24" fill="#1d2126"/><circle r="13" fill="#a7afb9"/><path d="M0 -13v26M-13 0h26M-9 -9l18 18M9 -9l-18 18" stroke="#5c646e" stroke-width="2.5"/></g>${v?'<path d="M-40 -6h-10M-40 4h-14M-40 14h-8" stroke="#9fd8ff" stroke-width="3" stroke-linecap="round"/>':''}`,
 obstacle:v=>`<g opacity="${v?1:.18}"><path d="M-6 -30h12l12 50h-36z" fill="#ff7a1a"/><path d="M-9 -16h18l3 10h-24z" fill="#fff"/><rect x="-24" y="20" width="48" height="8" rx="2" fill="#333"/></g>${v?'':'<text y="2" class="sc-sm" fill="#fff8">clear</text>'}`,
 voter:v=>`<circle cy="-20" r="9" fill="#f0c9a0"/><path d="M-13 28v-24q0-10 13-10t13 10v24z" fill="${v?'#3d9bff':'#7b6aa8'}"/>${v?'<path d="M11 0l12 -26" stroke="#f0c9a0" stroke-width="5" stroke-linecap="round"/><circle cx="25" cy="-34" r="9" fill="#44c479"/><path d="M21 -34l3 3 5-6" stroke="#fff" stroke-width="2.5" fill="none"/>':'<circle cx="24" cy="-24" r="9" fill="#ff4d3f"/><path d="M20 -28l8 8M28 -28l-8 8" stroke="#fff" stroke-width="2.5"/>'}`,
 bit:v=>`<rect x="-19" y="-19" width="38" height="38" rx="7" fill="${v?'#44c479':'#26303a'}" stroke="${v?'#a5f0c2':'#4a5866'}" stroke-width="2"/><text y="8" class="sc-big" fill="${v?'#06240f':'#7d8a96'}">${v?1:0}</text>`,
 card:v=>`<rect x="-17" y="-24" width="34" height="48" rx="5" fill="#fbf7ee" stroke="#8a8172" stroke-width="1.5"/><text y="9" class="sc-big" fill="${v?'#e0a400':'#d8314a'}">${v?'★':'♥'}</text>`,
 walkbtn:v=>`<rect x="-4" y="-6" width="8" height="40" fill="#5a636e"/><rect x="-16" y="-34" width="32" height="34" rx="5" fill="#ffd400" stroke="#0006"/><circle cy="-17" r="9" fill="${v?'#fff':'#3a3f45'}"/>${v?'<text y="-36" class="sc-sm" fill="#fff">WAIT</text>':''}`,
 armed:v=>`<rect x="-22" y="-28" width="44" height="54" rx="6" fill="#e6e8eb" stroke="#8a8f96"/><rect x="-16" y="-22" width="32" height="12" rx="2" fill="#11161b"/><text y="-13" class="sc-xs" fill="${v?'#ff4d3f':'#44c479'}">${v?'ARMED':'OFF'}</text><g fill="#b5bcc5">${[0,1,2].map(r=>[0,1,2].map(c=>`<rect x="${-14+c*10}" y="${-4+r*9}" width="8" height="7" rx="1.5"/>`).join('')).join('')}</g>`,
 weight:v=>`<g opacity="${v?1:.2}"><path d="M-8 -22a8 8 0 0 1 16 0" fill="none" stroke="#2a2f36" stroke-width="5"/><path d="M-16 -16h32l6 34h-44z" fill="#2a2f36"/><text y="8" class="sc-xs" fill="#ffd84a">50 kg</text></g>`,
 // numbers
 dial:v=>{const a=((+v||0)%100)/100*270-135;return`<circle r="24" fill="#2a3038" stroke="#0008" stroke-width="2"/><circle r="17" fill="#3c4550"/><path d="M0 0L0 -16" stroke="#ffd84a" stroke-width="4" stroke-linecap="round" transform="rotate(${a.toFixed(0)})"/><rect x="-22" y="-50" width="44" height="18" rx="4" fill="#0d1317"/><text y="-37" class="sc-sm" fill="#8fe35a">${esc(fmtN(+v||0))}</text>`;},
 thermo:v=>{const h=clamp(((+v||0)+10)/70,0,1)*44;return`<rect x="-7" y="-34" width="14" height="52" rx="7" fill="#eef2f6" stroke="#8a8f96"/><circle cy="22" r="10" fill="#ff4d3f"/><rect x="-3" y="${(16-h).toFixed(1)}" width="6" height="${h.toFixed(1)}" fill="#ff4d3f"/><rect x="11" y="-20" width="40" height="18" rx="4" fill="#0d1317"/><text x="31" y="-7" class="sc-sm" fill="#ff8a7a">${esc(fmtN(+v||0))}°</text>`;},
 slider:v=>{const p=clamp((+v||0)/100,0,1);return`<rect x="-34" y="-4" width="68" height="8" rx="4" fill="#20262c"/><rect x="-34" y="-4" width="${(68*p).toFixed(1)}" height="8" rx="4" fill="#3d9bff"/><rect x="${(-34+68*p-6).toFixed(1)}" y="-14" width="12" height="28" rx="3" fill="#e6e8eb" stroke="#0006"/><rect x="-18" y="-36" width="36" height="17" rx="4" fill="#0d1317"/><text y="-23" class="sc-sm" fill="#fff">${esc(fmtN(+v||0))}</text>`;},
 digit:v=>`<rect x="-24" y="-26" width="48" height="52" rx="6" fill="#fbf7ee" stroke="#8a8172" stroke-width="1.5"/><text y="9" class="sc-big" fill="#23303a">${esc(scTx(fmtN(+v||0),4))}</text>`,
 fuel:v=>`<path d="M-18 -26h22l14 10v40h-36z" fill="#d8314a" stroke="#0006"/><rect x="-10" y="-34" width="10" height="8" fill="#999"/><rect x="-12" y="-8" width="24" height="18" rx="3" fill="#fff"/><text y="5" class="sc-xs" fill="#222">${esc(fmtN(+v||0))} L</text>`,
 paper:v=>`<path d="M-20 -28h30l10 10v46h-40z" fill="#fff" stroke="#8a8172"/><path d="M-14 -16h20M-14 -9h24M-14 -2h18" stroke="#c9c2b2" stroke-width="2"/><text y="20" class="sc-big" fill="#d8314a">${esc(scTx(fmtN(+v||0),3))}</text>`,
 dice:v=>{const n=Math.round(+v||0);const P={1:[[0,0]],2:[[-9,-9],[9,9]],3:[[-9,-9],[0,0],[9,9]],4:[[-9,-9],[9,-9],[-9,9],[9,9]],5:[[-9,-9],[9,-9],[0,0],[-9,9],[9,9]],6:[[-9,-10],[9,-10],[-9,0],[9,0],[-9,10],[9,10]]}[n];
  return`<rect x="-22" y="-22" width="44" height="44" rx="8" fill="#fbf7ee" stroke="#8a8172" stroke-width="2"/>${P?P.map(([x,y])=>`<circle cx="${x}" cy="${y}" r="4" fill="#23303a"/>`).join(''):`<text y="8" class="sc-big" fill="#23303a">${esc(scTx(fmtN(n),3))}</text>`}`;},
 // text
 bubble:v=>`<path d="M-50 -26h100a8 8 0 0 1 8 8v22a8 8 0 0 1-8 8h-70l-12 12v-12h-18a8 8 0 0 1-8-8v-22a8 8 0 0 1 8-8z" fill="#fff" stroke="#8a8f96"/><text y="-4" class="sc-sm" fill="#23303a">${esc(scTx(v,16))||'…'}</text>`,
 pass:v=>`<rect x="-52" y="-16" width="104" height="30" rx="6" fill="#fff" stroke="#8a8f96"/><path d="M-44 -2v-4a5 5 0 0 1 10 0v4" fill="none" stroke="#5a636e" stroke-width="2"/><rect x="-46" y="-2" width="14" height="10" rx="2" fill="#5a636e"/><text x="4" y="5" class="sc-sm" fill="#23303a">${esc(scTx(v,11))||'—'}</text>`,
 note:v=>`<rect x="-46" y="-26" width="92" height="52" rx="4" fill="#fff8e6" stroke="#8a8172"/><path d="M-46 -26l46 26 46-26" fill="none" stroke="#d8c9a8" stroke-width="2"/><text y="16" class="sc-xs" fill="#23303a">${esc(scTx(v,18))||'(empty)'}</text>`,
 // pulses
 tick:(v,o)=>`<path d="M-18 26l10-54h16l10 54z" fill="#8a5a33" stroke="#4a2f1a" stroke-width="2"/><g transform="translate(0 18) rotate(${(o.n|0)%2?24:-24})"><rect x="-1.5" y="-44" width="3" height="44" fill="#e2b740"/><circle cy="-30" r="5" fill="#e2b740"/></g>${v?glow(12,'#ffd84a',18):''}`,
 parcel:v=>`<g transform="translate(${v?0:-8} 0)"><rect x="-22" y="-16" width="44" height="32" fill="#c9915a" stroke="#7a5430" stroke-width="2"/><path d="M-6 -16v32M6 -16v32" stroke="#e8c08a" stroke-width="3"/></g><path d="M-36 20h72" stroke="#2a2f36" stroke-width="6"/>${v?'<path d="M-36 -10h-8M-36 0h-12" stroke="#fff" stroke-width="3"/>':''}`,
 ball:v=>`<g transform="translate(0 ${v?-14:0})"><circle r="17" fill="#fff" stroke="#222" stroke-width="2"/><path d="M0 -6l6 4-2 7h-8l-2-7z" fill="#222"/><path d="M0 -6v-11M6 -2l10-3M4 5l6 9M-4 5l-6 9M-6 -2l-10-3" stroke="#222" stroke-width="1.5"/></g>${v?'<path d="M-22 18q22 8 44 0" stroke="#fff8" stroke-width="2" fill="none"/>':''}`,
 flag:v=>`<g transform="rotate(${v?-12:8})"><rect x="-12" y="-26" width="24" height="34" rx="3" fill="#ffd400" stroke="#0005"/></g><path d="M-6 14l-4 20h10" fill="#f0c9a0"/>`,
});
// ---- outputs
Object.assign(SCX,{
 bulb:(v,o)=>{const c=o.col||'#ffd84a';return`${v?glow(40,c,-8):''}<circle cy="-8" r="17" fill="${v?c:'#3a4450'}" stroke="${v?'#fff8':'#5c6773'}" stroke-width="2"/>${v?'<circle cx="-6" cy="-14" r="5" fill="#fff" opacity=".6"/>':''}<rect x="-8" y="8" width="16" height="12" rx="2" fill="#9aa3ad"/><rect x="-6" y="20" width="12" height="4" rx="2" fill="#6d737c"/>`;},
 spot:(v,o)=>{const c=o.col||'#ffe9a8';return`${v?`<path d="M-8 -6L-46 70h92L8 -6z" fill="${c}" opacity=".35"/>`:''}<rect x="-14" y="-28" width="28" height="22" rx="4" fill="#2a2f36" transform="rotate(0)"/><ellipse cy="-6" rx="11" ry="4" fill="${v?c:'#444'}"/><path d="M-20 -34h40" stroke="#555" stroke-width="4"/>`;},
 streetlamp:(v,o)=>`${v?'<path d="M-6 -24L-40 50h80L6 -24z" fill="#ffe9a8" opacity=".3"/>':''}<rect x="-3" y="-32" width="6" height="84" fill="#3a3f45"/><path d="M-20 -34h40l-6 10h-28z" fill="#2a2f36"/><ellipse cy="-24" rx="12" ry="4" fill="${v?'#ffe9a8':'#555'}"/>${v?glow(16,'#ffe9a8',-24):''}`,
 vault:v=>v?`<circle r="36" fill="#14181c" stroke="#5c6670" stroke-width="5"/><rect x="-18" y="2" width="12" height="7" fill="#ffc531"/><rect x="-6" y="2" width="12" height="7" fill="#ffc531"/><rect x="6" y="2" width="12" height="7" fill="#ffc531"/><rect x="-12" y="-6" width="12" height="7" fill="#ffd84a"/><rect x="0" y="-6" width="12" height="7" fill="#ffd84a"/>${glow(26,'#ffd84a')}<ellipse cx="44" rx="8" ry="36" fill="#8d97a2" stroke="#4d5660" stroke-width="3"/>`
  :`<circle r="36" fill="#8d97a2" stroke="#4d5660" stroke-width="5"/><circle r="26" fill="none" stroke="#6d7782" stroke-width="2"/><g stroke="#3a424c" stroke-width="5" stroke-linecap="round"><path d="M0 -14v28M-14 0h28M-10 -10l20 20M10 -10l-20 20"/></g><circle r="6" fill="#3a424c"/>`,
 chime:v=>`${v?'<path d="M-30 -22q-8 14 0 28M30 -22q8 14 0 28M-38 -30q-12 22 0 44M38 -30q12 22 0 44" fill="none" stroke="#ffd84a" stroke-width="2.5" class="sc-blink"/>':''}<g class="${v?'sc-ring':''}"><path d="M-20 12q0-30 20-32q20 2 20 32z" fill="${v?'#ffc531':'#a88a3a'}" stroke="#7a5f1a" stroke-width="2"/><rect x="-24" y="10" width="48" height="6" rx="3" fill="#7a5f1a"/><circle cy="20" r="5" fill="#7a5f1a"/></g>`,
 siren:(v,o)=>{const c=o.col||'#ff4d3f';return`${v?`<g class="sc-spin" opacity=".55"><path d="M0 -10L-60 -40v24zM0 -10L60 20v-24z" fill="${c}"/></g>${glow(30,c,-10)}`:''}<rect x="-20" y="6" width="40" height="12" rx="3" fill="#2a2f36"/><path d="M-16 8v-14a16 16 0 0 1 32 0v14z" fill="${v?c:'#5a2a2a'}" stroke="#0006"/>${v?'<ellipse cx="-5" cy="-10" rx="4" ry="7" fill="#fff" opacity=".5"/>':''}`;},
 signal:(v,o)=>{const c=o.col||'#44c479';return`<rect x="-16" y="-18" width="32" height="36" rx="8" fill="#16191d" stroke="#3a3f45" stroke-width="2"/>${v?glow(22,c):''}<circle r="10" fill="${v?c:'#2a2f36'}"/><path d="M-16 -18h32l-4 -6h-24z" fill="#16191d"/>`;},
 motor:v=>`<rect x="-30" y="-4" width="24" height="30" rx="3" fill="#3d5a7a" stroke="#0006"/><g transform="translate(12 0)"><g class="${v?'sc-spin':''}"><circle r="18" fill="none" stroke="#9aa3ad" stroke-width="9" stroke-dasharray="6 5"/><circle r="13" fill="#9aa3ad"/><circle r="4" fill="#3a3f45"/></g></g><circle cx="-18" cy="6" r="4" fill="${v?'#44c479':'#3a3f45'}"/>`,
 fan:v=>`<circle r="28" fill="#1d2126" stroke="#5c646e" stroke-width="3"/><g class="${v?'sc-spin sc-fast':''}" fill="#9fd8ff">${[0,120,240].map(a=>`<ellipse cx="0" cy="-13" rx="7" ry="13" transform="rotate(${a})"/>`).join('')}</g><circle r="5" fill="#5c646e"/>${v?'<path d="M34 -10h12M34 0h16M34 10h12" stroke="#9fd8ff" stroke-width="2.5" stroke-linecap="round" class="sc-blink"/>':''}`,
 heater:v=>`${v?'<path d="M-16 -38q-6 -6 0-12M0 -38q-6 -6 0-12M16 -38q-6 -6 0-12" fill="none" stroke="#ff7a1a" stroke-width="2.5" class="sc-float"/>':''}${[-24,-12,0,12].map(x=>`<rect x="${x}" y="-28" width="10" height="52" rx="4" fill="${v?'#ff5a2a':'#c9ccd2'}" stroke="#0004"/>`).join('')}${v?glow(26,'#ff5a2a'):''}<rect x="-28" y="22" width="52" height="5" fill="#6d737c"/>`,
 door:v=>`<rect x="-30" y="-38" width="60" height="76" fill="#2a2f36"/><rect x="-26" y="-34" width="52" height="72" fill="#ffe9a8"/><g transform="translate(${v?-24:0} 0)"><rect x="-26" y="-34" width="26" height="72" fill="#7fb8d8" stroke="#3a5f78" stroke-width="2"/></g><g transform="translate(${v?24:0} 0)"><rect x="0" y="-34" width="26" height="72" fill="#7fb8d8" stroke="#3a5f78" stroke-width="2"/></g>`,
 hatch:v=>`<circle r="32" fill="#4d5660" stroke="#2a3038" stroke-width="4"/>${v?'<circle r="25" fill="#05070a"/><circle r="1.5" cx="-8" cy="-6" fill="#fff"/><circle r="1" cx="10" cy="8" fill="#fff"/><ellipse cx="34" rx="7" ry="25" fill="#8d97a2" stroke="#4d5660" stroke-width="3"/>':'<circle r="25" fill="#8d97a2"/><circle r="9" fill="#9fd8ff" stroke="#4d5660" stroke-width="3"/><path d="M-25 0h-6M25 0h6M0 -25v-6M0 25v6" stroke="#ffd400" stroke-width="4"/>'}`,
 check:v=>`<rect x="-28" y="-24" width="56" height="48" rx="8" fill="${v?'#1d4d2e':'#3a1d22'}" stroke="${v?'#44c479':'#7a3a44'}" stroke-width="3"/>${v?glow(30,'#44c479')+'<path d="M-12 0l8 9 16-18" fill="none" stroke="#8fe35a" stroke-width="6" stroke-linecap="round" stroke-linejoin="round"/>':'<path d="M-9 -9l18 18M9 -9l-18 18" stroke="#b5525e" stroke-width="5" stroke-linecap="round"/>'}`,
 star:v=>`<path d="M-12 -40l10 22M12 -40l-10 22" stroke="${v?'#3d9bff':'#555'}" stroke-width="7"/><circle cy="0" r="20" fill="${v?'#ffc531':'#5a5f66'}" stroke="${v?'#b8860b':'#3a3f45'}" stroke-width="3"/>${v?glow(30,'#ffd84a'):''}<text y="7" class="sc-big" fill="${v?'#fff':'#888'}">★</text>`,
 beep:v=>`<path d="M-22 -10h10l14 -14v48l-14 -14h-10z" fill="#3a3f45" stroke="#0006"/>${v?'<path d="M8 -10q8 10 0 20M16 -18q14 18 0 36M24 -26q20 26 0 52" fill="none" stroke="#ffd84a" stroke-width="3" class="sc-blink"/>':''}`,
 stop:v=>`${v?glow(36,'#ff4d3f'):''}<path d="M-11 -27h22l16 16v22l-16 16h-22l-16-16v-22z" fill="${v?'#ff2d2d':'#5a2a2a'}" stroke="#fff" stroke-width="2.5"/><text y="5" class="sc-sm" fill="${v?'#fff':'#a77'}">STOP</text>`,
 padlock:v=>`<path d="M-12 -4v-12a12 12 0 0 1 24 0v${v?-8:12}" fill="none" stroke="#9aa3ad" stroke-width="6" transform="${v?'translate(0 -8)':''}"/><rect x="-20" y="-6" width="40" height="34" rx="6" fill="${v?'#44c479':'#d8a520'}" stroke="#0006"/><circle cy="8" r="4" fill="#0007"/><rect x="-1.5" y="10" width="3" height="8" fill="#0007"/>`,
 shield:v=>`${v?glow(36,'#3d9bff'):''}<path d="M0 -30l24 8v16q0 22-24 34q-24-12-24-34v-16z" fill="${v?'#3d9bff':'#3a4450'}" stroke="${v?'#bfe0ff':'#5c6773'}" stroke-width="3"/><path d="M-9 0l6 7 12-14" fill="none" stroke="${v?'#fff':'#5c6773'}" stroke-width="4" stroke-linecap="round"/>`,
 led:(v,o)=>{const c=o.col||'#ff4d3f';return`${v?glow(22,c,-6):''}<path d="M-9 4v-12a9 9 0 0 1 18 0v12z" fill="${v?c:'#3a2226'}" stroke="${v?'#fff8':'#0006'}" stroke-width="1.5"/><rect x="-11" y="4" width="22" height="4" fill="${v?c:'#3a2226'}"/><path d="M-4 8v16M4 8v12" stroke="#9aa3ad" stroke-width="2"/>`;},
 rocket:v=>`<g transform="translate(0 ${v?-26:0})">${v?'<path d="M-9 26q9 34 18 0z" fill="#ff7a1a" class="sc-blink"/><path d="M-5 26q5 20 10 0z" fill="#ffd84a"/>':''}<path d="M0 -40q14 16 12 52h-24q-2-36 12-52z" fill="#eef2f6" stroke="#8a8f96" stroke-width="1.5"/><circle cy="-12" r="5" fill="#3d9bff" stroke="#8a8f96"/><path d="M-12 6l-10 20h10zM12 6l10 20h-10z" fill="#d8314a"/></g>`,
 stamp:v=>`<rect x="-40" y="-18" width="80" height="36" rx="5" fill="none" stroke="${v?'#ff2d2d':'#44c479'}" stroke-width="4" transform="rotate(-8)"/><text y="7" class="sc-big" fill="${v?'#ff2d2d':'#44c479'}" transform="rotate(-8)">${v?'SPAM':'OK'}</text>`,
 // numbers out
 seg:(v,o)=>`<rect x="-54" y="-24" width="108" height="48" rx="6" fill="#120707" stroke="#3a1a1a" stroke-width="3"/><text y="11" class="sc-seg" fill="${o.col||'#ff3b2f'}">${esc(scTx(v===undefined||v===''?'----':typeof v==='number'?fmtN(v):v,6))}</text>`,
 screen:v=>`<rect x="-56" y="-22" width="112" height="44" rx="5" fill="#9fb48a" stroke="#3a4a30" stroke-width="3"/><text y="8" class="sc-lcd" fill="#1d2a14">${esc(scTx(v===undefined||v===''?'—':typeof v==='number'?fmtN(+v.toFixed(3)):v,9))}</text>`,
 monitor:v=>{const s=String(v??'');return`<rect x="-72" y="-44" width="144" height="80" rx="6" fill="#1a1f24" stroke="#3a3f45" stroke-width="3"/><rect x="-64" y="-36" width="128" height="62" fill="#0a1a12"/><text y="-12" class="sc-term" fill="#8fe35a">${esc(scTx(s.slice(0,19),19))||'_'}</text><text y="6" class="sc-term" fill="#8fe35a">${esc(scTx(s.slice(19),19))}</text><rect x="-14" y="36" width="28" height="10" fill="#3a3f45"/><rect x="-30" y="46" width="60" height="5" rx="2" fill="#3a3f45"/>`;},
 gauge:(v,o)=>{const mx=o.max||100,p=clamp((+v||0)/mx,0,1),a=-90+p*180;return`<path d="M-36 10a36 36 0 0 1 72 0z" fill="#f4f1e8" stroke="#3a3f45" stroke-width="3"/><path d="M-30 10a30 30 0 0 1 12-24" stroke="#ff4d3f" stroke-width="5" fill="none"/><path d="M0 10L0 -26" stroke="#222" stroke-width="3" stroke-linecap="round" transform="rotate(${a.toFixed(0)} 0 10)"/><circle cy="10" r="4" fill="#222"/><rect x="-20" y="15" width="40" height="17" rx="4" fill="#0d1317"/><text y="28" class="sc-sm" fill="#fff">${esc(fmtN(+(+v||0).toFixed(1)))}</text>`;},
 meter:v=>{const n=Math.round(clamp((+v||0)/100,0,1)*8);return`<rect x="-30" y="-36" width="60" height="70" rx="5" fill="#15181c"/>${[0,1,2,3,4,5,6,7].map(i=>`<rect x="-20" y="${26-i*8}" width="40" height="6" rx="1.5" fill="${i<n?(i>5?'#ff4d3f':i>3?'#ffd84a':'#44c479'):'#2a2f36'}"/>`).join('')}<text y="48" class="sc-sm" fill="#fff">${esc(fmtN(+v||0))}</text>`;},
 traffic:v=>{const s=Math.round(+v||0),r=s===0||s===1,a=s===1||s===3,g=s===2;return`<rect x="-3" y="44" width="6" height="16" fill="#3a3f45"/><rect x="-16" y="-44" width="32" height="88" rx="8" fill="#16191d" stroke="#3a3f45" stroke-width="2"/><circle cy="-26" r="10" fill="${r?'#ff3b2f':'#3a1614'}"/><circle cy="0" r="10" fill="${a?'#ffb000':'#3a2a0c'}"/><circle cy="26" r="10" fill="${g?'#3ddc6a':'#0f2a18'}"/>`;},
 // pulses out
 bellr:(v,o)=>SCX.chime(v)+scB(o.n),
 truck:(v,o)=>`<g transform="translate(${v?10:0} 0)"><rect x="-34" y="-20" width="44" height="30" rx="3" fill="#3d9bff"/><path d="M10 -10h14l10 12v8h-24z" fill="#2a7ad8"/><circle cx="-22" cy="12" r="7" fill="#1d2126"/><circle cx="20" cy="12" r="7" fill="#1d2126"/></g>${scB(o.n,-30,30)}`,
 van:(v,o)=>`<g transform="translate(${v?10:0} 0)"><path d="M-30 -14h40l14 12v14h-54z" fill="#ff9431"/><rect x="12" y="-10" width="9" height="8" fill="#bfe0ff"/><circle cx="-18" cy="12" r="7" fill="#1d2126"/><circle cx="14" cy="12" r="7" fill="#1d2126"/></g>${scB(o.n,-30,30)}`,
 confetti:(v,o)=>`<path d="M-26 20l30 -30 10 10 -30 30z" fill="#a46bff" stroke="#0006"/>${v?['#ff4d3f','#ffd84a','#44c479','#3d9bff','#ff6fb5'].map((c,i)=>`<rect x="${4+i*7}" y="${-30-i%3*8}" width="5" height="5" fill="${c}" transform="rotate(${i*30})"/>`).join('')+glow(22,'#ffd84a',-14):''}${scB(o.n,-28,26)}`,
 spark:(v,o)=>`${v?glow(30,'#ffd84a'):''}<path d="M4 -30l-18 32h12l-6 28 22-36h-13z" fill="${v?'#ffd84a':'#4a4f56'}" stroke="#0005"/>${scB(o.n,-28,26)}`,
});
// ---- settings (backgrounds). Each: art for a 480 x 280 view, input and output zones, region colour, label.
const SCB={
 room:{c:'#e0a14a',l:'Living room',iz:[60,160,200,200],oz:[300,70,420,100],a:`<rect width="480" height="280" fill="#efdcbc"/><rect y="210" width="480" height="70" fill="#a8774a"/><rect y="206" width="480" height="6" fill="#7a5430"/><rect x="190" y="40" width="70" height="80" fill="#8fd0ff" stroke="#fff" stroke-width="6"/><path d="M225 40v80M190 80h70" stroke="#fff" stroke-width="4"/><rect x="40" y="50" width="60" height="42" fill="#c96" stroke="#7a5430" stroke-width="4"/><path d="M300 0v30" stroke="#555" stroke-width="2"/>`},
 bedroom:{c:'#7b6aa8',l:'Bedroom at night',iz:[70,170,200,200],oz:[340,80,420,100],a:`<rect width="480" height="280" fill="#2e2a4a"/><rect y="215" width="480" height="65" fill="#4a3b5c"/><rect x="170" y="36" width="80" height="80" fill="#121a3a" stroke="#6b5a8a" stroke-width="6"/><circle cx="222" cy="64" r="12" fill="#f3efd6"/><circle cx="228" cy="60" r="11" fill="#121a3a"/><circle cx="190" cy="56" r="1.5" fill="#fff"/><circle cx="236" cy="96" r="1.5" fill="#fff"/><path d="M260 200h160v-24q0-12-12-12h-120q-28 0-28 22z" fill="#6b4a8a"/><rect x="400" y="150" width="20" height="60" rx="4" fill="#4a3260"/><rect x="270" y="168" width="40" height="18" rx="8" fill="#e8e0f0"/>`},
 vault:{c:'#c9a227',l:'Bank vault',iz:[50,180,200,200],oz:[300,110,420,110],a:`<rect width="480" height="280" fill="#4a5260"/>${[0,1,2,3,4,5].map(r=>[0,1,2,3,4,5,6,7].map(c=>`<circle cx="${30+c*60}" cy="${20+r*40}" r="2" fill="#6d7782"/>`).join('')).join('')}<rect y="224" width="480" height="56" fill="#2c3038"/><path d="M0 224h480" stroke="#8d97a2" stroke-width="3"/><rect x="290" y="40" width="160" height="150" rx="10" fill="#3a424c" stroke="#6d7782" stroke-width="4"/>`},
 rail:{c:'#44c479',l:'Railway',iz:[50,190,180,200],oz:[360,60,420,160],a:`<rect width="480" height="280" fill="#9fd8ff"/><rect y="90" width="480" height="40" fill="#bfe6ff"/><path d="M0 170q80-50 160-20t180-30 140 10v150h-480z" fill="#6fae5a"/><rect y="230" width="480" height="50" fill="#5d4a3a"/>${[0,1,2,3,4,5,6,7,8,9,10,11].map(i=>`<rect x="${i*42}" y="236" width="12" height="40" fill="#3a2c20"/>`).join('')}<path d="M0 244h480M0 266h480" stroke="#b5bcc5" stroke-width="4"/><rect x="374" y="40" width="10" height="190" fill="#3a3f45"/>`},
 house:{c:'#3d9bff',l:'House at night',iz:[50,190,260,200],oz:[340,70,440,100],a:`<rect width="480" height="280" fill="#12193a"/>${[[40,30],[120,60],[200,20],[300,40],[440,30],[260,80]].map(([x,y])=>`<circle cx="${x}" cy="${y}" r="1.5" fill="#fff"/>`).join('')}<circle cx="80" cy="50" r="16" fill="#f3efd6"/><path d="M30 120l130 -60 130 60z" fill="#5a3a2a"/><rect x="40" y="120" width="240" height="120" fill="#8a5a42"/><rect y="236" width="480" height="44" fill="#1f3a24"/>`},
 street:{c:'#ffb000',l:'City street',iz:[50,200,180,200],oz:[300,120,420,120],a:`<rect width="480" height="280" fill="#151a33"/><g fill="#232a4a">${[[0,90,60],[60,60,70],[130,100,50],[180,40,80],[260,80,60],[320,30,70],[390,70,90]].map(([x,y,w])=>`<rect x="${x}" y="${y}" width="${w}" height="${200-y}"/>`).join('')}</g><g fill="#ffd84a" opacity=".6">${[[20,110],[80,80],[90,120],[200,60],[220,100],[340,50],[350,90],[410,100]].map(([x,y])=>`<rect x="${x}" y="${y}" width="8" height="10"/>`).join('')}</g><rect y="200" width="480" height="20" fill="#8a8f96"/><rect y="220" width="480" height="60" fill="#2a2f36"/><path d="M0 250h480" stroke="#fff" stroke-width="4" stroke-dasharray="30 20"/>`},
 shop:{c:'#ff6fb5',l:'Shop entrance',iz:[100,70,100,70],oz:[320,160,320,160],a:`<rect width="480" height="280" fill="#f2e8dc"/><rect x="230" y="70" width="180" height="170" fill="#d9cbb8"/><path d="M200 40h240v30h-240z" fill="#ff6fb5"/>${[0,1,2,3,4,5].map(i=>`<rect x="${200+i*40}" y="40" width="20" height="30" fill="#fff"/>`).join('')}<rect y="240" width="480" height="40" fill="#9aa3ad"/><text x="320" y="60" class="sc-sm" fill="#7a2a50">OPEN</text>`},
 pcb:{c:'#44c479',l:'Circuit board',iz:[50,45,50,205],oz:[420,45,420,205],a:`<rect width="480" height="280" fill="#0f4a30"/><g stroke="#3ddc8a" stroke-width="3" opacity=".35" fill="none"><path d="M70 60h80v40h120v-30h80"/><path d="M70 140h60v60h150v-80h70"/><path d="M70 220h200v-40h120"/><path d="M150 30v200"/></g><g fill="#d8a520">${[[150,60],[270,100],[280,200],[350,70],[130,140],[390,180]].map(([x,y])=>`<circle cx="${x}" cy="${y}" r="5"/>`).join('')}</g><rect x="190" y="110" width="70" height="60" rx="4" fill="#1a1d22"/>${[0,1,2,3].map(i=>`<rect x="${196+i*16}" y="104" width="6" height="8" fill="#c9ccd2"/><rect x="${196+i*16}" y="168" width="6" height="8" fill="#c9ccd2"/>`).join('')}`},
 blueprint:{c:'#3d9bff',l:'Blueprint',iz:[60,45,60,205],oz:[410,45,410,205],a:`<rect width="480" height="280" fill="#12406e"/><g stroke="#5f93c8" stroke-width="1" opacity=".5">${[1,2,3,4,5,6,7,8,9,10,11].map(i=>`<path d="M${i*40} 0v280"/>`).join('')}${[1,2,3,4,5,6].map(i=>`<path d="M0 ${i*40}h480"/>`).join('')}</g><rect x="8" y="8" width="464" height="264" fill="none" stroke="#bfe0ff" stroke-width="2"/><text x="400" y="262" class="sc-xs" fill="#bfe0ff">REV 6.6</text>`},
 breadboard:{c:'#ff9431',l:'Breadboard',iz:[60,45,60,205],oz:[410,45,410,205],a:`<rect width="480" height="280" fill="#2a2f36"/><rect x="20" y="20" width="440" height="240" rx="8" fill="#efece2"/><path d="M30 34h420M30 246h420" stroke="#d8314a" stroke-width="2"/><path d="M30 42h420M30 238h420" stroke="#3d6ad8" stroke-width="2"/><g fill="#c9c2b2">${Array.from({length:22},(_,c)=>[60,80,100,180,200,220].map(y=>`<rect x="${34+c*19}" y="${y}" width="4" height="4"/>`).join('')).join('')}</g><path d="M30 140h420" stroke="#d8d2c2" stroke-width="8"/>`},
 terminal:{c:'#8fe35a',l:'Computer terminal',iz:[60,45,60,205],oz:[410,45,410,205],a:`<rect width="480" height="280" fill="#061008"/><g fill="#8fe35a" opacity=".12">${Array.from({length:14},(_,i)=>`<rect y="${i*20}" width="480" height="2"/>`).join('')}</g><text x="20" y="24" class="sc-term sc-l" fill="#3a7a2a">&gt; RUN TEST.SIG_</text><text x="300" y="268" class="sc-term sc-l" fill="#3a7a2a">MEM OK  64K</text>`},
 chalk:{c:'#8fe35a',l:'Classroom',iz:[60,150,200,200],oz:[300,90,420,140],a:`<rect width="480" height="280" fill="#c9b08a"/><rect x="16" y="16" width="448" height="210" fill="#23382e" stroke="#8a5a33" stroke-width="10"/><text x="40" y="54" class="sc-chalk sc-l" fill="#e8f0e8" opacity=".55">1 + 1 = 10</text><text x="250" y="210" class="sc-chalk sc-l" fill="#e8f0e8" opacity=".35">0101 → 5</text><rect y="236" width="480" height="44" fill="#a8774a"/>`},
 stage:{c:'#ff6fb5',l:'Concert stage',iz:[80,200,200,200],oz:[160,70,400,70],a:`<rect width="480" height="280" fill="#0d0a14"/><path d="M0 0h70q-10 140 0 280h-70z" fill="#a0162a"/><path d="M480 0h-70q10 140 0 280h70z" fill="#a0162a"/><path d="M0 0h480v26h-480z" fill="#7a0f20"/><rect y="230" width="480" height="50" fill="#5a3a24"/><path d="M60 30h360" stroke="#333" stroke-width="6"/>`},
 kitchen:{c:'#ff9431',l:'Kitchen',iz:[90,70,90,170],oz:[340,120,340,120],a:`<rect width="480" height="280" fill="#e8f0f2"/><g stroke="#cdd8dc">${[1,2,3,4,5,6,7,8,9,10,11].map(i=>`<path d="M${i*40} 0v190"/>`).join('')}${[1,2,3,4].map(i=>`<path d="M0 ${i*40}h480"/>`).join('')}</g><rect y="190" width="480" height="20" fill="#5a636e"/><rect y="210" width="480" height="70" fill="#d9cbb8"/><rect x="260" y="40" width="160" height="60" rx="6" fill="#c9ccd2"/>`},
 car:{c:'#3d9bff',l:'Car dashboard',iz:[70,200,300,200],oz:[400,80,400,80],a:`<rect width="480" height="280" fill="#7fb8e8"/><path d="M0 120l480 0v160h-480z" fill="#5a636e"/><path d="M180 120l60-50 60 50" fill="#3a3f45"/><path d="M0 110q240 -30 480 0v170h-480z" fill="#1d2126"/><path d="M0 150q240 -24 480 0" stroke="#3a3f45" stroke-width="4" fill="none"/><circle cx="240" cy="200" r="54" fill="none" stroke="#2a2f36" stroke-width="12"/>`},
 factory:{c:'#ffd400',l:'Factory floor',iz:[70,100,170,200],oz:[340,90,420,190],a:`<rect width="480" height="280" fill="#5a636e"/><g stroke="#4a525c" stroke-width="6">${[0,1,2,3,4,5].map(i=>`<path d="M${i*96} 0v240"/>`).join('')}<path d="M0 40h480"/></g><rect y="240" width="480" height="40" fill="#2a2f36"/>${Array.from({length:16},(_,i)=>`<path d="M${i*32} 240l16 -10h16l-16 10z" fill="#ffd400"/>`).join('')}`},
 stadium:{c:'#44c479',l:'Stadium',iz:[60,200,260,200],oz:[360,80,360,80],a:`<rect width="480" height="280" fill="#2c3a5a"/><g fill="#4a5a7a">${Array.from({length:60},(_,i)=>`<circle cx="${(i*37)%480}" cy="${20+(i*13)%70}" r="4"/>`).join('')}</g><rect y="110" width="480" height="170" fill="#2f8a3e"/>${[0,1,2,3,4,5].map(i=>`<rect x="${i*80}" y="110" width="40" height="170" fill="#35994a"/>`).join('')}<path d="M240 110v170" stroke="#fff" stroke-width="3"/><circle cx="240" cy="200" r="40" fill="none" stroke="#fff" stroke-width="3"/><rect x="290" y="40" width="150" height="80" rx="4" fill="#111"/>`},
 pad:{c:'#ff7a1a',l:'Launch pad',iz:[60,200,200,200],oz:[330,90,420,120],a:`<rect width="480" height="280" fill="#f2b27a"/><circle cx="420" cy="50" r="26" fill="#fff2c8"/><path d="M0 200q120-30 240-10t240-10v100h-480z" fill="#c9743a"/><rect y="230" width="480" height="50" fill="#9a5a2a"/><g stroke="#5a636e" stroke-width="4" fill="none"><path d="M420 230v-190M450 230v-190M420 60l30 30M450 60l-30 30M420 120l30 30M450 120l-30 30M420 180l30 30M450 180l-30 30"/></g>`},
 space:{c:'#a46bff',l:'Space station',iz:[70,180,190,180],oz:[300,100,420,100],a:`<rect width="480" height="280" fill="#05070f"/>${Array.from({length:40},(_,i)=>`<circle cx="${(i*53)%480}" cy="${(i*29)%280}" r="${i%3?1:1.8}" fill="#fff" opacity=".7"/>`).join('')}<rect x="250" y="30" width="210" height="150" rx="14" fill="#3a424c" stroke="#6d7782" stroke-width="4"/><rect y="230" width="480" height="50" fill="#2a3038"/><path d="M0 230h480" stroke="#ffd400" stroke-width="4" stroke-dasharray="20 12"/>`},
 office:{c:'#3d9bff',l:'Office desk',iz:[100,90,100,90],oz:[330,110,330,110],a:`<rect width="480" height="280" fill="#dfe6ee"/><rect x="30" y="30" width="80" height="60" fill="#fff" stroke="#c9d2dc" stroke-width="3"/><rect y="200" width="480" height="20" fill="#8a5a33"/><rect y="220" width="480" height="60" fill="#b9c4d0"/><path d="M430 200v-40q-10-10 0-30q10 20 0 30" fill="#44a05a"/><rect x="420" y="180" width="24" height="20" fill="#c96"/>`},
 vote:{c:'#a46bff',l:'Council chamber',iz:[60,180,300,180],oz:[420,90,420,90],a:`<rect width="480" height="280" fill="#6b3f2a"/>${[0,1,2,3,4,5,6,7].map(i=>`<rect x="${i*60+4}" y="10" width="52" height="200" fill="#7a4a32"/>`).join('')}<rect x="150" y="20" width="180" height="40" fill="#a46bff"/><text x="240" y="46" class="sc-sm" fill="#fff">VOTE</text><rect y="220" width="480" height="60" fill="#4a2a1c"/>`},
 stairs:{c:'#e0a14a',l:'Stairwell',iz:[90,210,380,60],oz:[230,60,230,60],a:`<rect width="480" height="280" fill="#e8dcc8"/><path d="M0 280v-40h80v-30h80v-30h80v-30h80v-30h80v-30h80v190z" fill="#a8774a"/><path d="M40 230l400 -180" stroke="#5a3a24" stroke-width="5"/>`},
 elevator:{c:'#c9a227',l:'Hotel lobby',iz:[60,90,60,210],oz:[200,50,420,50],a:`<rect width="480" height="280" fill="#3a2a2a"/><rect x="180" y="20" width="260" height="60" rx="6" fill="#1a1212" stroke="#c9a227" stroke-width="3"/><rect x="220" y="100" width="180" height="150" fill="#c9a227"/><rect x="226" y="106" width="82" height="144" fill="#9aa3ad"/><rect x="312" y="106" width="82" height="144" fill="#9aa3ad"/><rect y="250" width="480" height="30" fill="#5a1a1a"/>`},
 weather:{c:'#3d9bff',l:'Weather station',iz:[90,150,90,150],oz:[340,110,340,110],a:`<rect width="480" height="280" fill="#9fd8ff"/><g fill="#fff" opacity=".9"><circle cx="300" cy="40" r="18"/><circle cx="322" cy="36" r="22"/><circle cx="346" cy="44" r="16"/></g><rect y="220" width="480" height="60" fill="#6fae5a"/><rect x="208" y="60" width="6" height="160" fill="#5a636e"/><path d="M190 64h42M200 64l-8 -14M222 64l8 -14" stroke="#5a636e" stroke-width="3"/>`},
 servers:{c:'#8fe35a',l:'Server room',iz:[90,130,90,130],oz:[330,130,330,130],a:`<rect width="480" height="280" fill="#0e1218"/>${[0,1,2,3,4,5,6].map(i=>`<rect x="${10+i*68}" y="20" width="58" height="220" fill="#1a2028" stroke="#2a3038"/>${[0,1,2,3,4,5,6,7,8].map(j=>`<rect x="${16+i*68}" y="${28+j*24}" width="46" height="18" fill="#232a33"/><circle cx="${54+i*68}" cy="${37+j*24}" r="2" fill="${(i+j)%3?'#3ddc6a':'#3d9bff'}"/>`).join('')}`).join('')}<rect y="240" width="480" height="40" fill="#1a1f26"/>`},
 garage:{c:'#ff9431',l:'Parking garage',iz:[60,200,300,200],oz:[300,60,420,60],a:`<rect width="480" height="280" fill="#6d737c"/><rect y="170" width="480" height="110" fill="#4a5058"/><path d="M0 170h480" stroke="#ffd400" stroke-width="4"/><g transform="translate(240 130)"><path d="M-110 20v-18q0-10 10-14l30-18h90l30 18h50q10 2 10 14v18z" fill="#d8314a"/><path d="M-60 -24h70l20 16h-110z" fill="#9fd8ff"/><circle cx="-70" cy="22" r="14" fill="#1d2126"/><circle cx="70" cy="22" r="14" fill="#1d2126"/></g>`},
 arcade:{c:'#ff6fb5',l:'Arcade',iz:[70,170,220,200],oz:[320,90,420,120],a:`<rect width="480" height="280" fill="#1a0b2e"/><g stroke="#ff6fb5" stroke-width="1.5" opacity=".5">${Array.from({length:12},(_,i)=>`<path d="M${240+(i-6)*80} 280L240 160"/>`).join('')}${[180,200,230,270].map(y=>`<path d="M0 ${y}h480"/>`).join('')}</g><rect y="0" width="480" height="160" fill="#1a0b2e"/><text x="240" y="40" class="sc-big" fill="#3df0ff" opacity=".8">★ ARCADE ★</text>`},
 greenhouse:{c:'#44c479',l:'Greenhouse',iz:[90,150,90,150],oz:[340,130,340,130],a:`<rect width="480" height="280" fill="#cfeedd"/><g stroke="#fff" stroke-width="4">${[1,2,3,4,5,6,7].map(i=>`<path d="M${i*60} 0v220"/>`).join('')}<path d="M0 70h480M0 140h480"/></g><rect y="220" width="480" height="60" fill="#7a5430"/>${[40,120,200,280,360,440].map(x=>`<path d="M${x} 220q-10-30 0-50q10 20 0 50M${x} 220q14-20 24-24" stroke="#2f8a3e" stroke-width="4" fill="#44c479"/>`).join('')}`},
};
// ---- which setting and which things each challenge uses. Format: setting | Name=thing[:colour][@x,y] ...
const SCN={
 light:'room|A=switch|Lamp=bulb',inv:'bedroom|A=switch|Lamp=bulb:#ffb86b',signal:'rail|Clear=lever|Green=signal:#3ddc6a@379,46|Red=signal:#ff3b2f@379,150',
 and:'vault|A=key|B=key|Vault=vault@370,115',or:'house|Front=doorsens|Back=doorsens|Chime=chime',cross:'pcb|A=bit|B=bit|X=led:#3d9bff|Y=led:#ff4d3f',
 fan3:'stage|A=lever|L1=spot:#ff6fb5|L2=spot:#ffe9a8|L3=spot:#3df0ff',reallamp:'street|A=switch|Lamp=streetlamp',autodoor:'shop|Sensor=motion@110,110|Door=door@330,190',
 shownum:'arcade|X=dial|Screen=seg',notnot:'blueprint|A=switch|Lamp=bulb',fixor:'house|Front=doorsens|Back=doorsens|Chime=chime',alwayson:'street|A=switch|Lamp=streetlamp',
 nand:'factory|A=lever|B=lever|Power=motor',nor:'kitchen|Smoke=smoke|Heat=heat|AllClear=check',xor:'stairs|Top=switch@380,80|Bottom=switch@80,220|Light=bulb@230,70',
 xnor:'arcade|A=card|B=card|Match=check',alarm:'house|Armed=armed|Door=doorsens|Window=window@220,160|Siren=siren',maj:'vote|A=voter|B=voter|C=voter|Pass=check',
 and3:'vault|A=key|B=key|C=key|Vault=vault@370,115',or4:'house|A=motion|B=motion|C=window@140,160|D=doorsens@230,170|Alarm=siren',aonly:'breadboard|A=bit|B=bit|Out=led:#44c479',
 seatbelt:'car|Engine=engine|Moving=wheel|Buckled=belt|Chime=beep',odd3:'arcade|A=card|B=card|C=card|Odd=bulb:#3df0ff',allsame:'vote|A=voter|B=voter|C=voter|Agree=check',
 porch:'house|Dark=dark@440,50|Motion=motion@190,190|Override=switch@80,200|Light=bulb@350,120',parking:'garage|Front=obstacle@60,210|Back=obstacle@420,210|Side=obstacle@240,230|Beep=beep@150,60|Stop=stop@330,60',
 cplalarm:'house|Armed=armed|Door=doorsens|Window=window@220,160|Motion=motion@330,200|Siren=siren@420,80',fixnor:'kitchen|Smoke=smoke|Heat=heat|Safe=check',onegate:'terminal|A=bit|B=bit|Out=led:#8fe35a',
 stairs3:'stairs|A=switch@80,220|B=switch@250,150|C=switch@410,80|Light=bulb@120,70',nandnot:'pcb|A=bit|Out=led',nandor:'blueprint|A=bit|B=bit|Out=led:#3d9bff',
 xorscratch:'breadboard|A=bit|B=bit|Out=led:#ffd84a',mux:'rail|Sel=lever|A=bit|B=bit|Out=signal:#3ddc6a@379,100',half:'chalk|A=bit|B=bit|Sum=led:#ffd84a|Carry=led:#ff4d3f',
 double:'chalk|X=digit|Out=screen',thermo:'greenhouse|Temp=thermo|Heater=heater',range:'space|X=slider|Safe=check',greet:'office|Name=bubble|Message=monitor',
 nandand:'pcb|A=bit|B=bit|Out=led:#44c479',nornot:'blueprint|A=bit|B=bit|Out=led:#ff6fb5',xor4:'terminal|A=bit|B=bit|Out=led:#8fe35a',fixxor:'breadboard|A=bit|B=bit|Out=led',
 halfsub:'chalk|A=bit|B=bit|Diff=led:#3df0ff|Borrow=led:#ff4d3f',cmp1:'pcb|A=bit|B=bit|Greater=led:#44c479|Equal=led:#ffd84a|Less=led:#ff4d3f',
 dec2:'elevator|A1=bit|A0=bit|Y0=led:#ffd84a|Y1=led:#ffd84a|Y2=led:#ffd84a|Y3=led:#ffd84a',gray3:'terminal|B2=bit|B1=bit|B0=bit|G2=led:#8fe35a|G1=led:#8fe35a|G0=led:#8fe35a',
 bigger:'chalk|X=digit|Y=digit|Max=screen',average:'chalk|X=digit|Y=digit|Avg=screen',f2c:'weather|F=thermo|C=screen',evenodd:'arcade|N=dice|Even=check',
 grades:'chalk|Score=paper|Pass=check@330,110|Distinction=star@420,110',limiter:'stage|X=slider@120,200|Volume=meter@330,120',coolfan:'servers|Temp=thermo|Fan=fan',
 fuel:'car|Litres=fuel|Gauge=gauge',shout:'office|Text=bubble|Loud=monitor',pwlen:'office|Password=pass|Strong=padlock',spam:'office|Message=note|Spam=stamp',
 fixthermo:'greenhouse|Temp=thermo|Heater=heater',crossing:'street|Walk=walkbtn@100,170|Signal=traffic@340,120',toggle:'bedroom|Press=push|Lamp=bulb:#ffb86b',
 sr:'factory|Start=push:#44c479|Stop=push:#ff4d3f|Motor=motor',count:'arcade|Press=push:#3df0ff|Reset=reset|Count=seg',edge:'pcb|A=bit|Pulse=spark',
 latch:'terminal|D=bit|Store=push:#8fe35a|Q=led:#8fe35a',bell:'house|Press=push:#ffd84a|Ring=bellr',blink:'street|Enabled=switch|Lamp=siren:#ffb000',
 stretch:'stairs|Press=push:#ffd84a@120,210|Lamp=bulb@300,80',kitchen:'kitchen|Start=push:#ff9431|Cooking=heater@300,120|Ding=bellr@410,120',
 gatetrig:'arcade|Fire=push|Safety=switch|Shot=confetti',sorter:'factory|Parcel=parcel|Heavy=weight|Truck=truck@370,110|Van=van@370,190',triple:'arcade|Press=push:#ff6fb5|Out=confetti',
 anybtn:'elevator|A=push:#ffd84a|B=push:#ffd84a|C=push:#ffd84a|Bell=bellr@310,170',score:'stadium|Goal=ball|Penalty=flag|Reset=reset|Score=seg@365,80',
 remember:'terminal|X=dial|Save=push:#8fe35a|Saved=screen',countdown:'pad|Load=reset|Tick=tick|Count=seg@190,60|Liftoff=rocket@370,130',
 chaser:'stage|Tick=tick|L1=spot:#ff6fb5|L2=spot:#ffe9a8|L3=spot:#3df0ff',twopress:'house|Arm=push:#ff4d3f|Disarm=push:#44c479|Armed=shield',
 cpltoggle:'bedroom|On=push:#44c479|Off=push:#ff4d3f|Lamp=bulb:#ffb86b',fixcount:'arcade|Press=push:#3df0ff|Count=seg',
 airlock:'space|OpenInner=lever|OpenOuter=lever|Inner=hatch@310,100|Outer=hatch@410,100',full:'chalk|A=bit|B=bit|Cin=bit|Sum=led:#ffd84a|Cout=led:#ff4d3f',
 add2:'breadboard|A0=bit|A1=bit|B0=bit|B1=bit|S0=led:#44c479|S1=led:#44c479|S2=led:#44c479',bin:'terminal|B0=bit|B1=bit|B2=bit|B3=bit|Value=seg:#8fe35a@380,140',
 third:'arcade|Press=push:#ffd84a|Out=spark',traffic:'street|Tick=tick|State=traffic@340,120',lock:'vault|Code=dial|Enter=push:#44c479|Unlocked=padlock@370,115',
 mux4:'rail|S1=lever|S0=lever|D0=bit@190,60|D1=bit@260,60|D2=bit@190,150|D3=bit@260,150|Out=signal:#3ddc6a@379,100',
 prio:'elevator|D3=push:#ff4d3f|D2=push:#ff9431|D1=push:#ffd84a|D0=push:#44c479|Y1=led:#3d9bff|Y0=led:#3d9bff|Valid=led:#44c479',
 cmp2:'blueprint|A1=bit|A0=bit|B1=bit|B0=bit|Greater=led:#44c479|Equal=led:#ffd84a',mult2:'chalk|A1=bit|A0=bit|B1=bit|B0=bit|P3=led:#ffd84a|P2=led:#ffd84a|P1=led:#ffd84a|P0=led:#ffd84a',
 parity4:'terminal|B3=bit|B2=bit|B1=bit|B0=bit|Parity=led:#8fe35a',cpladd2:'breadboard|A1=bit|A0=bit|B1=bit|B0=bit|S2=led:#44c479|S1=led:#44c479|S0=led:#44c479',
 reaction:'stadium|Start=push:#44c479|Stop=push:#ff4d3f|Seconds=seg@365,80',code42:'vault|Digit=dial|Enter=push:#44c479|Open=vault@370,115',seqlock:'stage|Tick=tick|Screen=monitor@320,100',
};
// a few settings make inputs that press (trig) into buttons when a challenge has no entry
const scDefault=ch=>{const n=CHAL.indexOf(ch),bgs=['pcb','blueprint','breadboard','terminal','chalk','arcade'];const t2a={bool:'bit',num:'dial',text:'bubble',trig:'push'},o2a={bool:'led',num:'screen',text:'monitor',trig:'spark'};
 return[bgs[n%bgs.length],...ch.ins.map(([nm,t])=>nm+'='+t2a[t]),...ch.outs.map(([nm,t,d])=>nm+'='+(d?{LAMP:'bulb',DOOR:'door',SEG7:'seg',FAN:'fan',GAUGE:'gauge',TRAFFIC:'traffic'}[d.dev]||o2a[t]:o2a[t]))].join('|');};
function scSpec(ch){const s=(SCN[ch.id]||scDefault(ch)).split('|');const bg=SCB[s[0]]?s[0]:'pcb';const B=SCB[bg];const it=[];
 for(const p of s.slice(1)){const m=p.match(/^([^=]+)=([a-z]+)(?::(#[0-9a-f]{3,8}))?(?:@(-?\d+),(-?\d+))?$/i);if(!m)continue;const isIn=ch.ins.some(i=>i[0]===m[1]);const def=(isIn?ch.ins:ch.outs).find(i=>i[0]===m[1]);if(!def)continue;
  it.push({nm:m[1],a:SCX[m[2]]?m[2]:'bit',col:m[3],x:m[4]!=null?+m[4]:null,y:m[5]!=null?+m[5]:null,isIn,t:def[1],dev:def[2]});}
 // anything not listed gets a default look
 for(const[nm,t]of ch.ins)if(!it.some(i=>i.nm===nm))it.push({nm,a:{bool:'bit',num:'dial',text:'bubble',trig:'push'}[t],isIn:true,t});
 for(const[nm,t,d]of ch.outs)if(!it.some(i=>i.nm===nm))it.push({nm,a:{bool:'led',num:'screen',text:'monitor',trig:'spark'}[t],isIn:false,t,dev:d});
 const lay=(arr,z)=>{const free=arr.filter(i=>i.x==null);const n=free.length;const[x0,y0,x1,y1]=z;
  const hor=Math.abs(x1-x0)>Math.abs(y1-y0),len=hor?Math.abs(x1-x0):Math.abs(y1-y0);
  if(n>3&&len/(n-1)<(hor?72:80)){// too tight for one line: use two
   const per=Math.ceil(n/2);free.forEach((i,k)=>{const r=k%2,c=Math.floor(k/2),f=per<2?.5:c/(per-1);
    if(hor){i.x=Math.round(x0+(x1-x0)*f+(r?36:0));i.y=Math.round(y0+(r?(y0<140?70:-74):0));}else{i.y=Math.round(y0+(y1-y0)*f);i.x=Math.round(x0+(r?(x0>240?-70:70):0));}});return;}
  free.forEach((i,k)=>{const f=n<2?.5:k/(n-1);i.x=Math.round(x0+(x1-x0)*f);i.y=Math.round(y0+(y1-y0)*f);});};
 lay(it.filter(i=>i.isIn),B.iz);lay(it.filter(i=>!i.isIn),B.oz);
 return{bg,B,it};}
// mini icon for the test nodes on the board
function scIcon(a,v,o){const f=SCX[a];if(!f)return'';return`<svg viewBox="-48 -50 96 96" class="sc-ic">${f(v,o||{})}</svg>`;}
// live values: from the circuit, or from a playback (goal demo or test results)
let scPlay=null;
function scVals(ch){const v={},n={};const R=new Map();if(root)root.each(r=>{if(r.d.id==='CHIN')R.set('i:'+r.n.p.name,r);else if(r.d.id==='CHOUT')R.set('o:'+r.n.p.name,r);else if(r.n.chOut)R.set('o:'+r.n.chOut,r);});
 const now=performance.now();
 for(const[nm,t]of ch.ins){const r=R.get('i:'+nm);if(!r){v[nm]=undefined;continue;}if(t==='trig'){v[nm]=now-(r.st.fl||0)<260;n[nm]=r.st.pc|0;}else v[nm]=r.st.v;}
 for(const[nm,t,d]of ch.outs){const r=R.get('o:'+nm);if(!r){v[nm]=undefined;continue;}
  if(t==='trig'){v[nm]=now-(r.st.fl||0)<300;n[nm]=r.st.n|0;}else{const g=get(r,r.n.chProp||'in');v[nm]=t==='bool'?co(g,'bool'):t==='num'?(g===undefined?undefined:co(g,'num')):g;}}
 return{v,n};}
function scSVG(ch,vals,mark,cap){const S=scSpec(ch);let h=`<svg viewBox="0 0 480 280" class="sc-svg">${S.B.a}`;
 for(const i of S.it){const val=vals.v[i.nm];const o={col:i.col,n:vals.n[i.nm],t:i.t,max:i.dev&&i.dev.p&&i.dev.p.max};
  h+=`<g transform="translate(${i.x} ${i.y})" class="sc-it${i.isIn?' sc-in':''}" ${i.isIn?`data-scin="${esc(i.nm)}"`:''}>${i.isIn?'<rect x="-28" y="-40" width="56" height="74" fill="transparent"/>':''}${(SCX[i.a]||SCX.bit)(val,o)}${scTag(i.nm,i.a==='monitor'?62:i.a==='traffic'?70:i.a==='spot'||i.a==='streetlamp'?60:46)}</g>`;}
 if(cap)h+=`<g class="sc-cap ${mark||''}"><rect x="10" y="10" width="${Math.max(120,cap.length*7.4+24)}" height="28" rx="14"/><text x="22" y="29">${esc(cap)}</text></g>`;
 if(mark)h+=`<rect x="3" y="3" width="474" height="274" rx="10" fill="none" stroke="${mark==='ok'?'#44c479':mark==='bad'?'#ff4d3f':'#3d9bff'}" stroke-width="6"/>`;
 return h+'</svg>';}
dv('SCENE',{n:'Challenge Scene',w:500,cfg:[],io:()=>({ins:[],outs:[]}),desc:'The place this challenge happens. It shows your circuit at work: click the things in it to work the inputs.',
 ui:{make:id=>{const e=mkEl('d-scene','');e.addEventListener('pointerdown',ev=>{const g=ev.target.closest('[data-scin]');if(!g)return;ev.preventDefault();ev.stopPropagation();if(!W.run||scPlay)return;
   const nm=g.dataset.scin;let r=null;root.each(x=>{if(!r&&x.d.id==='CHIN'&&x.n.p.name===nm)r=x;});if(!r)return;const t=chT(r.n);
   if(t==='bool'){r.st.v=!r.st.v;bump();}else if(t==='trig'){r.st.fl=performance.now();r.st.pc=(r.st.pc|0)+1;bump();fire(r,'out');}else if(t==='num'){r.st.v=(+r.st.v||0)+(ev.shiftKey||ev.button===2?-1:1);bump();}
   else toast('Type the text for '+nm+' in its Test Input box on the board.');});e.addEventListener('contextmenu',ev=>ev.preventDefault());return e;},
  upd:(c,e,Q)=>{place(c,e,Q);const cur=P&&chalById(P.chal);if(!cur){if(e._h!==''){e._h='';e.innerHTML='<div class="sc-none">This scene belongs to a challenge.</div>';}return;}
   const pl=scPlay&&scPlay.id===cur.id?scPlay:null;const vals=pl?pl.vals:scVals(cur);const h=scSVG(cur,vals,pl&&pl.mark,pl&&pl.cap);if(e._h!==h){e._h=h;e.innerHTML=h;}}}});
D.SCENE.hide=true;

/* ======================= v6.9: THE GUIDE (in-app wiki) ======================= */
// A searchable guide with small pictures drawn in the default (Studio) look: what every socket type means and
// every tool and trick on the board.
const GZ={st:'#1d1c1a',dot:'#383631',nd:'#fbf9f4',ln:'#e3ddd1',ink:'#24221e',dim:'#7c756b',ac:'#ff5b23',wire:'#5d5951',wtrig:'#8f897e',
 t:{trig:'#24221e',bool:'#3d9bff',num:'#ff9431',text:'#44c479',color:'#ff5fa8',ui:'#9b7bff',any:'#a39b8e'}};
// --- drawing helpers (all sizes in picture units)
const gBoard=(w,h,inner)=>`<svg class="gfig" viewBox="0 0 ${w} ${h}" role="img"><defs><pattern id="gdot${w}${h}" width="16" height="16" patternUnits="userSpaceOnUse"><circle cx="8" cy="8" r="1.1" fill="${GZ.dot}"/></pattern></defs><rect width="${w}" height="${h}" rx="12" fill="${GZ.st}"/><rect width="${w}" height="${h}" rx="12" fill="url(#gdot${w}${h})"/>${inner}</svg>`;
function gSock(x,y,t,lit){const c=GZ.t[t]||GZ.t.any;if(t==='trig')return`<path d="M${x-4} ${y-6}L${x+6} ${y}L${x-4} ${y+6}z" fill="${lit?GZ.ac:GZ.ink}"/>`;
 if(t==='num')return`<rect x="${x-5}" y="${y-5}" width="10" height="10" rx="2" transform="rotate(45 ${x} ${y})" fill="${lit?c:GZ.nd}" stroke="${c}" stroke-width="2.4"/>`;
 if(t==='text')return`<rect x="${x-5.5}" y="${y-5.5}" width="11" height="11" rx="2.5" fill="${lit?c:GZ.nd}" stroke="${c}" stroke-width="2.4"/>`;
 if(t==='ui')return`<rect x="${x-5}" y="${y-5}" width="10" height="10" rx="2" transform="rotate(45 ${x} ${y})" fill="${GZ.nd}" stroke="${c}" stroke-width="3.5" stroke-dasharray="2 1"/>`;
 return`<circle cx="${x}" cy="${y}" r="6" fill="${lit?c:GZ.nd}" stroke="${c}" stroke-width="2.4"/>`;}
// node: ins/outs are [label,type,value?,lit?]
function gNode(x,y,w,title,ins=[],outs=[],o={}){const rows=Math.max(ins.length,outs.length,1),h=o.h||34+rows*20+(o.body||0);
 let s=`<g class="gn${o.sel?' sel':''}"${o.op?` opacity="${o.op}"`:''}>${o.sel?`<rect x="${x-4}" y="${y-4}" width="${w+8}" height="${h+8}" rx="16" fill="none" stroke="${GZ.ac}" stroke-width="2.5"/>`:''}<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="12" fill="${GZ.nd}" stroke="#00000022"/><text x="${x+12}" y="${y+18}" class="gt">${o.dotc?`<tspan fill="${o.dotc}">●</tspan> `:''}${esc(title)}</text>${o.off?`<text x="${x+w-12}" y="${y+18}" class="gs" text-anchor="end" fill="${GZ.ac}">OFF</text>`:''}<path d="M${x} ${y+27}h${w}" stroke="${GZ.ln}"/>`;
 ins.forEach(([l,t,v],i)=>{const yy=y+40+i*20;s+=gSock(x,yy,t,ins[i][3])+`<text x="${x+12}" y="${yy+4}" class="gp" fill="#4a453e">${esc(l)}</text>`;if(v!=null)s+=`<text x="${x+12+l.length*6.3+6}" y="${yy+4}" class="gv" fill="#9a9286">${esc(v)}</text>`;});
 outs.forEach(([l,t,v],i)=>{const yy=y+40+i*20;s+=gSock(x+w,yy,t,outs[i][3])+`<text x="${x+w-12}" y="${yy+4}" class="gp" fill="#4a453e" text-anchor="end">${esc(l)}</text>`;if(v!=null)s+=`<text x="${x+w-14-l.length*6.3-6}" y="${yy+4}" class="gv" text-anchor="end" fill="${GZ.t[t]||GZ.dim}">${esc(v)}</text>`;});
 return s+(o.extra||'')+'</g>';}
const gIn=(x,y,i)=>[x,y+40+i*20],gOut=(x,y,w,i)=>[x+w,y+40+i*20];
function gWire([x1,y1],[x2,y2],t='any',on,o={}){const dx=Math.max(40,Math.abs(x2-x1)*.5);const d=o.d||`M${x1} ${y1}C${x1+dx} ${y1} ${x2-dx} ${y2} ${x2} ${y2}`;
 const c=t==='trig'?GZ.wtrig:on?(GZ.t[t]||GZ.wire):GZ.wire;return`${on&&t!=='trig'?`<path d="${d}" stroke="${c}" stroke-width="9" opacity=".2" fill="none"/>`:''}<path d="${d}" stroke="${c}" stroke-width="3" fill="none" stroke-linecap="round"${t==='trig'?' stroke-dasharray="1 7"':''}>${o.anim||''}</path>`;}
const gCur=(x,y,o={})=>`<g transform="translate(${x} ${y})"${o.op?` opacity="${o.op}"`:''}>${o.anim||''}<path d="M0 0L0 17L4.5 13L7.5 20L10.5 18.6L7.5 12L13 12z" fill="#fff" stroke="#000" stroke-width="1.3" stroke-linejoin="round"/>${o.click?'<circle r="9" fill="none" stroke="#ff5b23" stroke-width="2"><animate attributeName="r" values="3;12;3" dur="1.6s" repeatCount="indefinite"/><animate attributeName="opacity" values="1;0;1" dur="1.6s" repeatCount="indefinite"/></circle>':''}</g>`;
const gNote=(x,y,t,o={})=>`<g class="gnote"><rect x="${x}" y="${y}" width="${o.w||t.length*6.6+18}" height="24" rx="12" fill="${o.bg||GZ.ac}"/><text x="${x+(o.w||t.length*6.6+18)/2}" y="${y+16}" text-anchor="middle" fill="#fff" class="gs">${esc(t)}</text></g>`;
const gArrow=(x1,y1,x2,y2,c=GZ.ac)=>{const a=Math.atan2(y2-y1,x2-x1),h=9;return`<path d="M${x1} ${y1}L${x2} ${y2}" stroke="${c}" stroke-width="2.5" stroke-dasharray="5 4"/><path d="M${x2} ${y2}L${x2-h*Math.cos(a-.45)} ${y2-h*Math.sin(a-.45)}L${x2-h*Math.cos(a+.45)} ${y2-h*Math.sin(a+.45)}z" fill="${c}"/>`;};
const gKey=(x,y,t)=>{const w=Math.max(26,t.length*8+14);return`<g><rect x="${x}" y="${y}" width="${w}" height="26" rx="6" fill="#fbf9f4" stroke="#bdb5a6" stroke-width="1.5"/><rect x="${x}" y="${y+22}" width="${w}" height="5" rx="3" fill="#d0c8b9"/><text x="${x+w/2}" y="${y+17}" text-anchor="middle" class="gk">${esc(t)}</text></g>`;};
const gReg=(x,y,w,h,title,c='#3d9bff',o={})=>`<g>${o.anim||''}<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="12" fill="${c}14" stroke="${c}66" stroke-width="1.5"/><rect x="${x+8}" y="${y-10}" width="${title.length*6.4+20}" height="20" rx="10" fill="${c}"/><text x="${x+18}" y="${y+4}" class="gs" fill="#fff">${esc(title)}</text><path d="M${x+w-14} ${y+h-4}L${x+w-4} ${y+h-14}M${x+w-9} ${y+h-4}L${x+w-4} ${y+h-9}" stroke="${c}" stroke-width="2"/>${o.inner||''}</g>`;
const gCap=t=>`<figcaption>${t}</figcaption>`;
const gFig=(svg,cap)=>`<figure>${svg}${cap?gCap(cap):''}</figure>`;
const gSockRow=(t,name,what)=>`<tr><td><svg viewBox="-12 -12 24 24" class="gsk">${gSock(0,0,t)}</svg><svg viewBox="-12 -12 24 24" class="gsk">${gSock(0,0,t,1)}</svg></td><td><b style="color:${t==='trig'?'inherit':GZ.t[t]}">${name}</b></td><td>${what}</td></tr>`;

// --- the pages
const GUIDE=[
{id:'start',g:'Getting started',t:'Welcome to Signal Foundry',b:()=>`
<p class="glead">Signal Foundry is a sandbox for building machines out of <b>nodes</b> joined by <b>wires</b>. Each node does one small job. Wires carry signals from one node to the next. Put a few together and you have a light switch, a game, a calculator or a whole computer.</p>
${gFig(gBoard(560,170,gNode(30,40,150,'Push Button',[],[['Pressed','bool','off'],['Clicked','trig']],{dotc:GZ.t.bool})+gWire(gOut(30,40,150,0),gIn(250,50,0),'bool')+gNode(250,50,120,'NOT',[['In','bool']],[['Out','bool','on',1]])+gWire(gOut(250,50,120,0),gIn(430,40,0),'bool',1)+gNode(430,40,110,'Lamp',[['On','bool']],[],{body:20,extra:`<circle cx="485" cy="104" r="10" fill="#ffd84a"/><circle cx="485" cy="104" r="18" fill="#ffd84a" opacity=".25"/>`})),'Three nodes and two wires. The button\'s output goes into a NOT gate, which flips it, and the result lights the lamp.')}
<h3>How to read this guide</h3>
<p>Pick a page on the left, or type in the search box to find a word anywhere in the guide. The pictures are drawn in the default Studio theme. Orange dashed arrows show where to drag, and a pulsing ring shows where to click.</p>
<div class="gtip"><b>New here?</b> Read <a data-gp="screen">The screen</a>, then <a data-gp="first">Your first circuit</a>, then <a data-gp="types">Socket types</a>. After that, the Challenges button at the top teaches circuits one step at a time.</div>`},
{id:'screen',g:'Getting started',t:'The screen',b:()=>`
<p>The window has five areas. Everything you build lives on the <b>board</b> in the middle.</p>
${gFig(`<svg class="gfig" viewBox="0 0 560 300"><rect width="560" height="300" rx="12" fill="${GZ.st}"/>
<rect x="10" y="10" width="150" height="28" rx="10" fill="#f3f0e9"/><text x="22" y="29" class="gt">Signal Foundry</text>
<rect x="190" y="10" width="200" height="28" rx="10" fill="#f3f0e9"/><rect x="196" y="15" width="60" height="18" rx="7" fill="${GZ.ink}"/><text x="226" y="28" class="gs" fill="#fff" text-anchor="middle">Running</text><text x="300" y="29" class="gs" text-anchor="middle">Reset · Play · Display</text>
<rect x="420" y="10" width="130" height="28" rx="10" fill="#f3f0e9"/><text x="485" y="29" class="gs" text-anchor="middle">Menu · Projects · Help</text>
<rect x="10" y="48" width="110" height="242" rx="12" fill="#f3f0e9"/>${[0,1,2,3,4,5,6,7].map(i=>`<rect x="18" y="${80+i*24}" width="94" height="18" rx="6" fill="#fbf9f4" stroke="${GZ.ln}"/>`).join('')}<rect x="18" y="56" width="94" height="18" rx="9" fill="#fff" stroke="${GZ.ln}"/>
<rect x="440" y="48" width="110" height="242" rx="12" fill="#f3f0e9"/>${[0,1,2,3,4,5].map(i=>`<rect x="448" y="${90+i*26}" width="94" height="18" rx="6" fill="#fff" stroke="${GZ.ln}"/>`).join('')}
<rect x="160" y="258" width="240" height="30" rx="12" fill="#f3f0e9"/><text x="280" y="277" class="gs" text-anchor="middle">Undo · Redo · Delete · Fit · Make chip</text>
${gNode(170,90,100,'Clock',[],[['Tick','trig']])+gWire(gOut(170,90,100,0),gIn(310,110,0),'trig')+gNode(310,110,100,'Counter',[['Inc','trig']],[['Value','num','7']])}
${gNote(14,252,'1 Node list',{w:98,bg:'#3d9bff'})}${gNote(170,60,'2 Board',{w:70,bg:'#3d9bff'})}${gNote(444,252,'3 Properties',{w:102,bg:'#3d9bff'})}${gNote(220,42,'4 Top bar',{w:80,bg:'#3d9bff'})}${gNote(300,226,'5 Tool bar',{w:86,bg:'#3d9bff'})}</svg>`,'')}
<ol class="gsteps"><li><b>Node list</b> (left): every kind of node, sorted into groups such as Logic, Math, Devices and Game kit. Search at the top.</li>
<li><b>Board</b> (middle): where you place nodes and wire them. It scrolls and zooms forever.</li>
<li><b>Properties</b> (right): the settings of whatever you selected. With nothing selected it shows the project name and a list of controls.</li>
<li><b>Top bar</b>: <b>Running</b> starts and stops the machine, <b>Reset</b> puts it back to the start, <b>Play</b> hides the wiring so you can use what you built, <b>Display</b> opens the screen that UI nodes appear on, and <b>Challenges</b> opens the puzzles.</li>
<li><b>Tool bar</b> (bottom): Undo, Redo, Delete, Select mode, zoom, Fit and Make chip. The counter on its left shows how many nodes and wires the board has.</li></ol>`},
{id:'first',g:'Getting started',t:'Your first circuit',b:()=>`
<p>Let's make a switch that turns on a lamp. It takes about thirty seconds.</p>
<h3>1. Add the nodes</h3>
${gFig(gBoard(560,150,`<rect x="14" y="14" width="140" height="122" rx="10" fill="#f3f0e9"/><rect x="22" y="22" width="124" height="20" rx="10" fill="#fff" stroke="${GZ.ln}"/><text x="32" y="36" class="gs" fill="${GZ.dim}">lever</text><rect x="22" y="50" width="124" height="22" rx="7" fill="#fff" stroke="${GZ.ac}" stroke-width="2"/><text x="32" y="65" class="gs">● Lever</text>`+gArrow(150,62,300,70)+gCur(150,64,{anim:'<animateTransform attributeName="transform" type="translate" values="150 64;300 72;300 72" dur="2.4s" repeatCount="indefinite"/>'})+gNode(310,40,130,'Lever',[],[['On','bool','off']],{op:.9}))
,'Search the node list for "lever", then drag it onto the board. You can also just click it, and it lands in the middle of the board.')}
<p>Do the same for a <b>Lamp</b>. Nodes in the <b>Devices</b> group, like Lever and Lamp, are real objects: they appear on the board as well as being nodes.</p>
<h3>2. Wire them</h3>
${gFig(gBoard(560,150,gNode(40,40,140,'Lever',[],[['On','bool','on',1]])+gWire(gOut(40,40,140,0),gIn(360,40,0),'bool',1)+gNode(360,40,140,'Lamp',[['On','bool']],[])+gCur(250,72,{anim:'<animateMotion path="M-70 8 C 0 8, 40 8, 110 8" dur="2s" repeatCount="indefinite"/>'})),'Press on the round socket on the right edge of the Lever (an output) and drag to the socket on the left edge of the Lamp (an input). Let go, and a wire appears.')}
<h3>3. Run it</h3>
<p>The machine is running whenever the top-left button says <b>Running</b>. Click the lever on the board and the lamp lights up. The wire turns blue while it carries "on", and the value is written next to each socket.</p>
<div class="gtip"><b>Tip:</b> drag a wire from a socket and let go on empty board. The quick-add menu opens, and whatever you pick is connected for you.</div>`},
{id:'run',g:'Getting started',t:'Running, Reset and Play',b:()=>`
<table class="gtab"><tr><th>Button</th><th>What it does</th></tr>
<tr><td><b>Running</b> / <b>▶ Run machine</b></td><td>Starts or pauses the machine. While paused, nothing ticks, moves or falls, but you can still build. Pressing Esc also pauses and opens the menu.</td></tr>
<tr><td><b>Reset</b></td><td>Puts every node back to how it starts: counters to zero, memories cleared, balls and crates removed, doors closed. Your wiring is not touched.</td></tr>
<tr><td><b>Play</b></td><td>Hides node titles and wires so the board looks like a finished game or gadget. Devices, the world and the game kit stay visible. Press Play again (or Esc) to come back.</td></tr></table>
${gFig(gBoard(560,120,gNode(30,30,130,'Counter',[['Inc','trig']],[['Value','num','3']])+gWire([200,70],gIn(30,30,0),'trig')+`<text x="250" y="66" class="gs" fill="#fff">Reset →</text>`+gNode(380,30,130,'Counter',[['Inc','trig']],[['Value','num','0']])),'Reset sets the Counter back to its start value of 0.')}`},
{id:'types',g:'Legend',t:'Socket types (the legend)',b:()=>`
<p>Every socket has a <b>type</b>, which tells you what kind of signal it carries. You can tell the type by its <b>shape and colour</b>. A socket fills in solid when it is on, or when it holds a value.</p>
<table class="gtab glegend"><tr><th>Look (empty · lit)</th><th>Type</th><th>What it carries</th></tr>
${gSockRow('trig','Trigger','A single moment: "do it now". It has no value, it just fires. Buttons fire Clicked, a Clock fires Tick, a Counter listens on Inc. Trigger wires are dotted and flash white when they fire.')}
${gSockRow('bool','On/off','Two states, on or off (true or false). Switches, sensors, logic gates and lamps use it. The wire glows blue while it is on.')}
${gSockRow('num','Number','Any number: 3, -12, 0.25, 1500. Counters, sliders, maths, positions and speeds use it. The wire glows orange while the number is not 0.')}
${gSockRow('text','Text','Words and characters, such as "Hello" or "Player 1". Text boxes, labels, screens and scripts use it. The wire glows green while the text is not empty.')}
${gSockRow('color','Colour','A colour, written as #ff8800. Colour pickers and the Colour group make them. Many nodes have a Colour input you can wire.')}
${gSockRow('ui','UI parent','A link that puts a UI node (button, label, slider) inside a UI Composer panel on the Display. Only UI sockets connect to it.')}
${gSockRow('any','Any value','Takes whatever arrives: on/off, a number, text or a colour. Variables, the Transmitter, the Property Editor\'s New value and lists use it.')}</table>
<h3>Reading a node</h3>
${gFig(gBoard(560,170,gNode(170,30,220,'Counter',[['Inc','trig'],['Reset','trig'],['Step','num','1'],['Wrap','bool','off']],[['Value','num','4',1],['At max','bool','off'],['Changed','trig']])+gNote(20,48,'inputs on the left',{w:130,bg:'#3d9bff'})+gArrow(150,60,166,70,'#3d9bff')+gNote(410,48,'outputs on the right',{w:140,bg:'#3d9bff'})+gArrow(412,60,394,70,'#3d9bff')+gNote(390,130,'live value',{w:84})+gArrow(400,128,352,76)),'Inputs are on the left and outputs are on the right. The small grey text next to a socket is its live value.')}
<p>Values you see next to sockets update while the machine runs. A trigger socket briefly lights when it fires.</p>`},
{id:'connect',g:'Legend',t:'What connects to what',b:()=>`
<p>A wire always runs from an <b>output</b> (right side of a node) to an <b>input</b> (left side). Most types convert into each other automatically. The table shows which outputs can go into which inputs.</p>
<table class="gtab gmat"><tr><th>output ↓ / input →</th>${['trig','bool','num','text','color','any','ui'].map(t=>`<th><svg viewBox="-12 -12 24 24" class="gsk">${gSock(0,0,t)}</svg></th>`).join('')}</tr>
${['trig','bool','num','text','color','any','ui'].map(a=>`<tr><th><svg viewBox="-12 -12 24 24" class="gsk">${gSock(0,0,a)}</svg> ${TYPES[a]}</th>${['trig','bool','num','text','color','any','ui'].map(b=>`<td class="${okLink(a,b)?'y':'n'}">${okLink(a,b)?'✓':'✕'}</td>`).join('')}</tr>`).join('')}</table>
<p><b>Triggers only connect to triggers</b>, and <b>UI only connects to UI</b>. Everything else mixes freely. If two sockets don't fit, the wire won't stick when you let go.</p>
<h3>How values convert</h3>
<table class="gtab"><tr><th>From</th><th>Into on/off</th><th>Into number</th><th>Into text</th><th>Into colour</th></tr>
<tr><td>on/off</td><td>—</td><td>on = 1, off = 0</td><td>"true" / "false"</td><td>on = white, off = black</td></tr>
<tr><td>number</td><td>0 is off, anything else is on</td><td>—</td><td>the digits, e.g. "12.5"</td><td>a grey from 0 (black) to 255 (white)</td></tr>
<tr><td>text</td><td>"", "0", "false" and "off" are off, anything else is on</td><td>the number at the start ("42 apples" → 42), otherwise 0</td><td>—</td><td>#rgb, #rrggbb or a colour name like "red"</td></tr></table>
<h3>One output, many inputs</h3>
${gFig(gBoard(560,170,gNode(40,55,130,'Switch',[],[['On','bool','on',1]])+[0,1,2].map(i=>gWire(gOut(40,55,130,0),gIn(380,15+i*50,0),'bool',1)+gNode(380,15+i*50,120,'Lamp '+(i+1),[['On','bool']],[],{h:48})).join('')),'An output can feed as many inputs as you like.')}
<h3>Many wires into one input</h3>
<p>An <b>on/off</b> input accepts several wires: it is on if <b>any</b> of them is on (like an OR gate). A <b>trigger</b> input also accepts several: any of them fires it. Every other input takes one wire, and connecting a second one replaces the first.</p>
${gFig(gBoard(560,150,gNode(30,15,120,'Door sensor',[],[['Open','bool','off']],{h:48})+gNode(30,85,120,'Window sensor',[],[['Open','bool','on',1]],{h:48})+gWire(gOut(30,15,120,0),gIn(360,40,0),'bool')+gWire(gOut(30,85,120,0),gIn(360,40,0),'bool',1)+gNode(360,40,130,'Siren',[['On','bool','on',1]],[],{h:48})),'Two on/off wires into one input: the Siren is on because one of them is on.')}`},
{id:'wires',g:'Building',t:'Wires: connect, move, bend and delete',b:()=>`
<h3>Connect</h3><p>Drag from any socket to a matching socket. You can start from either end: output to input, or input to output.</p>
<h3>Bend a wire</h3>
${gFig(gBoard(560,170,gNode(30,40,120,'Clock',[],[['Tick','trig']])+gNode(400,70,130,'Counter',[['Inc','trig']],[['Value','num','2']])+`<path d="M150 80 C 270 80, 280 110, 400 110" stroke="${GZ.wtrig}" stroke-width="3" fill="none" stroke-dasharray="1 7" stroke-linecap="round"><animate attributeName="d" values="M150 80 C 270 80, 280 110, 400 110;M150 80 C 200 80, 230 20, 275 20 C 320 20, 350 110, 400 110;M150 80 C 200 80, 230 20, 275 20 C 320 20, 350 110, 400 110" dur="2.6s" repeatCount="indefinite"/></path>`+gCur(275,95,{anim:'<animateTransform attributeName="transform" type="translate" values="275 95;275 20;275 20" dur="2.6s" repeatCount="indefinite"/>'})),'Press on the middle of a wire and drag. A bend point appears where you grabbed it, and the wire curves through it.')}
<ul class="gl"><li>Drag a <b>bend point</b> again to move it. Add as many as you like to route a wire around other nodes.</li><li><b>Double-click a bend point</b> to remove it.</li><li>Bend points move with the nodes when you drag them.</li></ul>
<h3>Move or unplug one end</h3>
${gFig(gBoard(560,150,gNode(30,40,120,'Number',[],[['Out','num','5',1]])+gNode(400,40,130,'Gauge',[['Value','num']],[],{h:48})+gWire(gOut(30,40,120,0),[330,120],'num',1)+gCur(330,120)+gArrow(395,80,340,112)),'Press near the end of a wire, close to its socket, and drag. That end comes loose. Drop it on another socket, or on empty board to delete the wire.')}
<p>Dragging out of an <b>input</b> that already has a wire also picks that wire up, so you can move it to a different input.</p>
<h3>Delete</h3><p>Click a wire to select it (it is highlighted), then press <span class="gkc">Delete</span> or use the Delete button in its properties. Deleting a node also deletes its wires.</p>
<h3>What the colours mean</h3>
${gFig(gBoard(560,120,gWire([20,30],[260,30],'bool')+`<text x="270" y="34" class="gs" fill="#fff">grey: off, 0 or empty</text>`+gWire([20,60],[260,60],'bool',1)+`<text x="270" y="64" class="gs" fill="#fff">coloured and glowing: on (blue on/off, orange number, green text)</text>`+gWire([20,90],[260,90],'trig')+`<text x="270" y="94" class="gs" fill="#fff">dotted: a trigger wire, flashes white when it fires</text>`),'')}`},
{id:'add',g:'Building',t:'Adding nodes quickly',b:()=>`
<table class="gtab"><tr><th>Way</th><th>How</th></tr>
<tr><td>Drag from the list</td><td>Drag a node from the left list onto the spot you want.</td></tr>
<tr><td>Click in the list</td><td>Click a node in the list and it appears in the middle of the board.</td></tr>
<tr><td>Quick add</td><td>Double-click empty board, or point at the board and press <span class="gkc">Space</span>. Type a few letters, use the arrow keys, press Enter.</td></tr>
<tr><td>Add and connect</td><td>Drag a wire out of a socket and let go on empty board. The quick-add menu shows only nodes that fit, and connects the one you pick.</td></tr>
<tr><td>Right-click</td><td>Right-click empty board and choose <b>Add node…</b></td></tr></table>
${gFig(gBoard(560,180,gNode(30,50,130,'Slider',[],[['Value','num','40',1]])+gWire(gOut(30,50,130,0),[250,90],'num',1)+`<g><rect x="250" y="70" width="200" height="98" rx="12" fill="#fbf9f4" stroke="${GZ.ln}"/><rect x="260" y="80" width="180" height="20" rx="10" fill="#fff" stroke="${GZ.ac}"/><text x="270" y="94" class="gs">gau|</text><rect x="258" y="106" width="184" height="20" rx="6" fill="${GZ.ac}"/><text x="268" y="120" class="gs" fill="#fff">◆ Gauge  ·  Value</text><text x="268" y="144" class="gs">◆ Progress Bar  ·  Value</text></g>`),'Let go of a wire on empty board, type, and pick: the new node arrives already wired.')}`},
{id:'select',g:'Building',t:'Selecting and moving',b:()=>`
${gFig(gBoard(560,170,gNode(40,30,120,'AND',[['A','bool'],['B','bool']],[['Out','bool']],{sel:1})+gNode(200,80,120,'OR',[['A','bool'],['B','bool']],[['Out','bool']],{sel:1})+gNode(400,40,120,'NOT',[['In','bool']],[['Out','bool']])+`<rect x="20" y="15" width="320" height="150" fill="#ff5b2314" stroke="${GZ.ac}" stroke-dasharray="6 4"/>`+gCur(340,160)),'Drag across empty board to draw a box. Every node it touches is selected.')}
<table class="gtab"><tr><th>Do this</th><th>To</th></tr>
<tr><td>Click a node</td><td>Select it (its properties open on the right)</td></tr>
<tr><td><span class="gkc">Shift</span> or <span class="gkc">Ctrl</span> + click</td><td>Add it to the selection, or take it out</td></tr>
<tr><td>Drag on empty board</td><td>Box-select. Hold Shift or Ctrl to add to what is already selected</td></tr>
<tr><td><span class="gkc">Ctrl</span> <span class="gkc">A</span></td><td>Select everything</td></tr>
<tr><td>Drag a selected node</td><td>Move all the selected nodes together. They snap to a 10-pixel grid</td></tr>
<tr><td>Click empty board</td><td>Select nothing</td></tr>
<tr><td><b>Select</b> button (tool bar)</td><td>Select mode: every click adds or removes a node, handy on touch screens</td></tr></table>`},
{id:'edit',g:'Building',t:'Copy, paste, undo and delete',b:()=>`
<div class="gkeys">${gFig(`<svg class="gfig" viewBox="0 0 560 140"><rect width="560" height="140" rx="12" fill="#f3f0e9"/>${gKey(20,20,'Ctrl')}${gKey(74,20,'C')}<text x="112" y="38" class="gs">copy</text>${gKey(20,60,'Ctrl')}${gKey(74,60,'V')}<text x="112" y="78" class="gs">paste at the pointer</text>${gKey(20,100,'Ctrl')}${gKey(74,100,'D')}<text x="112" y="118" class="gs">duplicate</text>${gKey(290,20,'Ctrl')}${gKey(344,20,'Z')}<text x="382" y="38" class="gs">undo</text>${gKey(290,60,'Ctrl')}${gKey(344,60,'Y')}<text x="382" y="78" class="gs">redo</text>${gKey(290,100,'Delete')}<text x="372" y="118" class="gs">delete the selection</text></svg>`,'')}</div>
<p>Copying keeps the wires between the copied nodes. Pasting puts the copy where your pointer is. Undo and redo cover every change on the board, including moving nodes and bending wires.</p>`},
{id:'nodes',g:'Building',t:'Node tricks',b:()=>`
<h3>Give a node a name</h3><p>Select it and type at the top of its properties. The name shows in its title bar, and wireless nodes list it by that name.</p>
<h3>Collapse a node</h3>
${gFig(gBoard(560,120,gNode(40,25,170,'Script',[['Run','trig'],['Reset','trig']],[['Out','text'],['Done','trig']])+gArrow(230,60,320,60)+gNode(340,40,170,'▸ Script',[],[],{h:30})+gCur(120,40,{click:1})),'Double-click a title bar to shrink the node to just its title. Double-click again to open it.')}
<h3>Hide unused inputs</h3><p>Nodes with many inputs show a small <b>▾</b> button in the title bar. Click it to hide every input that has no wire, and click <b>▸</b> to show them again. Hidden inputs still use their settings from the properties panel.</p>
<h3>Switch a node off</h3>
${gFig(gBoard(560,110,gNode(40,25,150,'Clock',[['Interval','num','1']],[['Tick','trig']],{off:1,op:.55})+`<g><rect x="260" y="20" width="160" height="80" rx="10" fill="#fbf9f4" stroke="${GZ.ln}"/><text x="272" y="40" class="gt">Clock</text><text x="272" y="62" class="gs">Duplicate</text><rect x="266" y="70" width="148" height="20" rx="6" fill="${GZ.ac}"/><text x="272" y="84" class="gs" fill="#fff">Disable</text></g>`+gCur(330,86,{click:1})),'Right-click a node and choose Disable. It stops working and shows OFF, but keeps its wires. Enable brings it back.')}
<h3>Fire a trigger by hand</h3><p>Every trigger input has a <b>▶ Fire now</b> button in the properties panel, so you can test part of a machine without building the button for it.</p>
<h3>Right-click menu</h3><p>Right-click a node for Duplicate, Collapse, Disable, Make chip and Delete. Right-click empty board for Add node, Paste, Add region and Fit view.</p>`},
{id:'regions',g:'Building',t:'Regions: group and label areas',b:()=>`
<p>A <b>region</b> is a coloured frame with a title. Regions don't change how the machine works. They keep big boards tidy and explain what each part does.</p>
<h3>Add a region</h3><p>Right-click empty board and choose <b>Add region</b>, or find <b>Region</b> in the node list. Select it to change its title and colour.</p>
<h3>Drag the title to move everything inside</h3>
${gFig(gBoard(560,190,`<g>${'<animateTransform attributeName="transform" type="translate" values="0 0;120 10;120 10;0 0" keyTimes="0;.45;.8;1" dur="3.4s" repeatCount="indefinite"/>'}${gReg(30,40,260,130,'Scoring','#44c479')}${gNode(45,65,105,'Goal',[],[['Hit','trig']],{h:48})+gNode(175,95,100,'Counter',[['Inc','trig']],[['Value','num','3']],{h:68})}${gCur(80,30)}</g>`+gNode(430,40,110,'Lamp',[['On','bool']],[],{h:48})),'Drag a region by its title tab. Every node that sits completely inside the frame moves with it, wires and bend points included.')}
<div class="gtip"><b>Inside means fully inside.</b> A node that sticks out over the edge stays where it is. Resize the region first so it covers the whole node.</div>
<h3>Resize</h3><p>Drag the small striped corner at the bottom right. Resizing never moves nodes.</p>`},
{id:'props',g:'Building',t:'The properties panel',b:()=>`
${gFig(`<svg class="gfig" viewBox="0 0 560 250"><rect width="560" height="250" rx="12" fill="${GZ.st}"/><rect x="300" y="10" width="250" height="230" rx="12" fill="#f3f0e9"/>
<text x="314" y="32" class="gs" fill="${GZ.dim}">Logic</text><rect x="312" y="38" width="226" height="26" rx="8" fill="#fff" stroke="${GZ.ln}"/><text x="322" y="56" class="gt">Main counter</text>
<text x="314" y="80" class="gs" fill="${GZ.dim}">Node type: <tspan font-weight="700" fill="${GZ.ink}">Counter</tspan></text><text x="314" y="100" class="gs">Wireless ID</text><rect x="390" y="88" width="110" height="18" rx="6" fill="#fff" stroke="${GZ.ln}"/><text x="398" y="101" class="gm">COUNTER-K3F9</text>
<text x="314" y="128" class="gt">Inputs</text><text x="318" y="150" class="gs">▶ Inc</text><rect x="420" y="138" width="118" height="18" rx="6" fill="${GZ.ink}"/><text x="479" y="151" class="gs" fill="#fff" text-anchor="middle">▶ Fire now</text>
<text x="318" y="174" class="gs">◆ Step</text><rect x="420" y="162" width="118" height="18" rx="6" fill="#fff" stroke="${GZ.ln}"/><text x="428" y="175" class="gs">1</text>
<text x="318" y="198" class="gs">◆ Max</text><text x="420" y="198" class="gs" fill="${GZ.dim}">wired · now 50</text>
<text x="318" y="222" class="gs" fill="${GZ.dim}">▸ All properties of this node</text>
${gNote(20,40,'name it here',{w:110})}${gArrow(130,52,300,52)}${gNote(20,88,'its unique ID',{w:110})}${gArrow(130,100,300,100)}${gNote(20,140,'test a trigger',{w:110})}${gArrow(130,152,300,152)}${gNote(20,188,'wired: shows live value',{w:170})}${gArrow(190,200,300,200)}</svg>`,'')}
<ul class="gl"><li><b>Every property is also a socket.</b> Anything you can type in the panel (a button's colour, a clock's speed, a label's text) can be driven by a wire instead. Once wired, the panel shows <i>wired · now …</i> with the live value.</li>
<li><b>Settings</b> (when a node has them) change the node's shape, such as how many inputs a Data Display has.</li>
<li><b>Stored values</b> (Counter value, a Clock's tick count, a Thermometer's temperature) are shown live and can be typed over while the machine runs.</li>
<li>Hover any property name for a short explanation. Turn this on or off with <b>Tooltips</b> in the tool bar.</li></ul>`},
{id:'chips',g:'Advanced',t:'Chips: build your own nodes',b:()=>`
<p>A <b>chip</b> packs a group of nodes into one node you can reuse, like a component.</p>
${gFig(gBoard(560,190,gReg(20,30,250,140,'selected','#ff5b23')+gNode(35,50,100,'XOR',[['A','bool'],['B','bool']],[['Out','bool']],{h:72})+gNode(150,100,100,'AND',[['A','bool'],['B','bool']],[['Out','bool']],{h:72})+gArrow(285,100,340,100)+`<text x="290" y="88" class="gs" fill="#fff">Ctrl G</text>`+gNode(360,60,170,'Half adder',[['A','bool'],['B','bool']],[['Sum','bool'],['Carry','bool']],{dotc:GZ.t.ui})),'Select some nodes and press Make chip (or Ctrl G). Wires that crossed the edge of the selection become the chip\'s sockets.')}
<ol class="gsteps"><li>Select the nodes you want inside the chip.</li><li>Press <b>Make chip</b> in the tool bar, or <span class="gkc">Ctrl</span> <span class="gkc">G</span>.</li><li>Rename it in the properties panel. Your chips appear in the <b>Chips</b> group of the node list, ready to drop in again.</li><li>Press <b>Open chip</b> to edit what's inside. Every copy updates. Add <b>Chip Input</b> and <b>Chip Output</b> nodes to give it more sockets. Press <b>Back to main board</b> when done.</li></ol>
<p>Chips can contain other chips, so you can build an adder, then a register, then a whole CPU.</p>`},
{id:'wireless',g:'Advanced',t:'Wireless: IDs, Transmitters and the Property Editor',b:()=>`
<p>Every node has a unique <b>Wireless ID</b> (such as <code>LAMP-K3F9</code>), shown at the top of its properties. Wireless nodes use it to reach another node with no wire. You can change the ID, and <b>Set to default</b> puts it back.</p>
<h3>Transmitter → Receiver</h3>
${gFig(gBoard(560,160,gNode(30,40,180,'Transmitter',[['Send','trig'],['Send to','text','RADIORX-W2'],['Value','any','7']],[['Sent','trig']])+gNode(360,40,170,'Receiver',[['Listen to','text']],[['Value','any','7',1],['Received','trig']])+`<g fill="none" stroke="${GZ.ac}" stroke-width="2.5" opacity=".8"><path d="M230 70q10 10 0 20"><animate attributeName="opacity" values="0;1;0" dur="1.2s" repeatCount="indefinite"/></path><path d="M246 62q18 18 0 36"><animate attributeName="opacity" values="0;1;0" dur="1.2s" begin=".2s" repeatCount="indefinite"/></path><path d="M262 54q26 26 0 52"><animate attributeName="opacity" values="0;1;0" dur="1.2s" begin=".4s" repeatCount="indefinite"/></path></g>`),'Pick the Receiver in the Transmitter\'s Send to list. When Send fires, the Receiver\'s Value changes and Received fires.')}
<p>The Receiver can instead pick a Transmitter in <b>Listen to</b>. <b>Channel</b> is an optional name for one-to-many: every Receiver with the same channel hears the Transmitter.</p>
<h3>Property Editor</h3>
<ol class="gsteps"><li><b>Node to change:</b> pick it from the list. Hover an entry and that node lights up on the board.</li><li><b>Property:</b> pick it. The list shows every property with its type and current value.</li><li><b>New value:</b> the box matches the property (On/Off, a number, a colour or a list of choices).</li><li>Fire <b>Apply</b>, or switch on <b>Live input</b> so every change to New value is sent at once.</li></ol>
${gFig(gBoard(560,150,gNode(20,40,120,'Lever',[],[['On','bool','on',1]],{h:48})+gWire(gOut(20,40,120,0),gIn(200,30,1),'bool',1)+gNode(200,30,180,'Property Editor',[['Apply','trig'],['New value','any','on',1],['Live input','bool','on']],[['Applied','trig']])+gNode(440,40,100,'Lamp',[['On','bool']],[],{h:48,extra:`<circle cx="520" cy="58" r="8" fill="#ffd84a"/>`})+`<path d="M380 60 Q 410 40 440 60" stroke="${GZ.ac}" stroke-width="2" stroke-dasharray="4 4" fill="none"/>`),'With Live input on, wiring a Lever into New value switches the Lamp directly.')}
<p><b>Send value</b> is a second input that applies whatever arrives right away, but only if it is the right type. Wrong data is refused, <b>Wrong type</b> fires and <b>Problem</b> says why. The <b>Property Reader</b> works the other way round: pick a node and a property, and Value always holds it.</p>`},
{id:'display',g:'Advanced',t:'The Display and UI nodes',b:()=>`
<p>Nodes in the <b>UI</b> group (Button, Label, Slider, Text Box and more) appear on the <b>Display</b>, a separate screen. Open it with <b>Display</b> in the top bar.</p>
<table class="gtab"><tr><th>Display button</th><th>What it does</th></tr><tr><td>Arrange</td><td>Drag things on the Display to place them exactly.</td></tr><tr><td>Keys</td><td>Sends your keyboard to On Key nodes, for games. Esc turns it off.</td></tr><tr><td>Pop out</td><td>Moves the Display into its own window, which you can put on another monitor. Dragging the Display's title bar past the edge of the app does the same. Devices work this way too: drag a lamp, screen, button or dial off the edge, or right-click it and choose Open in its own window. Its wires keep working, and a dashed placeholder marks its spot on the board.</td></tr><tr><td>Expand</td><td>Makes the Display fill the board area.</td></tr></table>
<p>To group UI nodes, wire their violet <b>UI</b> output into a <b>UI Composer</b>'s Panel input and set its layout to row, column or grid. Composers can go inside other Composers.</p>
<p>Devices (Lamp, Lever, Door, Fan, Gauge…) are different: they live on the board itself, not on the Display, and the World group adds physics such as balls, platforms and conveyors. In Play mode the board becomes the game screen.</p>`},
{id:'world',g:'Advanced',t:'Devices, the world and the game kit',b:()=>`
<ul class="gl"><li><b>Devices</b> (Lamp, Lever, Door, Fan…) are real objects: their body appears on the board and works there, not on the Display.</li><li><b>Lamps really shine.</b> Light Sensors in range see them, and doors and platforms cast shadows.</li><li><b>Droppers</b> make balls and crates that fall, roll and bounce. Grab any ball with the mouse and throw it while the machine runs.</li><li>The <b>Game kit</b> adds a Player you steer with the arrow keys, plus Coins, Spikes, Patrollers, Checkpoints and a Goal Flag. Press <b>Play</b> to hide the wiring and play.</li></ul>
<p>Open <b>Projects → Examples</b> to see each of these working.</p>`},
{id:'projects',g:'Advanced',t:'Projects, saving and sharing',b:()=>`
<ul class="gl"><li>The board <b>saves itself</b> as you work. Reopening the app brings it back.</li><li><b>Projects → Save</b> keeps a named copy. Load it again from the same window.</li><li><b>Export</b> gives you text you can keep or send to someone. <b>Import</b> loads such text. In the desktop app you can also save to and open files.</li><li><b>Examples</b> are ready-made machines to explore and take apart.</li></ul>
<div class="gtip"><b>Careful with keys:</b> a Web Request node saves its API key inside the project. Remove it before you export a project to share.</div>`},
{id:'challenges',g:'Advanced',t:'Challenges',b:()=>`
<p><b>Challenges</b> (top bar) are 97 puzzles from your first wire to a 2-bit multiplier. Each one is set in its own scene, such as a bank vault, a railway or a launch pad.</p>
<ol class="gsteps"><li>Read the one-line goal, or press <b>▶ Show me the goal</b> to watch the scene act it out.</li><li>Build between the themed test inputs (left) and outputs (right). Click things in the scene to try your circuit.</li><li>Press <b>Check my circuit</b>. The scene replays every test with a green or red frame.</li></ol>
<p>Badges tell you the kind of puzzle: Complete it, Fix the bug, Real device, Efficiency (fewest nodes), Gate limit (only some gates allowed) and Memory &amp; time.</p>`},
{id:'keys',g:'Reference',t:'Keyboard and mouse cheat sheet',b:()=>`
<table class="gtab"><tr><th>Mouse</th><th></th></tr>
<tr><td>Drag empty board</td><td>Box-select</td></tr><tr><td>Right or middle drag</td><td>Pan the board</td></tr><tr><td>Wheel</td><td>Zoom at the pointer</td></tr><tr><td>Right-click</td><td>Menu for a node, or for the board</td></tr>
<tr><td>Double-click empty board</td><td>Quick add</td></tr><tr><td>Double-click a title</td><td>Collapse or expand the node</td></tr><tr><td>Drag the middle of a wire</td><td>Add a bend point</td></tr><tr><td>Double-click a bend point</td><td>Remove it</td></tr><tr><td>Drag a region's title</td><td>Move the region and the nodes inside</td></tr></table>
<table class="gtab"><tr><th>Keys</th><th></th></tr>
<tr><td><span class="gkc">Space</span></td><td>Quick add at the pointer</td></tr><tr><td><span class="gkc">F</span></td><td>Fit everything in view</td></tr><tr><td><span class="gkc">Delete</span></td><td>Delete the selection</td></tr><tr><td><span class="gkc">Ctrl</span> <span class="gkc">C</span> / <span class="gkc">V</span> / <span class="gkc">D</span></td><td>Copy, paste at the pointer, duplicate</td></tr>
<tr><td><span class="gkc">Ctrl</span> <span class="gkc">Z</span> / <span class="gkc">Y</span></td><td>Undo, redo</td></tr><tr><td><span class="gkc">Ctrl</span> <span class="gkc">A</span></td><td>Select all</td></tr><tr><td><span class="gkc">Ctrl</span> <span class="gkc">G</span></td><td>Make a chip</td></tr><tr><td><span class="gkc">Esc</span></td><td>Close menus, or pause and open the menu</td></tr></table>`},
{id:'touch',g:'Reference',t:'Touch screens and phones',b:()=>`
<table class="gtab"><tr><th>Gesture</th><th></th></tr><tr><td>One finger on empty board</td><td>Pan</td></tr><tr><td>Two-finger pinch</td><td>Zoom</td></tr><tr><td>Tap a socket, then tap another</td><td>Connect them (tap-to-wire)</td></tr><tr><td>Long-press</td><td>The right-click menu</td></tr><tr><td>Double-tap a title</td><td>Open the node's properties</td></tr><tr><td>Double-tap empty board</td><td>Quick add</td></tr><tr><td><b>Select</b> button</td><td>Tap nodes to pick several</td></tr></table>
<p>In Play mode an on-screen game pad appears for the Player.</p>`},
{id:'settings',g:'Reference',t:'Settings and themes',b:()=>`
<p><b>Settings</b> (top right) changes the look. <b>Studio</b> is the default, used in every picture in this guide. There are also Studio Night, Glass, Playground, Synthwave, Blueprint, Workbench and Terminal. Themes only change colours: your machines work the same.</p>
<p><b>Tooltips on/off</b> in the tool bar turns the hover explanations on sockets and properties on or off.</p>`},
];
// --- the window
let guideCur='start';
function guideOpen(id){if(id)guideCur=id;let el=$('#guide');if(!el){el=document.createElement('div');el.id='guide';el.innerHTML=`<div class="gw" role="dialog" aria-label="Guide"><div class="gside"><div class="ghd"><b>Guide</b><button class="gx" data-gx aria-label="Close">✕</button></div><input class="gq" placeholder="Search the guide…" spellcheck="false"><nav class="gnav"></nav></div><article class="gpage"></article></div>`;document.body.appendChild(el);
  el.addEventListener('click',e=>{if(e.target===el||e.target.closest('[data-gx]')){guideClose();return;}const a=e.target.closest('[data-gp]');if(a){e.preventDefault();guideShow(a.dataset.gp);}});
  el.addEventListener('pointerdown',e=>e.stopPropagation());el.addEventListener('keydown',e=>{e.stopPropagation();if(e.key==='Escape')guideClose();});
  el.querySelector('.gq').addEventListener('input',e=>guideNav(e.target.value));}
 el.hidden=false;guideNav('');guideShow(guideCur);setTimeout(()=>el.querySelector('.gq').focus(),30);}
function guideClose(){const el=$('#guide');if(el)el.hidden=true;}
const gText=p=>(p.t+' '+p.b().replace(/<svg[\s\S]*?<\/svg>/g,' ').replace(/<[^>]+>/g,' ')).toLowerCase();
function guideNav(q){q=q.trim().toLowerCase();const nav=$('#guide .gnav');const hits=GUIDE.filter(p=>!q||gText(p).includes(q));let h='',g='';
 for(const p of hits){if(p.g!==g){g=p.g;h+=`<div class="gng">${esc(g)}</div>`;}h+=`<a data-gp="${p.id}" class="${p.id===guideCur?'on':''}">${esc(p.t)}</a>`;}
 nav.innerHTML=h||'<p class="gnone">Nothing matches. Try another word.</p>';if(q&&hits.length&&!hits.some(p=>p.id===guideCur))guideShow(hits[0].id,q);}
function guideShow(id,q){const p=GUIDE.find(x=>x.id===id)||GUIDE[0];guideCur=p.id;const i=GUIDE.indexOf(p),pv=GUIDE[i-1],nx=GUIDE[i+1];
 const pg=$('#guide .gpage');pg.innerHTML=`<div class="gcrumb">${esc(p.g)}</div><h2>${esc(p.t)}</h2>${p.b()}<div class="gpn">${pv?`<a data-gp="${pv.id}">← ${esc(pv.t)}</a>`:'<span></span>'}${nx?`<a data-gp="${nx.id}">${esc(nx.t)} →</a>`:''}</div>`;pg.scrollTop=0;
 $('#guide .gnav').querySelectorAll('a').forEach(a=>a.classList.toggle('on',a.dataset.gp===p.id));}

$("#bGuide").onclick=()=>guideOpen();
let init=null;try{init=JSON.parse(localStorage.getItem(KEY));}catch(e){}
if((PR.tv|0)<6){if(init&&init.name==='Ball Sorting Factory'){const s=slots();if(!s['Ball Sorting Factory (your copy)'])s['Ball Sorting Factory (your copy)']=init;setSlots(s);init=null;}PR.tv=6;}
placeDisp();setTT();
loadProject(init&&init.g?init:EX.hello.make());
if(DESK&&DESK.applyUpdate)setTimeout(()=>DESK.checkUpdates().then(r=>{if(r&&r.newer)toast(r.inApp?`Update v${r.latest} is ready. Press Esc → Check for updates → Update now.`:`Version ${r.latest} is out. Press Esc → Check for updates.`);}).catch(()=>{}),4000);
new ResizeObserver(()=>setView()).observe(stage);
requestAnimationFrame(loop);
window.__sf={devPop,devBack,POPD,get drag(){return drag},D,WLD,get P(){return P},get root(){return root},W,loadProject,EX,fire,get,pull,bump,rebuild,makeChip,sel,openChip,closeChip,get G(){return G},CHAL,startChal,runChal,chList,renderInsp,guideOpen,scSVG,scGoal,get scPlay(){return scPlay}};
}
