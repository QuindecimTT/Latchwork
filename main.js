const {app,BrowserWindow,Menu,ipcMain,shell,net}=require('electron');
const path=require('path'),fs=require('fs');
const crypto=require('crypto');
const REPO='QuindecimTT/Signal-Foundry';
const SHELL='2.5.0'; // version of this desktop wrapper's features; game updates that need a newer wrapper ask for a new .exe
const gameRoot=()=>path.join(app.getPath('userData'),'game');
const curFile=()=>path.join(gameRoot(),'current.json');
function installed(){try{const c=JSON.parse(fs.readFileSync(curFile(),'utf8'));const dir=path.join(gameRoot(),path.basename(String(c.version)));if(newer(c.version,app.getVersion())&&fs.existsSync(path.join(dir,'index.html'))&&fs.existsSync(path.join(dir,'app.js')))return{version:String(c.version),index:path.join(dir,'index.html')};}catch(e){}return null;}
const gameVersion=()=>{const i=installed();return i?i.version:app.getVersion();};
const gameIndex=()=>{const i=installed();return i?i.index:path.join(__dirname,'index.html');};
let mainWin=null;
async function latestRelease(){const r=await net.fetch(`https://api.github.com/repos/${REPO}/releases/latest`,{headers:{'User-Agent':'SignalFoundry-Updater','Accept':'application/vnd.github+json'}});if(r.status===404)return null;if(!r.ok)throw new Error('GitHub answered '+r.status);return r.json();}
async function getBuf(url){const r=await net.fetch(url,{headers:{'User-Agent':'SignalFoundry-Updater'}});if(!r.ok)throw new Error('Download failed ('+r.status+')');return Buffer.from(await r.arrayBuffer());}
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const RELEASES=`https://github.com/${REPO}/releases`;
const saveDir=()=>{const d=path.join(app.getPath('documents'),'Signal Foundry');fs.mkdirSync(d,{recursive:true});return d;};
const safeName=n=>String(n||'My machine').replace(/[<>:"/\\|?*\x00-\x1f]/g,'').replace(/[. ]+$/,'').trim().slice(0,80)||'My machine';
const newer=(a,b)=>{const pa=String(a).replace(/^v/,'').split('.').map(x=>parseInt(x)||0),pb=String(b).replace(/^v/,'').split('.').map(x=>parseInt(x)||0);for(let i=0;i<3;i++){if((pa[i]||0)!==(pb[i]||0))return(pa[i]||0)>(pb[i]||0);}return false;};

ipcMain.handle('sf:version',()=>gameVersion());
ipcMain.handle('sf:save',(e,name,json)=>{JSON.parse(json);const f=path.join(saveDir(),safeName(name)+'.sfproj');fs.writeFileSync(f,json,'utf8');return f;});
ipcMain.handle('sf:list',()=>fs.readdirSync(saveDir()).filter(f=>f.toLowerCase().endsWith('.sfproj')).map(f=>({file:f,name:f.slice(0,-7),time:fs.statSync(path.join(saveDir(),f)).mtimeMs})).sort((a,b)=>b.time-a.time));
ipcMain.handle('sf:read',(e,file)=>fs.readFileSync(path.join(saveDir(),path.basename(String(file))),'utf8'));
ipcMain.handle('sf:folder',async()=>{const d=saveDir();const err=await shell.openPath(d);return err?{error:err,path:d}:{path:d};});
ipcMain.handle('sf:update',async()=>{const current=gameVersion();
 try{const j=await latestRelease();if(!j)return{current,none:true};
  const exe=(j.assets||[]).find(a=>/\.exe$/i.test(a.name)),man=(j.assets||[]).find(a=>a.name==='game.json');let inApp=false,needExe=false;
  if(man){try{const m=JSON.parse((await getBuf(man.browser_download_url)).toString('utf8'));needExe=newer(m.shell||'0',SHELL);inApp=!needExe;}catch(e){}}
  return{current,latest:String(j.tag_name||'').replace(/^v/,''),newer:newer(j.tag_name,current),inApp,needExe,page:j.html_url,exe:exe?exe.browser_download_url:null};}
 catch(err){return{current,error:'Could not reach GitHub. Check your internet connection.'};}});
ipcMain.handle('sf:apply',async()=>{try{const j=await latestRelease();if(!j)return{error:'No release found.'};const ver=String(j.tag_name||'').replace(/^v/,'');
  if(!/^[0-9]+\.[0-9]+\.[0-9]+$/.test(ver))return{error:'Unexpected release name.'};if(!newer(ver,gameVersion()))return{error:'Already up to date.'};
  const A=n=>(j.assets||[]).find(a=>a.name===n);if(!A('game.json')||!A('index.html')||!A('app.js'))return{error:'This release has no game files. Download the .exe instead.'};
  const m=JSON.parse((await getBuf(A('game.json').browser_download_url)).toString('utf8'));if(newer(m.shell||'0',SHELL))return{error:'This update needs the new .exe.'};
  const dir=path.join(gameRoot(),ver);fs.mkdirSync(dir,{recursive:true});
  for(const f of ['index.html','app.js']){const b=await getBuf(A(f).browser_download_url);if(!m.files||sha(b)!==m.files[f])return{error:'Downloaded file '+f+' did not match its checksum. Nothing was changed.'};fs.writeFileSync(path.join(dir,f),b);}
  fs.writeFileSync(curFile(),JSON.stringify({version:ver}));
  setTimeout(()=>{if(mainWin&&!mainWin.isDestroyed())mainWin.loadFile(gameIndex());},300);return{ok:true,version:ver};}
 catch(err){return{error:'Update failed: '+(err&&err.message||err)};}});
ipcMain.handle('sf:open',(e,url)=>{url=String(url);if(url.startsWith(`https://github.com/${REPO}/`))shell.openExternal(url);});
ipcMain.handle('sf:quit',()=>app.quit());

function win(){const w=new BrowserWindow({width:1440,height:900,minWidth:800,minHeight:560,backgroundColor:'#1d1c1a',title:'Signal Foundry',autoHideMenuBar:true,
  webPreferences:{contextIsolation:true,sandbox:true,preload:path.join(__dirname,'preload.js')}});
 mainWin=w;Menu.setApplicationMenu(null);w.loadFile(gameIndex());
 w.webContents.on('did-fail-load',()=>{const b=path.join(__dirname,'index.html');if(gameIndex()!==b){try{fs.unlinkSync(curFile());}catch(e){}w.loadFile(b);}});
 w.webContents.setWindowOpenHandler(({url})=>{if(url.startsWith('https://'))shell.openExternal(url);return{action:'deny'}});}
if(process.platform==='win32')app.setAppUserModelId('com.signalfoundry.game');
app.whenReady().then(win);app.on('window-all-closed',()=>app.quit());
