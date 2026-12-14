const {app,BrowserWindow,Menu,ipcMain,shell,net}=require('electron');
const path=require('path'),fs=require('fs');
const REPO='QuindecimTT/Signal-Foundry';
const RELEASES=`https://github.com/${REPO}/releases`;
const saveDir=()=>{const d=path.join(app.getPath('documents'),'Signal Foundry');fs.mkdirSync(d,{recursive:true});return d;};
const safeName=n=>String(n||'My machine').replace(/[<>:"/\\|?*\x00-\x1f]/g,'').replace(/[. ]+$/,'').trim().slice(0,80)||'My machine';
const newer=(a,b)=>{const pa=String(a).replace(/^v/,'').split('.').map(x=>parseInt(x)||0),pb=String(b).replace(/^v/,'').split('.').map(x=>parseInt(x)||0);for(let i=0;i<3;i++){if((pa[i]||0)!==(pb[i]||0))return(pa[i]||0)>(pb[i]||0);}return false;};

ipcMain.handle('sf:version',()=>app.getVersion());
ipcMain.handle('sf:save',(e,name,json)=>{JSON.parse(json);const f=path.join(saveDir(),safeName(name)+'.sfproj');fs.writeFileSync(f,json,'utf8');return f;});
ipcMain.handle('sf:list',()=>fs.readdirSync(saveDir()).filter(f=>f.toLowerCase().endsWith('.sfproj')).map(f=>({file:f,name:f.slice(0,-7),time:fs.statSync(path.join(saveDir(),f)).mtimeMs})).sort((a,b)=>b.time-a.time));
ipcMain.handle('sf:read',(e,file)=>fs.readFileSync(path.join(saveDir(),path.basename(String(file))),'utf8'));
ipcMain.handle('sf:folder',async()=>{const d=saveDir();const err=await shell.openPath(d);return err?{error:err,path:d}:{path:d};});
ipcMain.handle('sf:update',async()=>{const current=app.getVersion();
 try{const r=await net.fetch(`https://api.github.com/repos/${REPO}/releases/latest`,{headers:{'User-Agent':'SignalFoundry-Updater','Accept':'application/vnd.github+json'}});
  if(r.status===404)return{current,none:true};if(!r.ok)return{current,error:'GitHub answered '+r.status};
  const j=await r.json();const exe=(j.assets||[]).find(a=>/\.exe$/i.test(a.name));
  return{current,latest:String(j.tag_name||'').replace(/^v/,''),newer:newer(j.tag_name,current),page:j.html_url,exe:exe?exe.browser_download_url:null};}
 catch(err){return{current,error:'Could not reach GitHub. Check your internet connection.'};}});
ipcMain.handle('sf:open',(e,url)=>{url=String(url);if(url.startsWith(`https://github.com/${REPO}/`))shell.openExternal(url);});
ipcMain.handle('sf:quit',()=>app.quit());

function win(){const w=new BrowserWindow({width:1440,height:900,minWidth:800,minHeight:560,backgroundColor:'#0b0f11',title:'Signal Foundry',autoHideMenuBar:true,
  webPreferences:{contextIsolation:true,sandbox:true,preload:path.join(__dirname,'preload.js')}});
 Menu.setApplicationMenu(null);w.loadFile('index.html');
 w.webContents.setWindowOpenHandler(({url})=>{if(url.startsWith('https://'))shell.openExternal(url);return{action:'deny'}});}
app.whenReady().then(win);app.on('window-all-closed',()=>app.quit());
