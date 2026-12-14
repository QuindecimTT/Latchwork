const {app,BrowserWindow,Menu}=require('electron');
function win(){const w=new BrowserWindow({width:1440,height:900,minWidth:800,minHeight:560,backgroundColor:'#0b0f11',title:'Signal Foundry',autoHideMenuBar:true,webPreferences:{contextIsolation:true,sandbox:true}});
 Menu.setApplicationMenu(null);w.loadFile('index.html');
 w.webContents.setWindowOpenHandler(({url})=>{require('electron').shell.openExternal(url);return{action:'deny'}});}
app.whenReady().then(win);app.on('window-all-closed',()=>app.quit());
