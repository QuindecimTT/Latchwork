const {contextBridge,ipcRenderer}=require('electron');
const call=(c,...a)=>ipcRenderer.invoke(c,...a);
contextBridge.exposeInMainWorld('sfDesktop',{
 version:()=>call('sf:version'),
 saveProject:(name,json)=>call('sf:save',name,json),
 listProjects:()=>call('sf:list'),
 readProject:file=>call('sf:read',file),
 openFolder:()=>call('sf:folder'),
 checkUpdates:()=>call('sf:update'),
 applyUpdate:()=>call('sf:apply'),
 openLink:url=>call('sf:open',url),
 http:req=>call('sf:http',req),
 quit:()=>call('sf:quit')});
