const fs = require('node:fs'), katex = require('katex')
const read = p => fs.readFileSync(p,'utf8')
const put = (file,text) => fs.writeFileSync('dist/'+file,text)
fs.mkdirSync('dist/fonts',{recursive:true})
const pkg = 'node_modules/katex/'
for(const font of fs.readdirSync(pkg+'dist/fonts').filter(x=>x.endsWith('.woff2')))
  fs.copyFileSync(pkg+'dist/fonts/'+font,'dist/fonts/'+font)
put('katex.min.css',read(pkg+'dist/katex.min.css').replace(/,url\([^)]*\.woff\).*?format\(\x22?truetype\x22?\)/g,''))
put('KaTeX-LICENSE.txt',read(pkg+'LICENSE'))
for(const path of ['paper.css','figures.js','og.png']) fs.copyFileSync(path,'dist/'+path)
fs.copyFileSync('og.png','dist/pi-tower.png')
const escape = s => s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;')
const math = s => katex.renderToString(s,{strict:'error'})
const repo = 'https://github.com/Kuberwastaken/pitower'
for (const name of ['PiTower','PiTowerUnconditional']){
  const file=name+'.lean', source=read('../'+file)
  put(file,source)
  let comment=false
  const lines=source.trimEnd().split('\n').map((line,i)=>{
    if(line.startsWith('/-')) comment=true
    let body=escape(line)
    if(comment||line.startsWith('--')) body='<i>'+body+'</i>'
    else body=body.replace(/\b(theorem|import|namespace|end|def|by|have|let|exact|intro|refine|noncomputable)\b/g,'<b>$1</b>')
    if(line.includes('-/')) comment=false
    const id=line.match(/^theorem (\w+)/)?.[1]
    return '<span class="row" id="L'+(i+1)+'"><a href="#L'+(i+1)+'">'+(i+1)+'</a><span '+(id?'id="'+id+'"':'')+'>'+body+'</span></span>'
  }).join('')
  put(file+'.html','<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+file+' · PiTower</title><link rel="stylesheet" href="katex.min.css"><link rel="stylesheet" href="paper.css"><main class="source"><nav><a href="./">← Paper</a><a href="'+file+'" download>Download</a><a href="'+repo+'/blob/main/'+file+'">GitHub ↗</a></nav><h2>'+file+'</h2><p>'+(name==='PiTower'?'The checked implication, assuming Schanuel.':'Optional upstream import. Signature tested only.')+'</p><pre>'+lines+'</pre></main></html>')
}
put('index.html',read('paper.html').replace(/\$([^$\n]+)\$/g,(_,tex)=>math(tex)).replaceAll('@repo',repo))
