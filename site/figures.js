const find = id => document.getElementById(id)
const rows = [
  ['3','.14159265…','1 digit','The first tower is π. The decimal point comes immediately after the 3.'],
  ['36','.4621596…','2 digits','The second tower is π raised to π. Two digits suffice to reach the decimal point.'],
  ['1340164','.297…','19 digits','The third tower begins 1340164. The ribbon skips twelve more digits before the decimal point.'],
  ['9080222','.?','666,262,452,970,848,504 digits',find('caption').textContent]
]
function draw(h) {
  const [start,end,count,caption]=rows[h-1]
  for(const [id,value] of Object.entries({start,end,count,caption}))find(id).textContent=value
  const left= h<3 ? 310:196, right=[655,655,535,603][h-1]
  let paths=''
  for(let j=0;j<=64;j++){
    const v=j/32-1
    let d=''
    for(let k=0;k<=160;k++){
      const t=k/160, a=Math.PI*t
      const x=left+(right-left)*t
      const y=90+Math.sin(a)*(20*Math.cos(2*a)+43*v*Math.cos((h+1)*a+v*1.65))+v*8
      d+=(k?'L':'M')+x.toFixed(1)+' '+y.toFixed(1)
    }
    paths+='<path stroke="'+(j%9===0?'#bb3211':'#1045b3')+'" d="'+d+'"/>'
  }
  find('ink').innerHTML='<g fill="none" stroke-width=".72" opacity=".86">'+paths+'</g>'
  const edge=[34,58,548,618][h-1]
  find('scale').querySelector('svg>path').setAttribute('d','M11 143v7H'+edge+'v-7')
  find('count').setAttribute('x',h<3?72:(edge+11)/2)
  if(h<3){
    find('ink').setAttribute('opacity','.85')
    find('end').setAttribute('x',h===1?34:58)
    find('end').setAttribute('text-anchor','start')
  } else {
    find('ink').setAttribute('opacity','1')
    find('end').setAttribute('x',664)
    find('end').setAttribute('text-anchor','end')
  }
}
function stage(h) {
  document.querySelectorAll('.map div').forEach((el,i)=>{el.hidden=i>h;el.style.color=i===h?'var(--blue)':''})
  find('stage').textContent=(h+1)+' inputs force '+(h+1)+' independent generators. The last is the '+['first','second','third','fourth'][h-1]+' tower.'
}
for(const [id,update] of [['scale',draw],['diagram',stage]]){
  const buttons=find(id).querySelectorAll('button')
  buttons.forEach((button,i)=>{
    button.setAttribute('aria-pressed',i===3)
    button.onclick=()=>{
      buttons.forEach(b=>b.setAttribute('aria-pressed',b===button))
      update(i+1)
    }
  })
}
draw(4)

