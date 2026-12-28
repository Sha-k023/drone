const $=id=>document.getElementById(id);
// 座標は元の街（0〜127）を中央に残し、四方にOマスずつ広げる
const W=256,O=64,H=80,world=new Uint8Array(W*H*W);
const idx=(x,y,z)=>x+O+W*(z+O+W*y);
const mod=(v,n)=>(v%n+n)%n;
const inside=(x,y,z)=>x>=-O&&y>=0&&z>=-O&&x<W-O&&y<H&&z<W-O;
const get=(x,y,z)=>inside(x,y,z)?world[idx(x,y,z)]:0;
const lampAt=new Map();let lampMoved=false; // 非常灯の位置（周りを照らす）
let shoreDirty=true; // 水面の高さの地形が変わった
const set=(x,y,z,v)=>{
  if(!inside(x,y,z))return;
  if(y==1)shoreDirty=true;
  const i=idx(x,y,z);
  if((world[i]==6)!=(v==6)){v==6?lampAt.set(i,[x+.5,y+.5,z+.5]):lampAt.delete(i);lampMoved=true}
  world[i]=v;
};
const NAMES=['舗装','コンクリ','瓦礫','錆鉄','ツタ','非常灯','ガラス','レンガ','白タイル','鉄骨'];
const COLORS=[0x5f5b58,0xaca394,0x7d6b59,0xa84f30,0x61783a,0xffa640,0x6f8ea0,0x9a5140,0xcfc8ba,0x4c4b55];
// ホットバー：5枠。中身は {t:ブロック番号, n:個数}、空は null
const SLOTS=5,STACK=64,bag=Array(SLOTS).fill(null);let sel=0;
function give(t){ // 同じ種類の枠に重ね、なければ左の空き枠へ。満杯なら false
  let i=bag.findIndex(s=>s&&s.t==t&&s.n<STACK);
  if(i<0){i=bag.indexOf(null);if(i<0)return false;bag[i]={t,n:0}}
  bag[i].n++;return true;
}
function take(){if(!--bag[sel].n)bag[sel]=null}

// 廃都の生成
const rand=(x,y,z)=>{const v=Math.sin(x*12.9+y*78.2+z*37.7)*43758.5;return v-Math.floor(v)};
function fill(x0,y0,z0,w,h,d,t){for(let x=x0;x<x0+w;x++)for(let y=y0;y<y0+h;y++)for(let z=z0;z<z0+d;z++)set(x,y,z,t)}
for(let x=-O;x<W-O;x++)for(let z=-O;z<W-O;z++){
  const a=mod(x+5,32),b=mod(z+5,32);
  let t=a<10||b<10?1:a==10||a==31||b==10||b==31?9:3;
  if(a<10&&(b==11||b==12)&&x%2||b<10&&(a==11||a==12)&&z%2)t=9; // 横断歩道
  if(a==5&&b>13&&mod(z,4)<2||b==5&&a>13&&mod(x,4)<2)t=9; // 中央線
  fill(x,0,z,1,2,1,3);set(x,2,z,t);
}
// 飾り（当たり判定のない細部）。ブロックが残っている間だけ描く
const deco=new Map();
const addDeco=(x,y,z,kind,nx,nz)=>{
  if(!get(x,y,z))return;
  const i=idx(x,y,z);deco.set(i,[...(deco.get(i)||[]),{t:get(x,y,z),kind,nx,nz}]);
};
// style 0:オフィス 1:ガラス張り 2:バルコニー付き住宅 3:レンガの雑居ビル 4:段々の高層
function building(x0,z0,w,d,h,mat,style){
  const flip=rand(x0,1,z0)<.5,k=.12+rand(x0,2,z0)*.25,awning=rand(x0,7,z0)<.5?4:5,later=[];
  for(let y=0;y<h;y++){
    // 上の階を奥側から細くする（階段のある側はそのまま）
    const step=style==4?(y>h*.72?5:y>h*.45?3:0):style==1&&y>h*.6?2:0,ww=w-step,dd=d-step;
    for(let x=-1;x<=ww;x++)for(let z=-1;z<=dd;z++){
      const out=x<0||z<0||x==ww||z==dd,slab=y%5==4,wall=!out&&(!x||!z||x==ww-1||z==dd-1),core=x%6==3&&z%6==3;
      const ex=x<0?-1:x==ww?1:!x?-1:x==ww-1?1:0,ez=z<0?-1:z==dd?1:!z?-1:z==dd-1?1:0; // 外向き
      const side=x<=0||x>=ww-1,along=side?z:x,corner=(x<0||x==ww)&&(z<0||z==dd);
      const ledge=slab&&style!=1&&(style!=2||z<0||z==dd||along%4<2);
      const len=side?dd:ww,step4=style==4?3:4,front=z==dd&&x>=0&&x<ww;
      const fin=out&&!corner&&along>=0&&along<len&&(along%step4==0||along==len-1)&&!(y<4&&front&&Math.abs(x-w/2)<3); // 外に張り出す柱
      // 出窓：前後左右の壁からガラスの箱が飛び出す
      const bay=out&&!corner&&!fin&&!slab&&y>4&&(style==0||style==1||style==4)&&along%12>=5&&along%12<=7&&along<len-1&&(y/5|0)%3!=2;
      const band=style==1&&slab&&y%10==9;
      const hood=style==3&&y==3&&z==dd&&x>=0&&x<ww; // 店先のひさし
      if(out?!(ledge||band||fin||bay||hood):!(wall||slab||core))continue;
      if(slab&&x>1&&x<9&&(z==1||z==2))continue; // 階段の吹き抜け
      if(y<4&&z>=dd-1&&!hood&&Math.abs(x-w/2)<3)continue; // 入口
      const n=rand(x0+x,y,z0+z),lim=h+4-rand(x0+x,0,z0+z)*5-((flip?w-x:x)+z)*k;
      const per=style==2||style==4?3:4;
      const post=wall&&((x%per==0||x==ww-1)&&(!z||z==dd-1)||z%per==0&&(!x||x==ww-1));
      let t=out||core?2:mat,window=false;
      if(fin&&!ledge)t=[2,10,9,8,2][style];
      if(band)t=9;
      if(bay&&!ledge){if(n<.3)continue;t=y%5==0||y%5==3?9:7}
      if(hood)t=awning;
      if(y>lim){if(!(post||core)||y>lim+4)continue;t=10} // 崩れた上部は鉄骨がむき出し
      else if(n<.02)continue;
      else if(wall&&slab&&style==1)t=9;
      else if(wall&&!slab){
        const r=y%5,storefront=style==3&&y<3&&z==dd-1;
        window=!post&&(storefront||[r>0,true,(r==1||r==2)&&along%3!=0,(r==1||r==2)&&(along%4==1||along%4==2),r>0&&r<3][style]);
        if(window){if(n<(style==1?.25:.42))continue;t=7} // 割れ残った窓
        else if(style==1&&post)t=10;
      }
      if(y<9&&n>.9&&!hood&&!out||style==2&&!window&&n>.955)t=5;
      set(x0+x,3+y,z0+z,t);
      if(y>lim)continue;
      const nx=ex,nz=ex?0:ez; // 角では一方向だけ
      if(ledge&&out&&!corner&&style==2&&y>4)later.push([x0+x,3+y,z0+z,'rail',0,ez]);
      else if(window&&(style==2||style==3)&&y>2)later.push([x0+x,3+y,z0+z,'sill',nx,nz]);
      else if(wall&&!window&&!slab&&!post&&y%5==2&&y>4&&n>.72&&(nx||nz))later.push([x0+x,3+y,z0+z,'ac',nx,nz]);
      const fx=ex,fz=ex?0:ez;
      if(t==7&&!corner&&y<4&&(fx||fz))later.push([x0+x,3+y,z0+z,'frame',fx,fz]); // 窓枠（見える低層のみ）
      if(out&&!corner&&y<20&&(ledge||band))later.push([x0+x,3+y,z0+z,'cornice',fx,fz]);
      if(fin&&!ledge&&(y==0||y%5==3))later.push([x0+x,3+y,z0+z,'cap',fx,fz]);
      if(style==3&&fin&&y==8&&along%8==0)later.push([x0+x,3+y,z0+z,'sign',fx,fz]);
      if(corner&&ledge&&y%10==9&&n>.5)later.push([x0+x,3+y,z0+z,'pipe',ex,ez]);
    }
  }
  for(let f=0;f*5+10<h;f++)for(let q=0;q<5;q++){
    const x=x0+(f%2?7-q:3+q),z=z0+1+f%2;
    set(x,3+f*5+q,z,2);if(q)set(x,2+f*5+q,z,2);
  }
  later.forEach(a=>addDeco(...a));
  rooftop(x0,z0,w,d,h,style);
}
function rooftop(x0,z0,w,d,h,style){ // 屋上の給水タンク、室外機、アンテナ
  const top=(x,z)=>{for(let y=H-8;y>2;y--)if(get(x,y,z))return y;return 0};
  const put=(x,z,fn)=>{const y=top(x,z);if(y>h-8)fn(x,y+1,z)}; // 大きく崩れた所には置かない
  if(style==2||style==3||style==0)put(x0+w-7,z0+d-7,(x,y,z)=>{
    for(const a of[0,2])for(const b of[0,2])fill(x+a,y,z+b,1,2,1,10);
    fill(x,y+2,z,3,3,3,style==3?4:9);fill(x,y+5,z,3,1,3,10);
  });
  put(x0+4,z0+d-5,(x,y,z)=>{const n=style==1||style==4?7:4;fill(x,y,z,1,n,1,10);addDeco(x,y+n-1,z,'antenna',0,0)});
  for(let i=0;i<3;i++)put(x0+2+(rand(x0,i,8)*6|0),z0+4+i*2,(x,y,z)=>addDeco(x,y-1,z,'unit',0,0));
}
function tower(cx,cz){
  const ring=[[-1,-1],[0,-1],[1,-1],[1,0],[1,1],[0,1],[-1,1],[-1,0]];
  for(let y=0;y<64;y++){
    const r=Math.max(3,Math.round(11-y*.14)),t=(y/7|0)%2?9:4;
    for(const a of[-r,r])for(const b of[-r,r])set(cx+a,3+y,cz+b,t);
    if(y%6==5)for(let i=-r;i<=r;i++)for(const e of[-r,r]){set(cx+i,3+y,cz+e,t);set(cx+e,3+y,cz+i,t)}
    if(y%12==11)for(let i=-r-1;i<=r+1;i++)for(const e of[-r-1,r+1]){set(cx+i,3+y,cz+e,10);set(cx+e,3+y,cz+i,10)} // 張り出した展望床
    const [a,b]=ring[y%8];set(cx,3+y,cz,10);set(cx+a,3+y,cz+b,10);
  }
}
let outer=16; // 外周の街区は16番以降
for(let i=-2;i<6;i++)for(let j=-2;j<6;j++){
  const core=i>=0&&i<4&&j>=0&&j<4,n=core?i*4+j:outer++,x0=i*32+7,z0=j*32+7;
  if(n==9){tower(80,48);continue}
  if(n==6){
    for(let x=-10;x<=10;x++)for(let z=-10;z<=10;z++){const q=Math.hypot(x,z);if(q<10)set(48+x,2,80+z,0);if(q<6)set(48+x,1,80+z,0)}
    continue;
  }
  const w=17+(rand(n,3,1)*2|0),d=17+(rand(n,4,2)*2|0),h=32+(rand(n,5,3)*26|0);
  const style=(n*3+(n>>2)+(n>>4))%5;
  building(x0,z0,w,d,h,[[2,9][n%2],7,[9,2][n%2],8,[2,9,8][n%3]][style],style);
}
for(let x=-O;x<W-O;x++)if(x<70||x>84){fill(x,11,92,1,1,9,2);set(x,12,92,10);set(x,12,100,10);if(mod(x,16)<2)fill(x,3,95,1,8,3,2)}
for(let i=0;i<40;i++){ // 放置車両
  const lane=32*(1+(rand(i,1,0)*3|0))-4+(rand(i,2,0)<.5?0:5),along=4+rand(i,3,0)*116|0,v=i%2;
  const car=(y,a,len,t)=>v?fill(a,y,lane,len,1,3,t):fill(lane,y,a,3,1,len,t);
  car(3,along,6,i%3?4:10);car(4,along+1,3,7);car(5,along+1,3,i%3?4:10);
}
const outside=(x,z)=>x<-8||z<-8||x>135||z>135;
for(let i=40;i<200;i++){ // 外周の放置車両
  const lane=32*((rand(i,1,0)*8|0)-2)-4+(rand(i,2,0)<.5?0:5),along=4-O+rand(i,3,0)*(W-12)|0,v=i%2;
  if(!outside(v?along:lane,v?lane:along))continue;
  const car=(y,a,len,t)=>v?fill(a,y,lane,len,1,3,t):fill(lane,y,a,3,1,len,t);
  car(3,along,6,i%3?4:10);car(4,along+1,3,7);car(5,along+1,3,i%3?4:10);
}
for(let i=0;i<360;i++){ // 瓦礫の山
  const base=i<90?4:4-O,span=i<90?120:W-8;
  const cx=base+rand(i,4,1)*span|0,cz=base+rand(i,5,1)*span|0,q=2+rand(i,6,1)*4|0;
  if(i>=90&&!outside(cx,cz))continue;
  if(Math.hypot(cx-64,cz-75)<8||Math.hypot(cx-48,cz-80)<13||Math.hypot(cx-80,cz-48)<13)continue;
  for(let x=-q;x<=q;x++)for(let z=-q;z<=q;z++)for(let y=0;y<(q-Math.hypot(x,z))*.8+rand(cx+x,1,cz+z)-.5;y++)
    if(!get(cx+x,3+y,cz+z))set(cx+x,3+y,cz+z,rand(cx+x,y,cz+z)<.3?2:3);
}
for(let x=26-O;x<W-O;x+=32)for(let z=26-O;z<W-O;z+=32){fill(x,3,z,1,6,1,10);set(x,9,z,6)}

// 描画
const scene=new THREE.Scene();
const hor=new THREE.Color(0xb48a68);
scene.fog=new THREE.Fog(hor,22,82);
const dome=new THREE.Mesh(new THREE.SphereGeometry(230,32,16),new THREE.ShaderMaterial({side:THREE.BackSide,depthWrite:false,
  uniforms:{hor:{value:hor},top:{value:new THREE.Color(0x4b4650)}},
  vertexShader:'varying vec3 v;void main(){v=normalize(position);gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}',
  fragmentShader:`uniform vec3 hor,top;varying vec3 v;
  void main(){
    vec3 c=mix(hor,top,pow(clamp(v.y,0.,1.),.6));
    float s=max(dot(v,normalize(vec3(.45,.6,-.66))),0.);
    float band=sin(v.x*7.+v.z*3.+sin(v.z*9.)*1.5)*sin(v.y*26.+v.x*4.);
    c=mix(c,hor*1.18,smoothstep(.15,.95,band)*smoothstep(.02,.2,v.y)*(1.-smoothstep(.45,.8,v.y))*.45);
    c+=vec3(1.,.55,.25)*(smoothstep(.998,.9988,s)+.35*pow(s,12.)+.18*pow(s,3.));
    gl_FragColor=vec4(c,1.);
  }`}));
dome.renderOrder=-1;scene.add(dome);
const win=canvasTex(64,128,g=>{
  g.fillStyle='#5a4c42';g.fillRect(0,0,64,128);
  for(let y=4;y<128;y+=8)for(let x=4;x<64;x+=8)if(Math.random()<.8){
    g.fillStyle=Math.random()<.03?'#ff9a3c':'#2a211d';g.fillRect(x,y,4,3);
  }
});
const city=new THREE.InstancedMesh(new THREE.BoxGeometry(1,1,1),new THREE.MeshBasicMaterial({map:win}),500);
const o=new THREE.Object3D();
for(let i=0;i<500;i++){
  const h=20+Math.random()*50;
  const a=Math.random()*7,r=190+Math.random()*80;
  o.position.set(64+Math.cos(a)*r,h/2-3,64+Math.sin(a)*r);o.rotation.z=(Math.random()-.5)*.25;
  o.scale.set(6+Math.random()*9,h,6+Math.random()*9);o.updateMatrix();
  city.setMatrixAt(i,o.matrix);
}
scene.add(city);
// 水面：波・空の映り込み・太陽のきらめき・岸の泡
const shore=new Uint8Array(W*W); // 岸からの距離（0=陸、255=深い所）
const shoreTex=new THREE.DataTexture(shore,W,W,THREE.LuminanceFormat);
shoreTex.magFilter=shoreTex.minFilter=THREE.LinearFilter;
function updateShore(){
  shoreDirty=false;
  const q=[];
  for(let z=0;z<W;z++)for(let x=0;x<W;x++){
    const i=x+W*z,land=get(x-O,1,z-O);
    shore[i]=land?0:255;if(land)q.push(i);
  }
  for(let h=0;h<q.length;h++){ // 陸から外へ4マスまで広げる
    const i=q[h],v=shore[i]+64;if(v>=255)continue;
    for(const k of[i%W?i-1:-1,i%W<W-1?i+1:-1,i-W,i+W])if(k>=0&&k<W*W&&shore[k]>v){shore[k]=v;q.push(k)}
  }
  shoreTex.needsUpdate=true;
}
const waterUni={time:{value:0},shore:{value:shoreTex},hor:{value:hor},top:{value:new THREE.Color(0x4b4650)}};
const water=new THREE.Mesh(new THREE.PlaneGeometry(700,700),new THREE.ShaderMaterial({transparent:true,uniforms:waterUni,
  vertexShader:'varying vec3 wp;void main(){vec4 w=modelMatrix*vec4(position,1.);wp=w.xyz;gl_Position=projectionMatrix*viewMatrix*w;}',
  fragmentShader:`uniform float time;uniform sampler2D shore;uniform vec3 hor,top;varying vec3 wp;
  vec2 wave(vec2 dir,float freq,float speed,float amp){return dir*cos(dot(wp.xz,dir)*freq+time*speed)*amp;}
  void main(){
    vec3 eyeRay=cameraPosition-wp;float d=length(eyeRay);vec3 V=eyeRay/d;
    vec2 g=wave(vec2(.8,.6),1.7,1.6,.06)+wave(vec2(-.5,.87),2.9,2.1,.045)+wave(vec2(.96,-.28),5.3,3.1,.03)+wave(vec2(-.9,-.43),8.7,4.,.022);
    g+=wave(vec2(.26,.97),13.,5.,.015)*sin(wp.x*.9+wp.z*.7);
    g/=1.+d*.025; // 遠くは波をならしてちらつきを防ぐ
    vec3 N=normalize(vec3(-g.x,1.,-g.y)),R=reflect(-V,N);R.y=abs(R.y);
    float deep=texture2D(shore,(wp.xz+${O}.)/${W}.).r;
    if(max(abs(wp.x-64.),abs(wp.z-64.))>128.)deep=1.;
    float fres=.04+.96*pow(1.-max(dot(N,V),0.),4.);
    vec3 sky=mix(hor*1.2,top,pow(clamp(R.y*1.6,0.,1.),.6));
    vec3 c=mix(mix(vec3(.16,.34,.31),vec3(.035,.12,.15),deep),sky,clamp(fres*1.25,0.,1.));
    float s=max(dot(R,normalize(vec3(.45,.6,-.66))),0.),low=max(dot(R,normalize(vec3(.45,.22,-.66))),0.);
    float glint=pow(s,220.)*1.8+pow(low,90.)*.9+pow(low,12.)*.18;
    c+=vec3(1.,.66,.38)*glint;
    float ripple=.5+.5*sin(deep*42.-time*2.2+sin(wp.x*4.1)+sin(wp.z*3.7));
    float foam=(1.-smoothstep(.08,.27,deep))*(.35+.65*smoothstep(.45,.95,ripple));
    c=mix(c,vec3(.86,.8,.7),foam*.75);
    float a=clamp(mix(.42,.9,deep)+fres*.5+glint+foam*.4,0.,1.);
    float fog=smoothstep(35.,170.,d);
    gl_FragColor=vec4(mix(c,hor,fog),mix(a,1.,fog));
  }`}));
water.rotation.x=-Math.PI/2;water.position.set(64,1.9,64);scene.add(water);
const ashPos=Float32Array.from({length:1500},()=>Math.random()*30-15);
const ash=new THREE.Points(new THREE.BufferGeometry().setAttribute('position',new THREE.BufferAttribute(ashPos,3)),new THREE.PointsMaterial({color:0xe6d0b0,size:.08,transparent:true,opacity:.8,depthWrite:false}));
ash.frustumCulled=false;scene.add(ash);
const cam=new THREE.PerspectiveCamera(72,1,.1,260);cam.rotation.order='YXZ';
const ren=new THREE.WebGLRenderer({antialias:devicePixelRatio<1.5});
ren.setPixelRatio(Math.min(devicePixelRatio,1.5));
document.body.prepend(ren.domElement);
function resize(){ren.setSize(innerWidth,innerHeight);cam.aspect=innerWidth/innerHeight;cam.updateProjectionMatrix()}
addEventListener('resize',resize);resize();

const rnd=(a,b)=>a+Math.random()*(b-a);
function canvasTex(w,h,draw){
  const cv=document.createElement('canvas');cv.width=w;cv.height=h;
  draw(cv.getContext('2d'));return new THREE.CanvasTexture(cv);
}
// ブロックの模様（白地に陰影を描き、色は頂点色で付ける）
const tex=canvasTex(1024,64,g=>{
  g.fillStyle='#fff';g.fillRect(0,0,1024,64);
  const blob=(x,y,a,b,c,r=0)=>{g.fillStyle=c;g.beginPath();g.ellipse(x,y,a,b,r,0,7);g.fill()};
  const line=(c,pts)=>{g.strokeStyle=c;g.lineWidth=4;g.beginPath();pts.forEach(q=>g.lineTo(...q));g.stroke()};
  for(let t=0;t<10;t++){
    g.save();g.translate(t*64,0);g.beginPath();g.rect(0,0,64,64);g.clip();
    g.fillStyle='#ddd';g.fillRect(0,0,64,64);
    const box=(c,x,y,w,h)=>{g.fillStyle=c;g.fillRect(x,y,w,h)},D='rgba(10,15,50,.35)',L='#fff';
    if(t==0){for(let i=0;i<60;i++)box(i%3?D:L,rnd(0,62),rnd(0,62),2,2);line(D,[[rnd(0,64),0],[32,rnd(20,44)],[rnd(0,64),64]])}
    if(t==1){box(D,0,31,64,2);box(L,0,33,64,1);box(D,31,0,2,31);for(const [a,b] of[[6,6],[56,6],[6,56],[56,56]]){box(D,a,b,3,3);box(L,a,b+3,3,1)}for(let i=0;i<3;i++)box('rgba(30,30,40,.14)',rnd(4,56),34,rnd(2,5),rnd(8,28))}
    if(t==2)for(let i=0;i<18;i++)box(i%2?D:L,rnd(0,54),rnd(0,54),rnd(5,16),rnd(4,12));
    if(t==3)for(let i=8;i<64;i+=16){box(D,i,0,5,64);box(L,i+5,0,2,64)}
    if(t==4)for(let i=0;i<40;i++)blob(rnd(0,64),rnd(0,64),7,3,i%2?D:L,rnd(0,3));
    if(t==5){box(L,0,0,64,64);box('#bbb',0,30,64,4)}
    if(t==6){box(L,0,0,64,64);box('rgba(20,30,60,.3)',0,40,64,24);line(L,[[10,34],[25,11]]);line('rgba(255,255,255,.5)',[[40,52],[50,36]]);
      const F='rgba(15,15,30,.7)';box(F,0,0,64,5);box(F,0,59,64,5);box(F,0,0,5,64);box(F,59,0,5,64);box(F,30,0,4,64);box(F,0,20,64,3);box(L,5,5,54,1)}
    if(t==7)for(let i=0;i<8;i++)for(let k=-1;k<4;k++){const a=k*16+i%2*8,sh=Math.random();box(sh<.3?D:sh>.8?L:'rgba(0,0,0,.06)',a+1,i*8+1,14,6);box(L,a,i*8,16,1);box(L,a,i*8,1,8)}
    if(t==8)for(let i=0;i<64;i+=16){box(D,i,0,1,64);box(D,0,i,64,1);box(L,i+1,0,1,64);box(L,0,i+1,64,1);box('rgba(60,40,20,.16)',rnd(0,3)*16|0,i,16,16)}
    if(t==9){line(D,[[0,0],[64,64]]);line(D,[[64,0],[0,64]]);box(D,0,0,64,6);box(D,0,58,64,6)}
    for(let i=0;i<220;i++)box(i%2?'rgba(0,0,0,.1)':'rgba(255,255,255,.18)',rnd(0,64),rnd(0,64),2,2);
    line('rgba(255,255,255,.3)',[[2,62],[2,2],[62,2]]);line('rgba(10,15,50,.15)',[[62,2],[62,62],[2,62]]);
    g.restore();
  }
});
tex.anisotropy=4;
const glowTex=canvasTex(64,64,g=>{
  const r=g.createRadialGradient(32,32,0,32,32,32);r.addColorStop(0,'#fff');r.addColorStop(1,'#0000');
  g.fillStyle=r;g.fillRect(0,0,64,64);
});
const glowMats={};
function glow(parent,x,y,z,color,s){
  const m=new THREE.Sprite(glowMats[color]??=new THREE.SpriteMaterial({map:glowTex,color,opacity:.6,blending:THREE.AdditiveBlending,depthWrite:false}));
  m.position.set(x,y,z);m.scale.set(s,s,1);parent.add(m);
}
ash.material.map=glowTex;
const FACES=[
 [[1,0,0],[[1,0,1],[1,0,0],[1,1,0],[1,1,1]],[.98,.8,.66]],
 [[-1,0,0],[[0,0,0],[0,0,1],[0,1,1],[0,1,0]],[.62,.6,.68]],
 [[0,1,0],[[0,1,1],[1,1,1],[1,1,0],[0,1,0]],[1.1,1,.9]],
 [[0,-1,0],[[0,0,0],[1,0,0],[1,0,1],[0,0,1]],[.5,.46,.68]],
 [[0,0,1],[[0,0,1],[1,0,1],[1,1,1],[0,1,1]],[.86,.78,.84]],
 [[0,0,-1],[[1,0,0],[0,0,0],[0,1,0],[1,1,0]],[.64,.66,.82]]];
const UV=[[0,0],[1,0],[1,1],[0,1]],AO=[.55,.72,.87,1];
const mat=new THREE.MeshBasicMaterial({vertexColors:true,map:tex}),N=W/16,SUN=[.45,.6,-.66];
// ブロック用の描画：草の揺れ、色の締まり、夕日で色づくもや
const wind={value:0},viewPos={value:new THREE.Vector3()};
mat.onBeforeCompile=sh=>{
  sh.uniforms.wind=wind;sh.uniforms.eye=viewPos;
  sh.vertexShader='attribute float sway;uniform float wind;varying vec3 wp;\n'+sh.vertexShader.replace('#include <begin_vertex>',`#include <begin_vertex>
    transformed.x+=sin(wind*2.+position.x*1.7+position.z*1.3)*.09*sway;
    transformed.z+=cos(wind*1.6+position.x*1.1+position.z*1.9)*.05*sway;
    wp=transformed;`);
  sh.fragmentShader='uniform vec3 eye;varying vec3 wp;\n'+sh.fragmentShader.replace('#include <fog_fragment>',`
    vec3 g=(gl_FragColor.rgb-.45)*1.1+.45;
    g=mix(vec3(dot(g,vec3(.299,.587,.114))),g,1.12);
    if(wp.y<1.89)g*=vec3(.62,.84,.82); // 水中の地面は青緑に沈める
    vec3 ray=wp-eye;float d=length(ray);
    float sun=pow(max(dot(ray/d,normalize(vec3(.45,.3,-.66))),0.),5.);
    float far=smoothstep(fogNear,fogFar,d);
    float low=(1.-smoothstep(3.,20.,wp.y))*smoothstep(10.,80.,d)*.28; // 地表にたまるもや
    gl_FragColor.rgb=mix(g,mix(fogColor,vec3(1.,.66,.38),sun*.65),far+low*(1.-far));`);
};
const chunks=Array.from({length:N*N},()=>{const m=new THREE.Mesh(new THREE.BufferGeometry(),mat);scene.add(m);return m});
function shade(x,y,z){ // 太陽の方向に遮るものがあれば影
  for(let i=.6;i<36;i+=1.2)if(get(Math.floor(x+SUN[0]*i),Math.floor(y+SUN[1]*i),Math.floor(z+SUN[2]*i)))return .55;
  return 1;
}
const skyAbove=(x,y,z)=>{for(let h=1;h<24;h++)if(get(x,y+h,z))return 0;return 1};
function lampLight(lamps,x,y,z,n){ // 近くの非常灯から受ける暖色の光
  let sum=0;
  for(const l of lamps){
    const dx=l[0]-x,dy=l[1]-y,dz=l[2]-z,d=Math.hypot(dx,dy,dz);
    if(d<7){const f=(dx*n[0]+dy*n[1]+dz*n[2])/(d||1);if(f>0)sum+=(1-d/7)**2*(.4+.6*f)}
  }
  return Math.min(sum*1.8,1.3);
}
function ornament(x,y,z,{kind,nx,nz},sway,vert,ind,pos,c){
  // u=面に沿った向き、v=高さ、o=壁の外側への出っ張り（どれもブロック内の座標）
  const box=(x0,y0,z0,x1,y1,z1,color,skip)=>{
    c.setHex(color);
    FACES.forEach(([n,v,tint],f)=>{
      if(f==skip)return;
      const m=pos.length/3;
      v.forEach(q=>vert(x+(q[0]?x1:x0),y+(q[1]?y1:y0),z+(q[2]?z1:z0),.9,.81,.5,tint));
      ind.push(m,m+1,m+2,m,m+2,m+3);
    });
  };
  const wallBox=(u0,u1,v0,v1,o0,o1,color)=>{
    if(nx)box(nx>0?1+o0:-o1,v0,u0,nx>0?1+o1:-o0,v1,u1,color,nx>0?1:0);
    else box(u0,v0,nz>0?1+o0:-o1,u1,v1,nz>0?1+o1:-o0,color,nz>0?5:4);
  };
  if(kind=='frame'){if(!get(x+nx,y,z+nz)){wallBox(.46,.54,0,1,0,.07,0x3b3a40);wallBox(0,1,.88,1,0,.14,0x8a8890);}}
  else if(kind=='cornice'){if(!get(x+nx,y,z+nz)){wallBox(0,1,.78,1.04,0,.18,0xd8cfbd)}}
  else if(kind=='cap'){if(!get(x+nx,y,z+nz))wallBox(-.12,1.12,0,.22,0,.14,0xbdb4a2)}
  else if(kind=='sign'){if(!get(x+nx,y,z+nz)){const k=(x+z)&1;wallBox(.38,.62,-1.9,2.4,.1,.75,k?0xd0442c:0x2f7f86);}}
  else if(kind=='sill'){if(!get(x+nx,y,z+nz))wallBox(-.02,1.02,-.04,.1,0,.16,0xd8cfbd)}
  else if(kind=='ac'){if(!get(x+nx,y,z+nz)){wallBox(.12,.88,.2,.68,0,.36,0xc9c6bc);wallBox(.24,.62,.29,.59,.36,.38,0x3b3a40)}}
  else if(kind=='pipe'){box(nx>0?1:-.16,-4,nz>0?1:-.16,nx>0?1.16:0,1,nz>0?1.16:0,0x6e4a3a)}
  else if(kind=='rail'){
    if(get(x,y+1,z))return;
    const a=nz>0?.86:.06;
    box(0,1.7,a,1,1.8,a+.08,0x4c4b55);
    box(.04,1,a,.12,1.7,a+.08,0x4c4b55,3);box(.54,1,a,.62,1.7,a+.08,0x4c4b55,3);
  }
  else if(kind=='unit'){if(!get(x,y+1,z)){box(.05,1,.1,.95,1.55,.9,0xaaa79e,3);box(.25,1.55,.25,.75,1.62,.75,0x35343a,3)}}
  else if(kind=='antenna'){
    box(.45,1,.45,.55,3.4,.55,0x8a8890,3);
    for(const h of[1.8,2.5,3.1])box(.05,h,.47,.95,h+.07,.53,0x8a8890);
    box(.4,3.4,.4,.6,3.6,.6,0xd0442c);
  }
}
function build(cx,cz){
  const mesh=chunks[cx+cz*N],lamps=mesh;
  const pos=[],col=[],uv=[],ind=[],sway=[],c=new THREE.Color();
  const vert=(x,y,z,k,u,v,tn=[1,1,1],sw=0)=>{sway.push(sw);pos.push(x,y,z);col.push(c.r*k*tn[0],c.g*k*tn[1],c.b*k*tn[2]);uv.push(u,v)};
  const U=(tile,i)=>(tile+.02+UV[i][0]*.96)/16;
  lamps.clear();
  const near=[...lampAt.values()].filter(l=>l[0]>cx*16-O-7&&l[0]<cx*16-O+23&&l[2]>cz*16-O-7&&l[2]<cz*16-O+23);
  const seen=new Map(); // 空気マスごとの日当たりと空の見え方
  const sample=(a,n,f,sunny)=>{
    const key=(a[0]+O+W*(a[2]+O+W*a[1]))*6+f;let v=seen.get(key);
    if(!v)seen.set(key,v=[sunny&&shade(a[0]+.5+n[0]*.1,a[1]+.5+n[1]*.1,a[2]+.5+n[2]*.1)==1?1:0,skyAbove(...a)]);
    return v;
  };
  const x0=cx*16-O,z0=cz*16-O;
  for(let y=0;y<H;y++)for(let z=z0;z<z0+16;z++)for(let x=x0;x<x0+16;x++){
    const t=get(x,y,z);if(!t)continue;
    const j=.94+((x*7+y*13+z*29)%8)/70;
    if(t==6)glow(lamps,x+.5,y+.5,z+.5,0xff8a2a,2.4);
    for(let f=0;f<6;f++){
      const [n,v,tint]=FACES[f],sunny=n[0]*SUN[0]+n[1]*SUN[1]+n[2]*SUN[2]>0;
      if(get(x+n[0],y+n[1],z+n[2])||y+n[1]<0)continue;
      const tile=t-1,ax=n[0]?[1,2]:n[1]?[0,2]:[0,1];
      // 角の陰（アンビエントオクルージョン）
      const light=[],ao=v.map((q,vi)=>{
        const a=[x+n[0],y+n[1],z+n[2]],b=[...a],d=[...a];
        b[ax[0]]+=q[ax[0]]*2-1;d[ax[1]]+=q[ax[1]]*2-1;
        const e=[...b];e[ax[1]]=d[ax[1]];
        const s=get(...b)?1:0,u=get(...d)?1:0;
        const w=get(...e)?1:0;
        // 角を囲む空気マスを平均して、影の境目をなめらかにする
        const cells=[a];if(!s)cells.push(b);if(!u)cells.push(d);if(!w&&!(s&&u))cells.push(e);
        let lit=0,open=0;
        for(const c of cells){const r=sample(c,n,f,sunny);lit+=r[0]/cells.length;open+=r[1]/cells.length}
        const lamp=near.length?lampLight(near,x+q[0],y+q[1],z+q[2],n):0,sky=.7+.3*open;
        const base=sunny?[.56+.56*lit,.58+.46*lit,.72+.2*lit]:[.72,.73,.82]; // 日向は暖色、影は青み
        const vx=x+q[0],vy=y+q[1],vz=z+q[2];
        const dirt=1+.11*Math.sin(vx*.37+vz*.23+vy*.51)*Math.sin(vz*.31-vx*.17+vy*.29);
        const moss=(t==2||t==3||t==9)&&vy<9&&Math.sin(vx*.19+vz*.11)*Math.sin(vz*.23-vx*.07+vy*.4)>.55;
        const stain=moss?[.93,1.02,.87]:[1,1,1];
        light[vi]=[1,.56,.22].map((warm,i)=>tint[i]*(base[i]*sky*dirt*stain[i]+lamp*warm));
        return s&&u?0:3-s-u-w;
      });
      c.setHex(COLORS[tile]);
      const m=pos.length/3;
      v.forEach((q,i)=>vert(x+q[0],y+q[1],z+q[2],t==6?1.15:AO[ao[i]]*j,U(tile,i),UV[i][1],t==6?undefined:light[i]));
      if(ao[0]+ao[2]<ao[1]+ao[3])ind.push(m+1,m+2,m+3,m+1,m+3,m);
      else ind.push(m,m+1,m+2,m,m+2,m+3);
    }
    const list=deco.size&&deco.get(idx(x,y,z));
    if(list)for(const o of list)if(o.t==t)ornament(x,y,z,o,sway,vert,ind,pos,c);
    // 草と花
    const h=(x*37+z*23+y*11)%13;
    if(t==1&&!h&&!get(x,y+1,z))for(let i=0;i<3;i++){ // 雑草
      const bx=x+.2+((h*7+i*5+x)%7)/10,bz=z+.2+((h*3+i*3+z)%7)/10,top=y+1.2+((i+h)%3)/12,m=pos.length/3;
      c.setHex(0x97a356);
      vert(bx-.05,y+1,bz,.8,.81,.5);vert(bx+.05,y+1,bz,.8,.81,.5);vert(bx,top,bz,1.15,.81,.5,undefined,1);
      ind.push(m,m+1,m+2,m+2,m+1,m);
      if(!h){
        c.setHex(0xe8e0c8);const f=m+3;
        [[-.09,0],[0,-.09],[.09,0],[0,.09]].forEach(q=>vert(bx+q[0],top+q[1],bz,1,.81,.5,undefined,1));
        ind.push(f,f+1,f+2,f,f+2,f+3,f+2,f+1,f,f+3,f+2,f);
      }
    }
  }
  mesh.geometry.dispose();
  const g=new THREE.BufferGeometry();
  g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));
  g.setAttribute('color',new THREE.Float32BufferAttribute(col,3));
  g.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));
  g.setAttribute('sway',new THREE.Float32BufferAttribute(sway,1));
  g.setIndex(ind);mesh.geometry=g;
}
function rebuild(x,z){
  if(x===undefined)return chunks.forEach((m,i)=>build(i%N,i/N|0));
  const ids=new Set();
  for(const a of[-1,1])for(const b of[-1,1]){const u=x+a+O>>4,w=z+b+O>>4;if(u>=0&&w>=0&&u<N&&w<N)ids.add(u+w*N)}
  ids.forEach(i=>build(i%N,i/N|0));
  if(lampMoved){ // 非常灯が増減したら、光の届く区画も描き直す
    lampMoved=false;
    for(const a of[-8,0,8])for(const b of[-8,0,8]){const u=x+a+O>>4,w=z+b+O>>4;if(u>=0&&w>=0&&u<N&&w<N&&!ids.has(u+w*N))stale.add(u+w*N)}
  }
  for(let k=8;k<=48;k+=8){ // 太陽の反対側＝このブロックの影が落ちる範囲
    const u=Math.floor(x+O-SUN[0]*k)>>4,w=Math.floor(z+O-SUN[2]*k)>>4;
    if(u>=0&&w>=0&&u<N&&w<N&&!ids.has(u+w*N))stale.add(u+w*N);
  }
}
const stale=new Set();
chunks.forEach((m,i)=>{
  if(Math.hypot(i%N*16-O+8-64.5,(i/N|0)*16-O+8-75.5)<94)build(i%N,i/N|0);
  else{m.visible=false;stale.add(i)}
});lampMoved=false;
const outline=new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(1.01,1.01,1.01)),new THREE.LineBasicMaterial({color:0xffffff}));
scene.add(outline);outline.visible=false;
// ブロック破壊：ひび割れ → 破片と土ぼこり
const BREAK_TIME=.18; // ひびが入ってから砕けるまで（秒）
const cracks=(()=>{ // 4段階のひび。後の段階ほど線が増える
  const paths=Array.from({length:12},(_,i)=>{
    let a=i*2.4,x=32,y=32;const q=[[x,y]];
    for(let k=0;k<5;k++){a+=Math.random()-.5;x+=Math.cos(a)*8;y+=Math.sin(a)*8;q.push([x,y])}
    return q;
  });
  return [7,9,11,12].map((n,stage)=>canvasTex(64,64,g=>{
    for(const [color,o,w] of [['rgba(255,240,215,.55)',1,2],['rgba(20,12,8,.9)',0,2.5]]){
      g.strokeStyle=color;g.lineWidth=w;
      for(const q of paths.slice(0,n)){g.beginPath();q.slice(0,stage+3+(stage<1)).forEach(([x,y])=>g.lineTo(x+o,y+o));g.stroke()}
    }
  }));
})();
const breaking=new Map(),crackGeo=new THREE.BoxGeometry(1.012,1.012,1.012);
function startBreak(c){
  const key=c.join();
  if(breaking.has(key))return key;
  const m=new THREE.Mesh(crackGeo,new THREE.MeshBasicMaterial({map:cracks[0],transparent:true,depthWrite:false}));
  m.position.set(c[0]+.5,c[1]+.5,c[2]+.5);scene.add(m);
  breaking.set(key,{c,m,t:0});
  return key;
}
function cancelBreak(key){
  const b=breaking.get(key);if(!b)return;
  scene.remove(b.m);b.m.material.dispose();breaking.delete(key);
}
const bits=[],puffs=[],bitLooks=[];
function bitLook(t){ // 壊したブロックと同じ模様の破片
  return bitLooks[t]??=(()=>{
    const geo=new THREE.BoxGeometry(.14,.14,.14),uv=geo.attributes.uv,col=[];
    for(let i=0;i<uv.count;i++){
      uv.setX(i,(t-1+.02+uv.getX(i)*.96)/16);
      col.push(...(t==6?[1,1,1]:FACES[i/4|0][2])); // ブロックと同じ向きごとの明るさ
    }
    geo.setAttribute('color',new THREE.Float32BufferAttribute(col,3));
    return[geo,new THREE.MeshBasicMaterial({map:tex,color:COLORS[t-1],vertexColors:true})];
  })();
}
function burst(c,t){
  for(let i=0;i<20;i++){
    const d=[rnd(-.4,.4),rnd(-.4,.4),rnd(-.4,.4)],m=new THREE.Mesh(...bitLook(t));
    m.position.set(c[0]+.5+d[0],c[1]+.5+d[1],c[2]+.5+d[2]);
    scene.add(m);
    bits.push({m,t:rnd(.4,.8),v:new THREE.Vector3(d[0]*3,rnd(.5,2.5),d[2]*3),r:[rnd(-6,6),rnd(-6,6)],s:rnd(.7,1.2)});
  }
  for(let i=0;i<4;i++){
    const m=new THREE.Sprite(new THREE.SpriteMaterial({map:glowTex,color:0xcbb59a,opacity:0,depthWrite:false}));
    m.position.set(c[0]+rnd(.2,.8),c[1]+rnd(.2,.8),c[2]+rnd(.2,.8));scene.add(m);
    puffs.push({m,t:.35,v:new THREE.Vector3(rnd(-.5,.5),rnd(0,.5),rnd(-.5,.5))});
  }
}
const solid=(x,y,z)=>get(Math.floor(x),Math.floor(y),Math.floor(z))>0;
function fly(q,v,dt,h){ // 軸ごとに当たり判定して、壁抜けや空中停止を防ぐ。接地したら true
  v.y-=14*dt;
  const x=q.x+v.x*dt,z=q.z+v.z*dt;
  if(solid(x,q.y,q.z))v.x=0;else q.x=x;
  if(solid(q.x,q.y,z))v.z=0;else q.z=z;
  const y=q.y+v.y*dt;
  if(v.y<0&&solid(q.x,y-h,q.z)){
    q.y=Math.floor(y-h)+1+h;v.y=v.y<-2?-v.y*.3:0;v.x*=.6;v.z*=.6;return true;
  }
  if(v.y>0&&solid(q.x,y+h,q.z))v.y=0;else q.y=y;
  return false;
}
const drops=[];
function dropItem(t,at,v,wait){
  const m=new THREE.Mesh(...bitLook(t));m.position.set(...at);m.scale.setScalar(2.2);scene.add(m);
  drops.push({m,t,v:new THREE.Vector3(...v),wait});
  if(drops.length>100)scene.remove(drops.shift().m);
}
function animateDrops(dt){
  for(let i=drops.length-1;i>=0;i--){
    const d=drops[i],q=d.m.position;d.wait-=dt;d.m.rotation.y+=dt*2;
    if(solid(q.x,q.y,q.z)){q.y+=dt*4;d.v.set(0,0,0)} // 埋まったら上へ押し出す
    else if(fly(q,d.v,dt,.17)){d.v.x=d.v.z=0}
    if(d.wait<=0&&Math.hypot(q.x-p[0],q.y-p[1]-.8,q.z-p[2])<1.6&&give(d.t)){scene.remove(d.m);drops.splice(i,1);hud()}
    else if(q.y<-12){scene.remove(d.m);drops.splice(i,1)}
  }
}
function throwItem(){ // 選んでいる枠から1個投げる
  if(!playing||!bag[sel])return;
  const fx=-Math.sin(yaw)*Math.cos(pitch),fz=-Math.cos(yaw)*Math.cos(pitch);
  dropItem(bag[sel].t,[p[0],p[1]+1.2,p[2]],[fx*6,Math.sin(pitch)*6+2,fz*6],1.2);take();hud();
}
function prewarm(){ // 画像の転送と描画プログラムの準備を起動時に済ませる
  cracks.forEach(t=>ren.initTexture(t));
  const c=[64,4,70];startBreak(c);burst(c,1);
  ren.compile(scene,cam);ren.render(scene,cam);
  cancelBreak(c.join());
  for(const q of[bits,puffs])q.splice(0).forEach(b=>scene.remove(b.m));
}
function animateBreak(dt){
  for(const [key,b] of breaking){
    b.t+=dt;
    if(b.t<BREAK_TIME){
      b.m.material.map=cracks[Math.min(3,b.t/BREAK_TIME*4|0)];
      continue;
    }
    scene.remove(b.m);b.m.material.dispose();breaking.delete(key);
    const t=get(...b.c);if(!t)continue;
    set(...b.c,0);burst(b.c,t);
    if(!give(t))dropItem(t,[b.c[0]+.5,b.c[1]+.3,b.c[2]+.5],[rnd(-1,1),2,rnd(-1,1)],.5); // 満杯なら地面に落ちる
    rebuild(b.c[0],b.c[2]);hud();
  }
  for(let i=bits.length-1;i>=0;i--){
    const b=bits[i];
    if(fly(b.m.position,b.v,dt,.07*b.s)){b.r[0]*=.5;b.r[1]*=.5}
    b.m.rotation.x+=b.r[0]*dt;b.m.rotation.y+=b.r[1]*dt;
    b.m.scale.setScalar(b.s*Math.min(1,Math.max(0,b.t)*3.5));
    if((b.t-=dt)<0){scene.remove(b.m);bits.splice(i,1)}
  }
  for(let i=puffs.length-1;i>=0;i--){
    const b=puffs[i];b.m.position.addScaledVector(b.v,dt);b.t-=dt;
    b.m.scale.setScalar(.4+(.35-b.t)*2);b.m.material.opacity=Math.max(0,b.t);
    if(b.t<0){scene.remove(b.m);b.m.material.dispose();puffs.splice(i,1)}
  }
}
function animate(now,dt){
  animateBreak(dt);animateDrops(dt);
  wind.value=now/1000;viewPos.value.copy(cam.position);
  const lampGlow=glowMats[0xff8a2a];
  if(lampGlow)lampGlow.opacity=.6+.14*Math.sin(now/170)*Math.sin(now/53);
  waterUni.time.value=now/1000%1000;
  if(shoreDirty)updateShore();
  for(const i of stale){if(!chunks[i].visible)continue;stale.delete(i);build(i%N,i/N|0);break}
  const eye=[cam.position.x,cam.position.y,cam.position.z];
  for(let i=0;i<ashPos.length;i++){
    if(i%3==1)ashPos[i]-=dt*(.5+i%5*.1);
    ashPos[i]=eye[i%3]+mod(ashPos[i]-eye[i%3]+15,30)-15; // 範囲を出たら反対側へ
  }
  ash.geometry.attributes.position.needsUpdate=true;
  dome.position.copy(cam.position);
  // 霧で見えない遠くの区画は描かない
  chunks.forEach((m,i)=>m.visible=Math.hypot(i%N*16-O+8-eye[0],(i/N|0)*16-O+8-eye[2])<94);
}

// HUD（ホットバー）
const ICONS=COLORS.map((color,i)=>{ // ブロックの模様に色を掛けたアイコン
  const cv=document.createElement('canvas');cv.width=cv.height=64;
  const g=cv.getContext('2d');g.drawImage(tex.image,i*64,0,64,64,0,0,64,64);
  g.globalCompositeOperation='multiply';g.fillStyle='#'+color.toString(16).padStart(6,'0');g.fillRect(0,0,64,64);
  return cv.toDataURL();
});
let shown='',nameTimer=0;
const slots=bag.map((_,i)=>{
  const b=document.createElement('button');
  b.innerHTML=`<img alt="" hidden><small>${i+1}</small><b></b>`;
  let timer=0,long=false;
  b.onpointerdown=()=>{long=false;timer=setTimeout(()=>{long=true;sel=i;throwItem()},500)}; // 長押しで1個捨てる
  b.onpointerup=b.onpointerleave=b.onpointercancel=()=>clearTimeout(timer);
  b.oncontextmenu=e=>e.preventDefault();
  b.onclick=()=>{if(!long){sel=i;hud()}};
  $('bag').append(b);return b;
});
function hud(){
  slots.forEach((b,i)=>{
    const s=bag[i],img=b.firstChild;
    img.hidden=!s;if(s)img.src=ICONS[s.t-1];
    b.lastChild.textContent=s&&s.n>1?s.n:'';
    b.setAttribute('aria-pressed',i==sel);
    b.setAttribute('aria-label',s?`${NAMES[s.t-1]} ${s.n}個`:'素手');
  });
  const name=bag[sel]?NAMES[bag[sel].t-1]:'素手',key=sel+name;
  if(key!=shown){ // 持ち替えたときだけ名前を出し、少しして消す
    shown=key;$('name').textContent=name;$('name').classList.add('show');
    clearTimeout(nameTimer);nameTimer=setTimeout(()=>$('name').classList.remove('show'),1500);
  }
}
hud();

// 入力
const keys={};let yaw=0,pitch=0,playing=false,drag=null,hover=null,placing=false;
const spawn=[64.5,3.01,75.5];let p=[...spawn],vy=0,ground=false;
addEventListener('keydown',e=>{
  if(!playing)return;
  keys[e.code]=true;
  if(/^[1-5]$/.test(e.key)){sel=e.key-1;hud()}
  if(e.code=='KeyQ'&&!e.repeat)throwItem();
  if(e.code=='Space'||e.code.startsWith('Arrow'))e.preventDefault();
});
addEventListener('keyup',e=>keys[e.code]=false);
addEventListener('blur',()=>{for(const k in keys)keys[k]=false});
const el=ren.domElement,look=(dx,dy,k)=>{if(Math.abs(dx)>250||Math.abs(dy)>250)return;yaw-=dx*k*(Math.cos(pitch)<0?-1:1);pitch=(pitch-dy*k)%(Math.PI*2)};
let locked=false,everLocked=false,noLock=!el.requestPointerLock,timer=0;
const stop=()=>clearTimeout(timer);
function repeat(fn,wait){stop();timer=setTimeout(()=>{fn();repeat(fn,220)},wait)}
// マウスが固定されていないときの案内
const lockTip=document.createElement('div');
lockTip.style.cssText='position:fixed;left:50%;top:30%;transform:translateX(-50%);width:max-content;max-width:90%;padding:10px 18px;border-radius:12px;background:rgba(0,0,0,.75);color:#fff;text-align:center;pointer-events:none;z-index:99';
lockTip.hidden=true;document.body.appendChild(lockTip);
function tip(){
  lockTip.hidden=!playing||locked||!matchMedia('(pointer:fine)').matches;
  lockTip.textContent=noLock?'この画面ではマウスを固定できません。HTMLを保存してブラウザで直接開いてください':'画面をクリックするとマウスを固定します（Escで解除）';
}
const fail=()=>{if(!everLocked)noLock=true;tip()};
function lock(){
  if(noLock||!matchMedia('(pointer:fine)').matches)return false;
  try{el.requestPointerLock()?.catch(fail)}catch{fail()}
  return true;
}
document.addEventListener('pointerlockchange',()=>{
  locked=document.pointerLockElement==el;everLocked||=locked;
  el.style.cursor=locked?'none':'';// Escで外したらカーソルを戻す
  hover=null;stop();trigger=false;tip();
});
document.addEventListener('pointerlockerror',fail);
$('go').onclick=()=>{playing=true;if(matchMedia('(pointer:fine)').matches)el.style.cursor='none';$('msg').hidden=true;if(!lock())tip()};
$('boost').onpointerdown=()=>keys.ShiftLeft=true;
$('boost').onpointerup=$('boost').onpointercancel=$('boost').onpointerleave=()=>keys.ShiftLeft=false;
el.oncontextmenu=e=>e.preventDefault();
el.onpointerdown=e=>{
  if(!playing||drag)return;
  if(e.pointerType=='mouse'){ // クリックで射撃。固定が外れていたら固定し直す
    if(e.button==0)trigger=true;
    if(!locked)lock();
    return;
  }
  el.setPointerCapture(e.pointerId);
  drag={id:e.pointerId,x:e.clientX,y:e.clientY,far:0};
};
el.onpointermove=e=>{
  if(locked){look(e.movementX,e.movementY,.0025);return}
  if(e.pointerType=='mouse'){ // 固定できない環境でも、動かすだけで視点が回る
    if(playing&&!everLocked){look(e.movementX,e.movementY,.004)}
    return;
  }
  if(e.pointerType=='mouse')hover=[e.clientX,e.clientY];
  if(!drag||drag.id!=e.pointerId)return;
  const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
  drag.x=e.clientX;drag.y=e.clientY;drag.far+=Math.abs(dx)+Math.abs(dy);
  if(drag.far>10){stop();cancelBreak(drag.crack);drag.crack=null;look(dx,dy,.006)}
};
el.onpointerup=e=>{
  if(!drag||drag.id!=e.pointerId)return;
  if(drag.far<=10&&playing)shoot(e.clientX,e.clientY);
  drag=null;
};
el.onpointercancel=()=>drag=null;
addEventListener('pointerup',()=>trigger=false);
addEventListener('blur',()=>trigger=false);

let joy=[0,0],jid=null,wt=0;
const st=$('stick'),knob=st.firstElementChild;
function joyMove(e){
  const r=st.getBoundingClientRect();
  let x=(e.clientX-r.left)/r.width*2-1,y=(e.clientY-r.top)/r.height*2-1;
  const l=Math.max(1,Math.hypot(x,y));x/=l;y/=l;
  joy=[x,-y];knob.style.transform=`translate(${x*36}px,${y*36}px)`;
}
st.onpointerdown=e=>{jid=e.pointerId;st.setPointerCapture(jid);joyMove(e)};
st.onpointermove=e=>{if(e.pointerId==jid)joyMove(e)};
st.onpointerup=st.onpointercancel=()=>{jid=null;joy=[0,0];knob.style.transform=''};
addEventListener('wheel',e=>{
  if(!playing||e.timeStamp-wt<120)return;
  wt=e.timeStamp;sel=(sel+Math.sign(e.deltaY)+SLOTS)%SLOTS;hud();
},{passive:true});
function walk(axis,d){
  if(!d)return;
  const q=[...p];q[axis]+=d;
  if(ground&&vy<=0){
    let safe=false;
    for(let k=.5;k<3;k++)for(const a of[-.3,.3])for(const b of[-.3,.3])
      if(get(Math.floor(q[0]+a),Math.floor(q[1]-k),Math.floor(q[2]+b)))safe=true;
    if(!safe)return;
  }
  if(!move(axis,d)&&ground){q[1]+=1.05;if(!blocked(q))vy=7.8}
}

// 落下後の復帰：足元を直し、体に重なるブロックは回収する
function respawn(){p=[...spawn]}

// 視線の先のブロックを探す
const ray=new THREE.Raycaster();
function pick(sx,sy){
  cam.updateMatrixWorld();
  ray.setFromCamera({x:sx/innerWidth*2-1,y:1-sy/innerHeight*2},cam);
  const o=ray.ray.origin,d=ray.ray.direction;let prev=null;
  for(let t=0;t<7;t+=.02){
    const c=[Math.floor(o.x+d.x*t),Math.floor(o.y+d.y*t),Math.floor(o.z+d.z*t)];
    if(get(...c))return{hit:c,prev};
    prev=c;
  }
}
function overlaps(q,c){
  return q[0]+.3>c[0]&&q[0]-.3<c[0]+1&&q[1]+1.6>c[1]&&q[1]<c[1]+1&&q[2]+.3>c[2]&&q[2]-.3<c[2]+1;
}
function act(sx,sy,put){
  if(!put&&hitDrone(...(locked?[innerWidth/2,innerHeight/2]:[sx,sy])))return;
  const r=pick(sx,sy);if(!r)return;
  if(!put){startBreak(r.hit);return}
  const c=r.prev;
  if(!c||!inside(...c)||!bag[sel]||overlaps(p,c))return;
  set(...c,bag[sel].t);take();rebuild(c[0],c[2]);hud();
}

// 移動と当たり判定
function blocked(q){
  for(let x=Math.floor(q[0]-.45);x<=Math.floor(q[0]+.45);x++)
  for(let y=Math.floor(q[1]);y<=Math.floor(q[1]+.9);y++)
  for(let z=Math.floor(q[2]-.45);z<=Math.floor(q[2]+.45);z++)
    if(get(x,y,z))return true;
  return false;
}
function move(axis,d){
  const q=[...p];q[axis]+=d;
  if(!blocked(q)){p=q;return true}
  return false;
}
// 敵ドローン3種。壊すと12秒後に別の場所へ現れる
const TYPES=[ // 大きさ、耐久、速さ、射撃間隔、威力、保つ距離、色
  {size:1,hp:3,speed:4,cool:1.2,dmg:5,keep:9,color:0x14161c},   // 標準型
  {size:.65,hp:1,speed:7.5,cool:.7,dmg:2,keep:5,color:0x3a414d}, // 偵察型
  {size:1.7,hp:10,speed:2.2,cool:2.2,dmg:9,keep:14,color:0x241416}, // 重装型
  {size:1.3,hp:5,speed:3.5,cool:1.4,dmg:6,keep:11,color:0x282a2f}]; // 折りたたみ型
const drones=[],bolts=[],boltGeo=new THREE.BoxGeometry(.05,.05,2.4),boltMat=new THREE.MeshBasicMaterial({color:0xff3b2f});
const droneBox=new THREE.BoxGeometry(1,1,1);
[0,3,0,1,1,2,0,1,3,0,1,2,0,1,0,3].forEach((kind,i)=>{
  const T=TYPES[kind],g=new THREE.Group(),rotors=[];
  // 上面を明るく、下面を暗くして角を立たせる
  const faces=c=>[.8,.62,1.3,.4,1,.5].map(k=>new THREE.MeshBasicMaterial({color:new THREE.Color(c).multiplyScalar(k)}));
  const black=faces(T.color),carbon=faces(0x2c313b),steel=faces(0xaeb4bf),gold=faces(0xa88a3c);
  const part=(m,sx,sy,sz,x,y,z,ry=0,rx=0)=>{const b=new THREE.Mesh(droneBox,m);b.scale.set(sx,sy,sz);b.position.set(x,y,z);b.rotation.set(rx,ry,0,'YXZ');g.add(b);return b};
  const bar=(m,x0,z0,x1,z1,y,w,h)=>part(m,w,h,Math.hypot(x1-x0,z1-z0),(x0+x1)/2,y,(z0+z1)/2,Math.atan2(x1-x0,z1-z0));
  if(kind==3){ // 平たい胴体、太い支柱、銀の留め具が付いた長い羽根
    part(black,.62,.17,.82,0,0,-.05);
    part(black,.44,.07,.62,0,.12,-.08);
    part(black,.52,.11,.24,0,-.025,.45,0,.28);             // 傾いた鼻先
    for(const x of[-.12,-.04,.04,.12])part(gold,.055,.006,.09,x,.158,0); // 金の刻印
    for(const e of[-1,1])part(gold,.025,.006,.3,e*.18,.158,-.22,e*.35);
    part(carbon,.14,.11,.14,0,-.14,.5);                    // 前に突き出たカメラ
    part(steel,.07,.07,.03,0,-.14,.58);
    const eye=part(boltMat,.05,.035,.02,.2,-.02,.58);
    for(const x of[-1,1])for(const z of[-1,1]){
      const mx=x*.55,mz=z*.46;
      bar(black,x*.24,z*.24,mx,mz,-.01,.18,.13);           // 太い腕
      part(black,.21,.36,.21,mx,-.08,mz,.78);part(carbon,.14,.1,.14,mx,-.3,mz,.78);
      const prop=new THREE.Group();prop.position.set(mx,.19,mz);prop.rotation.y=x*z*.6;g.add(prop);rotors.push(prop);
      for(const e of[-1,1]){const b=part(carbon,.38,.014,.1,e*.22,0,0,e*.18);prop.add(b)}
      part(steel,.09,.08,.09,mx,.21,mz,.78);part(steel,.05,.04,.05,mx,.27,mz);
    }
    g.visible=false;scene.add(g);
    drones.push({g,rotors,eye,T,life:0,wait:3+i*2,cool:2,flash:0});
    return;
  }
  const wide=kind==2?.6:.38;
  part(black,wide,.18,.62,0,0,-.04);                      // 胴体
  part(black,wide*.68,.09,.46,0,.13,-.08);                // 上部装甲
  part(black,wide*.74,.14,.26,0,-.01,.36,0,.3);           // 傾いた鼻先
  for(const e of[-1,1]){
    part(black,.16,.12,.42,e*wide*.52,0,.06,e*.35);       // 斜めの側面
    part(gold,.015,.012,.3,e*wide*.26,.181,-.06,e*.2);
  }
  part(carbon,.14,.12,.12,0,-.12,.42);                    // カメラ
  const eye=part(boltMat,.07,.07,.02,0,-.12,.49);
  for(const x of[-1,1])for(const z of[-1,1]){
    const mx=x*.66,mz=z*.54;
    bar(carbon,x*.14,z*.18,mx,mz,0,.11,.07);              // 腕
    part(black,.15,.17,.15,mx,.03,mz,.78);                // モーター
    part(steel,.06,.08,.06,mx,.16,mz,.78);
    const prop=new THREE.Group();prop.position.set(mx,.15,mz);prop.rotation.y=x*z;g.add(prop);rotors.push(prop);
    for(const e of[-1,1]){const b=part(carbon,.3,.012,.075,e*.17,0,0,e*.12);prop.add(b)}
    part(carbon,.06,.2,.08,mx,-.14,mz);                   // 脚
    if(kind==0){ // 折れ線のガード
      const pts=[[x*.66,z*.98],[x*.92,z*.98],[x*1.08,z*.74],[x*1.08,z*.36],[x*.9,z*.22]];
      for(let n=1;n<pts.length;n++)bar(black,...pts[n-1],...pts[n],.02,.035,.035);
      bar(black,mx,mz,...pts[0],.02,.035,.035);bar(black,mx,mz,...pts[4],.02,.035,.035);
    }
    if(kind==2)part(black,.2,.22,.24,mx,-.07,mz,.78);     // 太い脚部
  }
  if(kind==1){ // むき出しの骨組みとアンテナ
    for(const e of[-1,1]){part(carbon,.04,.04,.9,e*.25,-.1,0);part(steel,.018,.46,.018,e*.14,.36,-.3,0,-.5)}
    part(steel,.18,.07,.18,0,.22,-.12,.78);
  }
  if(kind==2){part(black,.22,.16,.4,0,-.2,.1);part(steel,.07,.07,.6,0,-.22,.54)} // 下部の砲
  g.visible=false;scene.add(g);
  drones.push({g,rotors,eye,T,life:0,wait:3+i*2,cool:2,flash:0});
});
const isSolid=v=>get(Math.floor(v.x),Math.floor(v.y),Math.floor(v.z));
const clearLine=(a,b)=>{const n=Math.ceil(a.distanceTo(b)/.4),v=new THREE.Vector3();for(let i=1;i<n;i++){v.lerpVectors(a,b,i/n);if(isSolid(v))return false}return true};
function updateDrones(dt){
  const me=new THREE.Vector3(p[0],p[1]+.45,p[2]);
  for(const d of drones){
    const q=d.g.position,T=d.T;
    if(!d.life){
      if((d.wait-=dt)>0)continue;
      const a=Math.random()*7;q.set(me.x+Math.cos(a)*24,me.y+12,me.z+Math.sin(a)*24);
      if(isSolid(q)){d.wait=1;continue}
      d.life=T.hp;d.cool=2;d.g.visible=true;
    }
    const to=me.clone().sub(q),flat=Math.hypot(to.x,to.z);
    const move=new THREE.Vector3(to.x,0,to.z).normalize().multiplyScalar(flat>T.keep?T.speed:flat<T.keep-3?-T.speed/2:0);
    move.y=Math.max(-3,Math.min(3,me.y+3-q.y));
    for(const o of drones){ // ドローン同士は離れる
      if(o==d||!o.life)continue;
      const away=q.clone().sub(o.g.position),l=away.length(),min=(T.size+o.T.size)*1.3;
      if(l>.01&&l<min)move.addScaledVector(away,(min-l)*3/l);
    }
    const next=q.clone().addScaledVector(move,dt);
    if(isSolid(next))q.y+=3*dt;else q.copy(next);
    d.g.rotation.y=Math.atan2(to.x,to.z);
    d.rotors.forEach(r=>r.rotation.y+=dt*40);
    d.flash-=dt;d.g.scale.setScalar(T.size*(d.flash>0?1.2:1));
    d.cool-=dt;
    d.eye.visible=d.cool>.3||(d.cool*24|0)%2==0;
    if(d.cool<=0&&flat<22&&clearLine(q,me)){
      const b=new THREE.Mesh(boltGeo,boltMat);b.position.copy(q);scene.add(b);
      if(T.size>1)b.scale.set(3,3,1);
      const v=me.clone().sub(q).normalize().multiplyScalar(48);b.lookAt(q.clone().add(v));
      bolts.push({b,v,t:1,dmg:T.dmg});d.cool=T.cool;
    }
  }
  for(let i=bolts.length-1;i>=0;i--){
    const o=bolts[i];o.t-=dt;
    let hit=false,wall=false;
    for(let k=0;k<6&&!hit&&!wall;k++){
      o.b.position.addScaledVector(o.v,dt/6);
      hit=o.b.position.distanceTo(me)<.6;wall=!!isSolid(o.b.position);
    }
    if(hit&&!guarding){hurtFx();setHp(hp-o.dmg);hurtWait=5;const k=o.dmg*1.2/o.v.length();vel[0]+=o.v.x*k;vel[1]+=o.v.y*k;vel[2]+=o.v.z*k} // 被弾の反動
    if(hit||wall||o.t<=0){scene.remove(o.b);bolts.splice(i,1)}
  }
}
// 撃墜数・被ダメージ演出・ガード
const div=id=>{const e=document.createElement('div');e.id=id;document.body.appendChild(e);return e};
const killsEl=div('kills'),hurtEl=div('hurt'),guardEl=div('guard');
let kills=0,guarding=false,mouseGuard=false,shake=0;
const showKills=()=>killsEl.textContent='撃墜 '+kills;showKills();
function hurtFx(){
  shake=.3;
  hurtEl.classList.remove('on');void hurtEl.offsetWidth;hurtEl.classList.add('on');
}
// 右ボタンを押している間だけガード。左右同時押しにも対応するためmouseイベントを使う
addEventListener('mousedown',e=>{
  if(!playing)return;
  if(e.button==2)mouseGuard=true;
  if(e.button==0&&locked)trigger=true;
});
addEventListener('mouseup',e=>{if(e.button==2)mouseGuard=false;if(e.button==0)trigger=false});
addEventListener('blur',()=>mouseGuard=false);
document.addEventListener('pointerlockchange',()=>{if(!document.pointerLockElement)mouseGuard=false});
function updateGuard(dt){
  shake=Math.max(0,shake-dt);
  guarding=mouseGuard; // 右ボタンを押している間
  guardEl.className=guarding?'on':'';
  guardEl.textContent=guarding?'ガード中（射撃不可）':'右クリック長押し：ガード';
}
// サンデヴィスタ：Eを押している間、敵と敵弾がスローになり残像が出る
const SANDY_SLOW=.15;
const sandyEl=div('sandy'),sandyFx=div('sandyfx');
let sandy=false,ghostWait=0;
const ghosts=[];
// 画面の残像：前のフレームを重ねて描く
const trail=document.createElement('canvas');trail.id='trail';ren.domElement.after(trail);
const tctx=trail.getContext('2d');
function updateSandy(dt){
  const was=sandy;sandy=!!keys.KeyE;
  if(sandy&&!was){trail.width=ren.domElement.width>>1;trail.height=ren.domElement.height>>1;tctx.globalAlpha=1;tctx.drawImage(ren.domElement,0,0,trail.width,trail.height)}
  document.body.classList.toggle('sandy',sandy);
  sandyEl.textContent=sandy?'サンデヴィスタ発動中':'E長押し：サンデヴィスタ';
  return sandy?dt*SANDY_SLOW:dt; // 敵側に流れる時間
}
function addGhost(src){
  const m=new THREE.MeshBasicMaterial({color:new THREE.Color().setHSL((performance.now()/1500)%1,1,.6),transparent:true,depthWrite:false});
  const g=src.clone();g.traverse(o=>{if(o.isMesh)o.material=m});
  scene.add(g);ghosts.push({g,m,t:.45});
}
function updateGhosts(dt){
  for(let i=ghosts.length-1;i>=0;i--){
    const o=ghosts[i];o.t-=dt;o.m.opacity=Math.max(0,o.t);
    if(o.t<=0){scene.remove(o.g);o.m.dispose();ghosts.splice(i,1)}
  }
  if(sandy&&(ghostWait-=dt)<=0){
    ghostWait=.15;
    for(const d of drones)if(d.life&&d.g.position.distanceTo(cam.position)<30)addGhost(d.g);
    if(third)addGhost(myDrone);
  }
}
function drawTrail(){
  if(!sandy)return;
  tctx.globalAlpha=.3;tctx.drawImage(ren.domElement,0,0,trail.width,trail.height);
}
function resetSandy(){keys.KeyE=false}
function hurtDrone(d,n){
  d.flash=.1;d.life=Math.max(0,d.life-n);
  if(!d.life){kills++;showKills();const q=d.g.position;d.g.visible=false;d.wait=12;burst([Math.floor(q.x),Math.floor(q.y),Math.floor(q.z)],10)}
}
function aim(sx,sy){
  cam.updateMatrixWorld();
  ray.setFromCamera({x:sx/innerWidth*2-1,y:1-sy/innerHeight*2},cam);
  return ray.ray;
}
// 射線上のドローンを近い順に返す（壁の手前まで）
function targets(r,range){
  let wall=0;const v=new THREE.Vector3();
  while(wall<range&&!isSolid(r.at(wall,v)))wall+=.25;
  const list=drones.filter(d=>d.life&&r.distanceSqToPoint(d.g.position)<(.85*d.T.size)**2)
    .map(d=>({d,t:d.g.position.distanceTo(r.origin)})).filter(o=>o.t<wall+.5).sort((a,b)=>a.t-b.t);
  return{list,wall};
}
function resetDrones(){
  drones.forEach((d,i)=>{d.life=0;d.g.visible=false;d.wait=3+i*2});
  bolts.splice(0).forEach(o=>scene.remove(o.b));
}

// 自機：折りたたみ型ドローンを青い目にして後ろから見る
const myDrone=drones[1].g.clone();
const selfEye=new THREE.MeshBasicMaterial({color:0x4fc3ff});
myDrone.traverse(o=>{if(o.material==boltMat)o.material=selfEye});
myDrone.visible=true;myDrone.scale.setScalar(.9);scene.add(myDrone);
const selfProps=myDrone.children.filter(o=>o.type=='Group');
const vel=[0,0,0],beams=[];let trigger=false,shotWait=0;
function shoot(sx,sy){
  if(shotWait>0||guarding)return;shotWait=.22;
  const r=aim(sx,sy),{list,wall}=targets(r,30),end=new THREE.Vector3();
  if(list[0]){end.copy(list[0].d.g.position);hurtDrone(list[0].d,1)}else r.at(Math.min(wall,30),end);
  // 一人称では画面の下側から撃つ
  const from=third?new THREE.Vector3(p[0],p[1]+.35,p[2]):cam.localToWorld(new THREE.Vector3(.18,-.16,-.5));
  const m=new THREE.Mesh(droneBox,selfEye);
  m.position.lerpVectors(from,end,.5);m.scale.set(.04,.04,from.distanceTo(end));m.lookAt(end);
  scene.add(m);beams.push({m,t:.07});
}
function fly3d(dt){
  const f=(keys.KeyW||keys.ArrowUp?1:0)-(keys.KeyS||keys.ArrowDown?1:0)+joy[1];
  const s=(keys.KeyD||keys.ArrowRight?1:0)-(keys.KeyA||keys.ArrowLeft?1:0)+joy[0];
  const boost=keys.ShiftLeft||keys.ShiftRight;
  const n=(boost?30:16)/Math.max(1,Math.hypot(f,s));
  const c=Math.cos(pitch); // 前後は視点の向き（上下も含む）、左右は水平
  const want=[(-Math.sin(yaw)*c*f+Math.cos(yaw)*s)*n,Math.sin(pitch)*f*n,(-Math.cos(yaw)*c*f-Math.sin(yaw)*s)*n];
  for(let a=0;a<3;a++){
    // 反対へ切り返すときは強く効かせる
    const goal=a==1&&!want[1]?-1.2:want[a]; // 上下の入力がなければ重力でゆっくり沈む
    vel[a]+=(goal-vel[a])*Math.min(1,dt*(want[a]*vel[a]<0?7:want[a]?4:2));
    const steps=Math.max(1,Math.ceil(Math.abs(vel[a]*dt)/.4));
    for(let k=0;k<steps;k++)if(!move(a,vel[a]*dt/steps)){vel[a]=Math.abs(vel[a])>6?-vel[a]*.4:0;break} // 速いと壁で跳ね返る
  }
  p[0]=Math.max(-60,Math.min(188,p[0]));p[2]=Math.max(-60,Math.min(188,p[2]));p[1]=Math.min(70,p[1]);
  shotWait-=dt;if(trigger)shoot(innerWidth/2,innerHeight/2);
}
let third=false; // 基本は一人称。Vキーで後ろからの視点に切り替え
addEventListener('keydown',e=>{if(playing&&e.code=='KeyV'&&!e.repeat)third=!third});
function view(dt){
  for(let i=beams.length-1;i>=0;i--)if((beams[i].t-=dt)<=0){scene.remove(beams[i].m);beams.splice(i,1)}
  const fx=-Math.sin(yaw),fz=-Math.cos(yaw),c=Math.cos(pitch),sn=Math.sin(pitch);
  myDrone.position.set(p[0],p[1]+.45,p[2]);
  const roll=(vel[0]*Math.cos(yaw)-vel[2]*Math.sin(yaw))*.005; // 横移動で傾く
  myDrone.rotation.set(-pitch,yaw+Math.PI,roll*3,'YXZ');
  myDrone.visible=third;
  selfProps.forEach(o=>o.rotation.y+=dt*40);
  cam.position.copy(myDrone.position);cam.rotation.set(pitch,yaw,-roll,'YXZ');
  if(third){ // 壁があれば手前に寄せる
    const off=new THREE.Vector3(-fx*c*3-fx*sn,-sn*3+c,-fz*c*3-fz*sn),v=new THREE.Vector3();
    let k=0;while(k<1){v.copy(myDrone.position).addScaledVector(off,k+.05);if(isSolid(v))break;k+=.05}
    cam.position.addScaledVector(off,k);
  }
}

// 体力：しばらくすると回復。0になると開始地点へ戻る
let hp=100,hurtWait=0,last=0;
function setHp(v){
  const before=Math.ceil(hp);hp=Math.max(0,Math.min(100,v));
  if(Math.ceil(hp)==before)return;
  const el=$('hp');
  for(const bar of el.querySelectorAll('i,u'))bar.style.width=hp+'%';
  el.querySelector('b').textContent=Math.ceil(hp);
}
function loop(now){
  requestAnimationFrame(loop);
  const dt=Math.min((now-last)/1000,.04);last=now;
  if(playing){
    fly3d(dt);
    if(p[1]<-12)respawn();
    updateGuard(dt);
    updateDrones(updateSandy(dt));
    if(hp<=0){respawn();vel.fill(0);setHp(100);resetDrones();resetSandy()}
    else if((hurtWait-=dt)<=0)setHp(hp+4*dt);
  }
  animate(now,dt);
  view(dt);
  if(shake>0){cam.position.x+=(Math.random()-.5)*shake*.5;cam.position.y+=(Math.random()-.5)*shake*.5}
  updateGhosts(dt);
  ren.render(scene,cam);
  drawTrail();
}
prewarm();
requestAnimationFrame(loop);
