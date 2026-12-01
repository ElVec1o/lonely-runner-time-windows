// Independent certificate checker. No code shared with cert.rs. Own signed bignum (base 1e9).
use std::cmp::Ordering::*;
use std::collections::{HashMap,HashSet};
#[derive(Clone,Debug)] struct B{neg:bool,m:Vec<u32>}
const BASE:u64=1_000_000_000;
fn trim(v:&mut Vec<u32>){while v.last()==Some(&0){v.pop();}}
fn mcmp(a:&[u32],b:&[u32])->std::cmp::Ordering{a.len().cmp(&b.len()).then_with(||a.iter().rev().cmp(b.iter().rev()))}
fn madd(a:&[u32],b:&[u32])->Vec<u32>{let mut r=vec![];let mut c=0u64;for i in 0..a.len().max(b.len()){let s=c+*a.get(i).unwrap_or(&0) as u64+*b.get(i).unwrap_or(&0) as u64;r.push((s%BASE) as u32);c=s/BASE;}if c>0{r.push(c as u32);}r}
fn msub(a:&[u32],b:&[u32])->Vec<u32>{let mut r=vec![];let mut br=0i64;for i in 0..a.len(){let mut s=a[i] as i64-br-*b.get(i).unwrap_or(&0) as i64;br=0;if s<0{s+=BASE as i64;br=1;}r.push(s as u32);}assert!(br==0);trim(&mut r);r}
impl B{
 fn i(x:i64)->B{let mut u=x.unsigned_abs();let mut m=vec![];while u>0{m.push((u%BASE) as u32);u/=BASE;}B{neg:x<0,m}}
 fn add(&self,o:&B)->B{if self.neg==o.neg{B{neg:self.neg,m:madd(&self.m,&o.m)}}else{match mcmp(&self.m,&o.m){Equal=>B::i(0),Greater=>B{neg:self.neg,m:msub(&self.m,&o.m)},Less=>B{neg:o.neg,m:msub(&o.m,&self.m)}}}}
 fn sub(&self,o:&B)->B{let mut n=o.clone();if !n.m.is_empty(){n.neg=!n.neg;}self.add(&n)}
 fn mul(&self,o:&B)->B{if self.m.is_empty()||o.m.is_empty(){return B::i(0);}let mut r=vec![0u64;self.m.len()+o.m.len()+1];for i in 0..self.m.len(){let mut c=0u64;for j in 0..o.m.len(){let s=r[i+j]+self.m[i] as u64*o.m[j] as u64+c;r[i+j]=s%BASE;c=s/BASE;}let mut k=i+o.m.len();while c>0{let s=r[k]+c;r[k]=s%BASE;c=s/BASE;k+=1;}}let mut m:Vec<u32>=r.into_iter().map(|x|x as u32).collect();trim(&mut m);B{neg:self.neg!=o.neg,m}}
 fn negative(&self)->bool{self.neg&&!self.m.is_empty()}
 fn zero(&self)->bool{self.m.is_empty()}
}
struct Fam{k:i64,p:Vec<i64>,h:Vec<i64>,big:Vec<Vec<i64>>}
impl Fam{
 fn nsp(&self)->usize{self.p.len()+self.h.len()+self.big.len()}
 // integrality of every big speed for all y: j is linear in y, so y=0,1 suffice
 fn integral(&self,r:i64,md:i64)->bool{self.big.iter().all(|b|{let d=b[1]-b[0];[r,r+md].iter().all(|&nv|(b[2]*(nv-b[1])+b[3]-b[4])%d==0)})}
 fn speed(&self,i:usize,nv:i64)->i64{let np=self.p.len();let nh=self.h.len();if i<np{nv-self.p[i]}else if i<np+nh{2*nv-2*self.h[i-np]-1}else{let b=&self.big[i-np-nh];let d=b[1]-b[0];let num=b[2]*(nv-b[1])+b[3]-b[4];assert!(num%d==0);(num/d).checked_mul(nv-b[0]).unwrap()-b[3]}}
}
fn read_fams(path:&str)->Vec<Fam>{std::fs::read_to_string(path).unwrap().lines().map(|line|{let mut it=line.split('|');let k=it.next().unwrap().parse().unwrap();
 let mut nums=|pre:&str|->Vec<i64>{let s=it.next().unwrap().strip_prefix(pre).unwrap();s.split(',').filter(|t|!t.is_empty()).map(|t|t.parse().unwrap()).collect()};
 let p=nums("P=");let h=nums("H=");let bs=it.next().unwrap().strip_prefix("B=").unwrap();let big=bs.split(';').filter(|t|!t.is_empty()).map(|t|t.split(',').map(|x|x.parse().unwrap()).collect()).collect();Fam{k,p,h,big}}).collect()}
#[derive(Clone)] struct C{f:usize,r:i64,md:i64,y1:i64,tn:Vec<i64>,td:Vec<i64>,z:Vec<Vec<i64>>}
fn pl(s:&str)->Vec<i64>{s.split(',').map(|x|x.parse().unwrap()).collect()}
fn pev(p:&[i64],y:i64)->B{let by=B::i(y);p.iter().rev().fold(B::i(0),|a,&c|a.mul(&by).add(&B::i(c)))}
const NPT:usize=9;
fn fwd_nonneg(mut v:Vec<B>)->bool{while !v.is_empty(){if v[0].negative(){return false;}v=(1..v.len()).map(|i|v[i].sub(&v[i-1])).collect();}true}
#[derive(Clone,Copy)] struct Mu{speed_off:Option<(usize,i64)>}
// returns (valid, tightness per speed: +1 lower bound identically tight, -1 upper identically tight)
fn verify(f:&Fam,c:&C,mu:Mu)->(bool,Vec<i32>){
 let nsp=f.nsp();let mut tight=vec![0;nsp];
 if c.md<=0||c.md%2520!=0||c.r<0||c.r>=c.md||c.y1<0||c.z.len()!=nsp||c.tn.len()>4||c.td.len()>4||c.z.iter().any(|z|z.len()>3){return(false,tight);}
 if !f.integral(c.r,c.md){return(false,tight);}
 let mut cols:Vec<Vec<B>>=vec![Vec::with_capacity(NPT);4+2*nsp];
 for i in 0..NPT{let y=c.y1+i as i64;let nv=c.r+c.md*y;let n=B::i(nv);let tn=pev(&c.tn,y);let td=pev(&c.td,y);let one=B::i(1);
  cols[0].push(td.sub(&one));cols[1].push(n.mul(&tn).sub(&td));
  cols[2].push(n.sub(&one).mul(&td).sub(&B::i(nv-f.k-1).mul(&n).mul(&tn)));cols[3].push(B::i(nv-f.k-2));
  for s in 0..nsp{let mut wv=f.speed(s,nv);if let Some((j,d))=mu.speed_off{if j==s{wv+=d;}}let w=B::i(wv);let z=pev(&c.z[s],y);
   let frac=w.mul(&tn).sub(&z.mul(&td));cols[4+2*s].push(n.mul(&frac).sub(&td));cols[5+2*s].push(n.mul(&td.sub(&frac)).sub(&td));}}
 for s in 0..nsp{if cols[4+2*s].iter().all(|x|x.zero()){tight[s]=1;}if cols[5+2*s].iter().all(|x|x.zero()){tight[s]=-1;}}
 (cols.into_iter().all(fwd_nonneg),tight)}
// direct existence of a good time at actual small N: the good set is closed, so its least point is the left window end or a point w t = z + 1/N
fn direct_good(f:&Fam,nv:i64)->bool{let m=(nv-f.k-1) as i128;let n=nv as i128;let ws:Vec<i128>=(0..f.nsp()).map(|i|f.speed(i,nv) as i128).collect();
 let ok=|a:i128,b:i128|->bool{ a*n>=b && a*m*n<=(n-1)*b && ws.iter().all(|&w|{let x=(w*a).rem_euclid(b);n*x>=b&&n*(b-x)>=b})};
 if ok(1,n){return true;}
 for &w in &ws{if w<=0{return false;}let mut z=0;loop{let a=z*n+1;let b=n*w;if a*m*n>(n-1)*b{break;}if ok(a,b){return true;}z+=1;}}false}
fn main(){
 let a:Vec<String>=std::env::args().collect();let fams=read_fams(&a[1]);let text=std::fs::read_to_string(&a[2]).unwrap();let neg=a.get(3).map_or(false,|s|s=="neg");
 let certs:Vec<C>=text.lines().map(|l|{let t:Vec<&str>=l.split(' ').collect();C{f:t[0].parse().unwrap(),r:t[1].parse().unwrap(),md:t[2].parse().unwrap(),y1:t[3].parse().unwrap(),tn:pl(t[4]),td:pl(t[5]),z:t[6].split(';').map(pl).collect()}}).collect();
 let(mut okc,mut bad)=(0u64,0u64);let mut have:HashMap<(usize,i64),i64>=HashMap::new();let mut maxnf=0;
 let mut rej=[[0u64;2];5];let mut notight=0u64;let t0=std::time::Instant::now();let mut last=t0;
 for(ci,c)in certs.iter().enumerate(){
  if last.elapsed().as_secs()>=20{last=std::time::Instant::now();println!("PROGRESS {}/{} ok {} bad {}",ci,certs.len(),okc,bad);}
  let f=&fams[c.f];let(v,tight)=verify(f,c,Mu{speed_off:None});
  if !v{bad+=1;if bad<=5{println!("REJECT cert line {}",ci+1);}continue;}
  okc+=1;if c.md==2520{assert!(have.insert((c.f,c.r),c.y1).is_none());}maxnf=maxnf.max(c.r+c.md*c.y1);
  if neg{
   let mut test=|slot:usize,v:bool|{rej[slot][1]+=1;if !v{rej[slot][0]+=1;}};
   match(0..f.nsp()).find(|&s|tight[s]!=0){
    Some(s)=>{let d=-(tight[s] as i64);test(0,verify(f,c,Mu{speed_off:Some((s,d))}).0);
      let mut e=c.clone();e.tn[0]-=tight[s] as i64;test(1,verify(f,&e,Mu{speed_off:None}).0);}
    None=>{notight+=1;}}
   let mut e=c.clone();let s=ci%f.nsp();e.z[s][0]+=1;test(2,verify(f,&e,Mu{speed_off:None}).0);
   let mut e=c.clone();e.r=(e.r+1)%e.md;test(3,verify(f,&e,Mu{speed_off:None}).0);
   // time moved by a whole unit period 1/N-scale
   let mut e=c.clone();if e.tn.len()<2{e.tn.push(0);}e.tn[1]+=e.md;test(4,verify(f,&e,Mu{speed_off:None}).0);
  }
 }
 // completeness and the instances below the certificate threshold
 let(mut pairs,mut missing,mut small,mut smallfail)=(0u64,0u64,0u64,0u64);let mut miss315=HashSet::new();
 for(fi,f)in fams.iter().enumerate(){for r in 0..2520i64{if !f.integral(r,2520){continue;}pairs+=1;match have.get(&(fi,r)){
   None=>{missing+=1;miss315.insert(r%315);}
   Some(&y1)=>{for y in 0..y1{let nv=r+2520*y;if nv<f.k+2||(0..f.nsp()).any(|i|f.speed(i,nv)<=0){continue;}small+=1;if !direct_good(f,nv){smallfail+=1;println!("SMALLFAIL fam {} N {}",fi,nv);}}}}}}
 let mut mv:Vec<_>=miss315.into_iter().collect();mv.sort();
 println!("SUMMARY check families={} certificate_lines={} accepted={} rejected={} integral_pairs={} pairs_without_certificate={} max_N_F={} below_N_F_instances={} below_N_F_without_good_time={} secs={}",fams.len(),certs.len(),okc,bad,pairs,missing,maxnf,small,smallfail,t0.elapsed().as_secs());
 if a.get(3).map_or(false,|s|s=="transplant"){
  let mut byf:HashMap<usize,Vec<&C>>=HashMap::new();for c in &certs{byf.entry(c.f).or_default().push(c);}
  let(mut tried,mut acc)=(0u64,0u64);for(fi,f)in fams.iter().enumerate(){for r in 0..2520i64{if !f.integral(r,2520)||have.contains_key(&(fi,r)){continue;}
    for c in certs.iter().filter(|c|c.r==r).take(60){let mut e=(*c).clone();e.f=fi;e.y1=40;
     // keep only the time t(y); recompute floor values for THIS family at y=40,41,42
     let ev=|p:&[i64],y:i64|->i128{p.iter().rev().fold(0i128,|a,&c|a.checked_mul(y as i128).unwrap()+c as i128)};
     e.z=(0..f.nsp()).map(|sp|{let v:Vec<i128>=(40..43).map(|y|{let nv=r+2520*y;(f.speed(sp,nv) as i128*ev(&e.tn,y)).div_euclid(ev(&e.td,y).max(1))}).collect();
       let d2=(v[2]-2*v[1]+v[0])/2;let b=v[1]-v[0]-d2*81;let c0=v[0]-b*40-d2*1600;vec![c0 as i64,b as i64,d2 as i64]}).collect();
     tried+=1;if verify(f,&e,Mu{speed_off:None}).0{acc+=1;}}let _=&byf;}}
  println!("TRANSPLANT onto uncovered-by-certificate pairs: tried {} accepted {}",tried,acc);}
 if !mv.is_empty(){println!("missing pairs: classes mod 315 ({}) {:?}",mv.len(),mv);}
 if neg{let names=["tight speed shifted by 1 across its bound","time moved by -/+ 1/td across the tight bound","one floor value Z+1","residue class shifted by 1","time numerator leading shift"];
  for i in 0..5{println!("NEG {}: rejected {}/{}",names[i],rej[i][0],rej[i][1]);}println!("certificates with no identically tight speed: {}",notight);}
}
