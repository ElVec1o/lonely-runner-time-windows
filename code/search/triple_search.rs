// Independent reviewer checker. Exact integer rationals, overflow-checked.
use std::collections::BTreeSet; use std::env;
#[derive(Clone,Copy)] struct Q{n:i128,d:i128}
fn q(n:i128,d:i128)->Q{Q{n,d}}
fn lt(a:Q,b:Q)->bool{a.n*b.d<b.n*a.d}
fn le(a:Q,b:Q)->bool{a.n*b.d<=b.n*a.d}
fn fdiv(a:i128,b:i128)->i128{a.div_euclid(b)}
// subtract B(w)=union (zN-1,zN+1)/(Nw) from closed set g
fn cut(g:&[(Q,Q)],w:i128,n:i128,out:&mut Vec<(Q,Q)>){
 out.clear();
 for &(a,b) in g{
  let mut lo=a; let mut alive=true;
  // first z with (zN+1)/(Nw) > a
  let mut z=fdiv(a.n*n*w - a.d, a.d*n)+1;
  loop{ let l=q(z*n-1,n*w); let r=q(z*n+1,n*w);
   if !lt(l,b){break}
   if le(lo,l){out.push((lo,l));}
   if lt(b,r){alive=false;break}
   if lt(lo,r){lo=r;}
   z+=1; }
  if alive && le(lo,b){out.push((lo,b));}
 }
}
struct S{m:i128,n:i128,sn:i128,sd:i128,fails:BTreeSet<[i128;3]>,fam:Vec<(Vec<i128>,&'static str)>,maxlast:i128,nodes:u64}
fn rec(s:&mut S,g:&[(Q,Q)],r:i128,wmin:i128,pre:&mut Vec<i128>){
 // longest component a/b
 let (mut a,mut b)=(0i128,1i128);
 for &(x,y) in g{let ln=y.n*x.d-x.n*y.d; let ld=x.d*y.d; if ln*b>a*ld{a=ln;b=ld;}}
 if g.is_empty()||a==0{ s.fam.push((pre.clone(), if g.is_empty(){"empty"}else{"points"})); return; }
 let n=s.n; assert!(n>2*r,"threshold lemma not applicable");
 let mut buf=Vec::new(); let mut w=wmin;
 loop{
  // explore only w below the proved threshold (times slack sn/sd)
  let inside= if r>=2 { w*n*(n-2*r)*a*s.sd < 2*r*(n+2)*b*s.sn } else { w*n*a*s.sd < 2*b*s.sn };
  if !inside{break}
  cut(g,w,n,&mut buf); s.nodes+=1; pre.push(w);
  if r==1{ if w>s.maxlast{s.maxlast=w;} if buf.is_empty(){s.fails.insert([pre[0],pre[1],pre[2]]);} }
  else { let g2=buf.clone(); rec(s,&g2,r-1,w,pre); }
  pre.pop(); w+=1;
 }
}
fn decide(m:i128,n:i128,sn:i128,sd:i128)->S{
 let mut s=S{m,n,sn,sd,fails:BTreeSet::new(),fam:vec![],maxlast:0,nodes:0};
 let g=vec![(q(1,n),q(n-1,m*n))]; let mut pre=vec![]; let w0=s.m+1;
 rec(&mut s,&g,3,w0,&mut pre); s
}
fn good(v:i128,p:i128,d:i128,n:i128)->bool{let r=(v*p).rem_euclid(d); r.min(d-r)*n>=d}
// brute: good set closed; its min is 1/N or the right end of a bad interval
fn brute_fail(m:i128,n:i128,t:&[i128;3])->bool{
 let ok=|p:i128,d:i128|->bool{ p*n>=d && p*m*n<=(n-1)*d && t.iter().all(|&v|good(v,p,d,n)) };
 if ok(1,n){return false}
 for &w in t{ let d=n*w; let mut z=0; loop{let p=z*n+1; if p*m*n>(n-1)*d{break} if ok(p,d){return false} z+=1;} }
 true
}
fn gcd(a:i128,b:i128)->i128{if b==0{a}else{gcd(b,a%b)}}
fn main(){
 let a:Vec<String>=env::args().collect(); let mode=a[1].as_str();
 let p=|i:usize|->i128{a[i].parse().unwrap()};
 match mode{
 // dec lo hi shift sn sd : N=m+shift
 "dec"=>{for m in p(2)..=p(3){let s=decide(m,m+p(4),p(5),p(6));
   println!("m={} N={} slack={}/{} fails={} families={} maxlast={} nodes={}",m,m+p(4),p(5),p(6),s.fails.len(),s.fam.len(),s.maxlast,s.nodes);
   if !s.fails.is_empty(){println!("  first {:?} last {:?}",s.fails.iter().next().unwrap(),s.fails.iter().last().unwrap());}
   for f in s.fam.iter().take(4){println!("  family {:?} {}",f.0,f.1);} }}
 // box m shift B sn sd : brute over 1..B vs decision procedure
 "box"=>{let m=p(2);let n=m+p(3);let bb=p(4);
   let mut br=BTreeSet::new(); let mut low=0u64; let mut tot=0u64;
   for x in 1..=bb{for y in x..=bb{for z in y..=bb{tot+=1; if brute_fail(m,n,&[x,y,z]){ if x>m{br.insert([x,y,z]);}else{low+=1;} }}}}
   let s=decide(m,n,p(5),p(6));
   let ds:BTreeSet<[i128;3]>=s.fails.iter().filter(|t|t[2]<=bb).cloned().collect();
   let infam=|t:&[i128;3]|s.fam.iter().any(|f|f.0.iter().enumerate().all(|(i,v)|t[i]==*v)); let famhit=br.difference(&ds).filter(|t|infam(t)).count(); println!("  covered_by_point_families={}",famhit); let missed=br.difference(&ds).filter(|t|!infam(t)).count(); let extra=ds.difference(&br).count();
   println!("m={} N={} B={} slack={}/{} triples={} brute_fail(all>m)={} brute_fail(some<=m)={} dec_in_box={} dec_total={} families={} missed={} extra={}",m,n,bb,p(5),p(6),tot,br.len(),low,ds.len(),s.fails.len(),s.fam.len(),missed,extra);
   for t in br.difference(&ds).filter(|t|!infam(t)).take(3){println!("  missed {:?}",t);}
   for t in br.iter().take(4){println!("  fail {:?}",t);} }
 // wit mlo mhi umax pickmax
 "wit"=>{let (mut tests,mut bad,mut out)=(0u64,0u64,0u64); let pm=p(5)==1;
   for m in p(2)..=p(3){let n=m+4; let tt=m*(m+2)/3;
    for s1 in 1..=tt{for s2 in s1..=tt{
     let u:Vec<i128>=(1..=4).filter(|j|s1%(m+j)!=0&&s2%(m+j)!=0).collect(); assert!(u.len()>=2);
     let l=u.iter().fold(1,|l,j|l*(m+j)/gcd(l,m+j));
     let j0=if pm{*u.last().unwrap()}else{u[0]};
     let k=m*(m+2)/(3*l)+1; assert!(3*k*l>m*(m+2) && (k==1 || 3*(k-1)*l<=m*(m+2)));
     for w in (0..p(4)).map(|i|(k+i)*l){ assert!(3*w>m*(m+2)); tests+=1;
      let d=(m+j0)*n*w; let pp=n*w+m+j0;
      if !(pp*n>=d && pp*m*n<=(n-1)*d){out+=1}
      if !(good(s1,pp,d,n)&&good(s2,pp,d,n)&&good(w,pp,d,n)){bad+=1} } }}}
   println!("wit m={}..{} umax={} pickmax={} tests={} bad={} outside={}",p(2),p(3),p(4),pm,tests,bad,out);}
 // algebra checks of the lemma inequalities
 "alg"=>{let mut v=0u64; for m in 3..=p(2){
    let tt3=m*(m+2); // 3T
    for i in 1..=4{for j in i+1..=4{let l=(m+i)*(m+j)/gcd(m+i,m+j); if 3*l<=tt3 || 3*l<(m+1)*(m+4){v+=1}}}
    for (x,y,z,g) in [(1,2,3,2),(2,3,4,2),(1,2,4,6),(1,3,4,6)]{let (x,y,z)=(m+x,m+y,m+z); let l2=x*y/gcd(x,y); let l=l2*z/gcd(l2,z); if l*g<x*y*z{v+=1}}
    if m>=10 && !((m-2)*(m+2)>=6*(m+6)){v+=1}
    if m>=26 && !(m*(m+2)*(m+3)>=24*(m+1)*(m+6)){v+=1} }
   println!("alg violations={}",v);
   let f=|m:i128|m*(m+2)*(m+3)-24*(m+1)*(m+6);
   for m in [9,10,15,16,17,18,25,26]{println!("m={} c3diff={} c2diff={} c2step={}",m,(m-2)*(m+2)-6*(m+6),f(m),f(m+1)-f(m));}}
 _=>{}
 }
}
