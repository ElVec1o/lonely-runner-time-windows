// referee checks, exact i128
#[derive(Clone,Copy,Debug)] struct Q(i128,i128);
fn g(a:i128,b:i128)->i128{if b==0{a.abs()}else{g(b,a%b)}}
fn q(a:i128,b:i128)->Q{let d=g(a,b).max(1);let s=if b<0{-1}else{1};Q(s*a/d,s*b/d)}
fn add(a:Q,b:Q)->Q{q(a.0*b.1+b.0*a.1,a.1*b.1)} fn sub(a:Q,b:Q)->Q{add(a,Q(-b.0,b.1))}
fn mul(a:Q,b:Q)->Q{q(a.0*b.0,a.1*b.1)}
fn le(a:Q,b:Q)->bool{a.0.checked_mul(b.1).unwrap()<=b.0.checked_mul(a.1).unwrap()}
fn lt(a:Q,b:Q)->bool{!le(b,a)}
// good at level 1/lv for speed s at time t
fn good(s:i128,t:Q,lv:i128)->bool{let x=(s*t.0).rem_euclid(t.1);let d=x.min(t.1-x);d*lv>=t.1}
fn good_on(s:i128,n:i128,lo:Q,hi:Q)->bool{let z=(s*lo.0).div_euclid(lo.1);
 le(q(z*n+1,n),mul(Q(s,1),lo)) && le(mul(Q(s,1),hi),q((z+1)*n-1,n))}
// does [lo,hi] contain a time good (>=1/lv) for all speeds: sweep exact
fn witness(sp:&[i128],lv:i128,lo:Q,hi:Q)->Option<Q>{
 let mut t=lo;
 loop{ let mut moved=false;
  for &w in sp{ if !good(w,t,lv){ // jump to right end of bad interval
     let x=w*t.0; // z nearest
     let z=(2*x+t.1).div_euclid(2*t.1); t=q(z*lv+1,lv*w); moved=true; if lt(hi,t){return None;} } }
  if !moved{return Some(t);} } }
fn main(){
 // 1. chain
 let mut bad=0;
 for s in 0i128..=3000{let n=315*s+64;let m=n-10;
  let (p,x,y)=((n-4)*(n-9)/5,(n-2)*(n-8)/7,n*(n-10)/9);
  let ch=[(y,(n-10)/9),(n-1,1),(x,(n-8)/7),(n-3,1),(p,(n-9)/5),(n-5,1),(n-6,1),(n-7,1),(n-8,1),(x,(n-1)/7),(p,(n-4)/5),(y,(n-1)/9)];
  let tab=[(n-1,1),(5*n+9,7),(5*n-5,7),(n+21,5),(n+11,5),(n-11,1),(n-13,1),(n-15,1),(5*n-40,7),(5*n*n-113*n+332,35),(5*n*n-131*n+324,45)];
  for i in 0..11{let(w,z)=ch[i];let(w2,z2)=ch[i+1];let sl=w+w2-n*(z2*w-z*w2);
   if sl<=0||sl*tab[i].1!=tab[i].0{bad+=1;if bad<30{println!("slack s={} i={} got {} tab {}/{}",s,i+1,sl,tab[i].0,tab[i].1);}}}
  if !(ch[0].1*n-1 < ch[0].0){bad+=1}
  if m*(ch[11].1*n+1)-(n-1)*ch[11].0!=m{bad+=1}
 }
 println!("chain bad={}",bad);
 for (m,w) in [(54i128,vec![56i128,57,58,59,61,63,384,496,660]),(259,vec![261,262,263,264,266,268,7801,9879,13780])]{
  let n=m+10; let r=witness(&w,n,q(1,n),q(n-1,m*n)); println!("m={} window witness {:?}",m,r);
  let t= if m==54{q(17,117)}else{q(133,534)};
  let mut all=true; for j in 1..=m{all&=good(j,t,n);} for &v in &w{all&=good(v,t,n);} println!(" extra time good={}",all);
  for i in 0..9{let mut v=w.clone();v.remove(i); if witness(&v,n,q(1,n),q(n-1,m*n)).is_none(){println!(" deletion {} still covers",w[i]);}}
 }
 // 2. J3 controls
 for m in 4i128..=12{ for variant in 0..2{
  let (lo,hi)= if variant==0{(q(1,m+4),q(m+3,m*(m+4)))}else{(q(1,m+3),q(m+2,m*(m+3)))};
  let lv=m+3; let mut found=None;
  'o: for a in 1..=80i128{for b in a..=80{for c in b..=80{ let mut sp:Vec<i128>=(1..=m).collect(); sp.extend([a,b,c]);
    if witness(&sp,lv,lo,hi).is_none(){found=Some((a,b,c));break 'o;}}}}
  println!("J3ctl m={} variant{} fail={:?}",m,variant,found);}}
 { let mut sp:Vec<i128>=(1..=5).collect(); sp.extend([6,8,14]);
   println!("6,8,14 paper-interval {:?} lean-interval {:?}",witness(&sp,8,q(1,9),q(8,45)),witness(&sp,8,q(1,8),q(7,40))); }
 // 3. totients
 let lim=20_000_000usize; let mut phi:Vec<u32>=(0..=lim as u32).collect();
 for p in 2..=lim{ if phi[p] as usize==p{ let mut k=p; while k<=lim{phi[k]-=phi[k]/p as u32;k+=p;}}}
 for k in [1u32,2,3,4,5,6,8,10,20,50,100,200,500,1000]{let mut mx=0;for x in 1..=lim{if phi[x]<=9*k-2{mx=x;}} println!("m0({})={}",k,mx);}
 let mx79=(1..=lim).filter(|&x|phi[x]<=79).max().unwrap(); println!("max phi<=79: {}",mx79);
 // direct test 4kq<|A_q|N
 for k in 1usize..=6{ let top=[18usize,60,90,120,150,210][k-1]; let mut last=0;
  for m in 1..=top+5{ let n=m+k+1; let ok=(m+1..=m+k).all(|qq|{let a=(0..qq).filter(|&a|g(a as i128,qq as i128)==1 && (1..=m).all(|i| (i*a+1)%qq!=0 || 2*i<=m)).count(); 4*k*qq<a*n}); if !ok{last=m;}}
  println!("direct k={} all m>{}",k,last);}
 // 4. spoil sharpness
 { let(m,k,qq,w)=(76i128,14i128,89i128,150329i128);let n=m+k+1; let r=q(n-qq,qq*n*m); let rr=q(2*r.0,r.1);
   // measure in units 1/(w*D), D = lcm denominators
   let d= qq*rr.1*n; let mut tot:i128=0;
   for a in 1..qq{ let lo=(a*(d/qq))*w; let hi=lo+(rr.0*(d/rr.1))*w; // w*t scaled by d
     let e=d/n; let mut z=(lo).div_euclid(d); while z*d-e<hi{ let l=(z*d-e).max(lo);let h=(z*d+e).min(hi); if h>l{tot+=h-l;} z+=1;} }
   let meas=tot as f64/(d as f64*w as f64); let b=2.0*qq as f64*rr.0 as f64/rr.1 as f64/n as f64; println!("sharp ratio {}",meas/b);}
 // 5. J5 shapes and configurations
 let h=|m:i128,j:i128,s:i128|q(6-j,(m+j)*(m+6)*s);
 let cfg:[(&str,Vec<(i128,i128)>,Vec<(i128,(i128,i128),(i128,i128))>);7]=[
  // speeds as (kappa,o); pivots (j, s-, s+)
  ("A",vec![(1,1),(1,3),(1,5)],vec![(2,(1,3),(1,1)),(4,(1,5),(1,3))]),
  ("B",vec![(1,2),(1,3),(1,5)],vec![(1,(1,2),(1,0)),(4,(1,5),(1,3))]),
  ("C",vec![(1,2),(1,4),(1,5)],vec![(1,(1,2),(1,0)),(3,(1,4),(1,2))]),
  ("D",vec![(1,2),(1,4),(1,6)],vec![(1,(1,2),(1,0)),(3,(1,4),(1,2))]),
  ("E",vec![(1,2),(1,4),(2,11)],vec![(1,(1,2),(1,0)),(3,(1,4),(1,2))]),
  ("F",vec![(1,2),(1,5),(2,7)],vec![(1,(1,2),(1,0)),(3,(2,7),(1,2))]),
  ("G",vec![(1,3),(1,5),(2,3)],vec![(1,(2,3),(1,0)),(2,(1,3),(2,3)),(4,(1,5),(1,3))])];
 let mut f=0u64;
 for m in 104i128..=700{ let n=m+6;
  for c in &cfg{ let mut wmax=Vec::new(); for &(j,a,b) in &c.2{ let (sm,sp)=(a.0*m+a.1,b.0*m+b.1);
      let dm=h(m,j,sm);let dp=h(m,j,sp); let lo=sub(q(1,m+j),dm); let hi=add(q(1,m+j),dp);
      if !(le(q(1,n),lo)&&le(hi,q(m+5,m*n))){f+=1; if f<20{println!("{} window m={} j={}",c.0,m,j)}}
      for &(k,o) in &c.1{ if !good_on(k*m+o,n,lo,hi){f+=1; if f<20{println!("{} good m={} j={} sp={}",c.0,m,j,k*m+o)}}}
      let lam=add(dm,dp); let (mn,mxx)=if le(dm,dp){(dm,dp)}else{(dp,dm)};
      if !le(lam,mul(Q(n-2,1),mn)){f+=1;}
      let second=sub(mxx,mul(lam,q(2,n-2))); if second.0<=0{f+=1;if f<20{println!("{} second<=0",c.0)}}
      // largest witness bound
      let b1=q(mn.1,n*mn.0); let b2=q(second.1,n*second.0); let b=if le(b1,b2){b2}else{b1};
      if !le(b,Q(4*n*n,1)){f+=1;if f<20{println!("{} bound>4N^2 m={}",c.0,m)}}
      // non-short speeds exceed 4N^2
      let thr=mul(q(n-2,n),q(lam.1,lam.0)); if !lt(Q(4*n*n,1),thr){f+=1;if f<20{println!("{} nonshort threshold m={}",c.0,m)}}
      wmax.push((j,b1,b));
    }
    // candidates per pivot: big multiples of m+j under bound
    if m<=300 { let cands:Vec<(Vec<i128>,Vec<i128>)>=wmax.iter().map(|&(j,b1,b)|{ let f1=|bd:Q|{let mut v=vec![];let mut x=m+j;while le(Q(x,1),bd){if 5*x>m*(m+4){v.push(x);}x+=m+j;}v};(f1(b1),f1(b))}).collect();
      if m==104||m==105||m==106||m==107{println!("{} m={} cand sizes (direct,any) {:?}",c.0,m,cands.iter().map(|c|(c.0.len(),c.1.len())).collect::<Vec<_>>());}
    }
  }
 }
 println!("cfg fails={}",f);
 // free sides, all shapes
 let mut ff=0u64; let mut unlisted=0u64;
 for m in 104i128..=400{let n=m+6; let len=q(1,n*(2*m+12));
  for e1 in 1..=6i128{for e2 in e1+1..=6{for kap in 1..=2i128{for o in 1..=12i128{ if kap==1&&!(e2<o&&o<=6){continue;}
   let sp=[(1,e1),(1,e2),(kap,o)];
   let mut anyfree=false;
   for j in 1..=6i128{ if sp.iter().any(|&(k,o)|o==k*j){continue;}
     for side in [1i128,-1]{ if side==1&&j<2{continue;} if side==-1&&j>5{continue;}
       if sp.iter().any(|&(k,o)|o+side==k*j){continue;}
       anyfree=true; let t=q(1,m+j); let (lo,hi)=if side==1{(t,add(t,len))}else{(sub(t,len),t)};
       for &(k,o) in &sp{ if !good_on(k*m+o,n,lo,hi){ff+=1;}}
       if !(le(q(1,n),lo)&&le(hi,q(m+5,m*n))){ff+=1;} } }
   if !anyfree && !cfg.iter().any(|c|{let mut a=c.1.clone();a.sort();let mut b=sp.to_vec();b.sort();a==b}){unlisted+=1;}
  }}}}}
 println!("free side fails={} unlisted shapes={}",ff,unlisted);
 // G exceptional pair
 let mut gf=0; for m in 104i128..=100000{ let n=m+6; let lo=sub(q(1,m+1),h(m,1,2*m+3)); let hi=add(q(1,m+1),h(m,1,m));
   if (m+2)*(m+6)%4==0 && (m+1)*(m+4)%3==0 { let b=(m+2)*(m+6)/4; let a=(m+1)*(m+4)/3; if !good_on(b,n,lo,hi){gf+=1;} let lam=sub(hi,lo); if !lt(q(2,n*a),lam){gf+=1;} } }
 println!("G pair fails={}",gf);
 // J4 free side m>=29
 let mut f4=0; for m in 29i128..=1000{let n=m+5; for e1 in 1..=5i128{for e2 in 1..=5{ if (e1,e2)==(2,4)||(e1,e2)==(4,2){continue;}
   let mut any=false; for j in 1..=5i128{ if j==e1||j==e2{continue;} for side in [1i128,-1]{ if side==1&&(j<2){continue;} if side==-1&&j>4{continue;}
     if e1+side==j||e2+side==j{continue;} any=true; let t=q(1,m+j); let l=q(1,n*n); let(lo,hi)=if side==1{(t,add(t,l))}else{(sub(t,l),t)};
     for e in [e1,e2]{ if !good_on(m+e,n,lo,hi){f4+=1;}} if !(le(q(1,n),lo)&&le(hi,q(m+4,m*n))){f4+=1;} }} if !any{f4+=1;} }}}
 println!("J4 free side fails={}",f4);
}
