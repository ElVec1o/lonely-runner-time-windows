// E4b: symbolic + numeric + exhaustive check of lemmas (b), (c). i128, overflow checks on.
type P=Vec<i128>;type F=(i128,i128);
fn add(a:&P,b:&P)->P{let n=a.len().max(b.len());(0..n).map(|i|a.get(i).copied().unwrap_or(0)+b.get(i).copied().unwrap_or(0)).collect()}
fn sub(a:&P,b:&P)->P{add(a,&b.iter().map(|x|-x).collect())}
fn mul(a:&P,b:&P)->P{let mut r=vec![0i128;a.len()+b.len()-1];for i in 0..a.len(){for j in 0..b.len(){r[i+j]+=a[i]*b[j];}}r}
fn ev(p:&P,y:i128)->i128{p.iter().rev().fold(0,|a,&c|a*y+c)}
fn shiftok(p:&P,y1:i128)->bool{let mut c=p.clone();let n=c.len();for i in 0..n{for j in(i..n.saturating_sub(1)).rev(){c[j]+=c[j+1]*y1;}}c.iter().all(|&x|x>=0)}
fn least(ps:&[P])->i128{(0..200).find(|&y|ps.iter().all(|p|shiftok(p,y))).expect("not eventually true")}
fn spd(case:char,n:i128)->Vec<i128>{let mut v=vec![n-1,n-3,n-5,n-6,n-7];if case=='b'{assert!((n-2)*(n-7)%6==0&&(n-4)*(n-9)%4==0);v.push((n-2)*(n-7)/6);v.push((n-4)*(n-9)/4);}else{assert!((n-2)*(n-9)%6==0&&(n-4)*(n-7)%4==0);v.push((n-2)*(n-9)/6);v.push((n-4)*(n-7)/4);}v}
// points as (num,den) at actual N : t0, t8, tstar, g1, g2
fn pts(case:char,n:i128)->[F;5]{if case=='b'{[(1,n),(1,n-8),(n-1,(n-9)*n),(n*n-n+6,n*(n-2)*(n-7)),(n*n-5*n-4,n*(n-4)*(n-9))]}else{[(1,n),(1,n-8),(n+1,n*(n-7)),(n*n-3*n+4,n*(n-4)*(n-7)),(n*n-3*n-6,n*(n-2)*(n-9))]}}
const NAMES:[&str;5]=["t0","t8","t*","g1","g2"];
fn interp(y0:i128,v:&[i128])->P{let d1=v[1]-v[0];let d2=v[2]-2*v[1]+v[0];assert!(v[3]==v[0]+3*d1+3*d2&&d2%2==0,"not integer quadratic");let a=d2/2;let b=d1-a*(2*y0+1);vec![v[0]-b*y0-a*y0*y0,b,a]}
fn symbolic(case:char,r:i128){let md=12;let y0=40i128;let np:P=vec![r,md];
 let ns:Vec<i128>=(0..4).map(|i|r+md*(y0+i)).collect();
 let wp:Vec<P>=(0..7).map(|j|interp(y0,&(0..4).map(|i|spd(case,ns[i])[j]).collect::<Vec<_>>())).collect();
 // tn, td as polynomials in y
 let c=|x:i128|->P{vec![x]};let nm=|a:i128|->P{sub(&np,&c(a))};let n2=mul(&np,&np);
 let tp:Vec<(P,P)>=if case=='b'{vec![(c(1),np.clone()),(c(1),nm(8)),(nm(1),mul(&np,&nm(9))),(add(&sub(&n2,&np),&c(6)),mul(&np,&mul(&nm(2),&nm(7)))),(sub(&sub(&n2,&mul(&c(5),&np)),&c(4)),mul(&np,&mul(&nm(4),&nm(9))))]}
  else{vec![(c(1),np.clone()),(c(1),nm(8)),(nm(-1),mul(&np,&nm(7))),(add(&sub(&n2,&mul(&c(3),&np)),&c(4)),mul(&np,&mul(&nm(4),&nm(7)))),(sub(&sub(&n2,&mul(&c(3),&np)),&c(6)),mul(&np,&mul(&nm(2),&nm(9))))]};
 let mut zs=vec![];let mut worst=0;
 for (pi,(tn,td)) in tp.iter().enumerate(){let mut ps=vec![sub(td,&c(1)),sub(&mul(&np,tn),td),sub(&mul(&sub(&np,&c(1)),td),&mul(&mul(&nm(9),&np),tn))];let mut z=vec![];let mut tight=vec![];
  for j in 0..7{let v:Vec<i128>=(0..4).map(|i|{let y=y0+i as i128;(ev(&wp[j],y)*ev(tn,y)).div_euclid(ev(td,y))}).collect();let zp=interp(y0,&v);
   let frac=sub(&mul(&wp[j],tn),&mul(&zp,td));let lo=sub(&mul(&np,&frac),td);let hi=sub(&mul(&np,&sub(td,&frac)),td);if lo.iter().all(|&x|x==0){tight.push(format!("speed{}=+1/N",j));}if hi.iter().all(|&x|x==0){tight.push(format!("speed{}=-1/N",j));}ps.push(lo);ps.push(hi);z.push(zp);}
  let y1=least(&ps);worst=worst.max(y1);println!(" ({}) point {}: all 7 speeds good and inside window for every N={}+12y, y>={} (N>={}); touching: {:?}",case,NAMES[pi],r,y1,r+12*y1,tight);zs.push(z);}
 for j in 0..7{assert!(zs[3][j]==zs[4][j],"floor differs on J for speed {}",j);}
 println!(" ({}) floor values equal at g1 and g2 for all 7 speeds (so J is good throughout)",case);
 // identities: g2-g1 and ordering g1<=t8<=g2
 let (g1n,g1d)=&tp[3];let(g2n,g2d)=&tp[4];let cc=if case=='b'{272}else{240};
 let lhs=sub(&mul(g2n,g1d),&mul(g1n,g2d));let len_num=sub(&mul(&c(80),&np),&c(cc));let len_den=mul(&np,&mul(&mul(&nm(2),&nm(4)),&mul(&nm(7),&nm(9))));
 let id=sub(&mul(&lhs,&len_den),&mul(&len_num,&mul(g1d,g2d)));assert!(id.iter().all(|&x|x==0));println!(" ({}) identity g2-g1 = (80N-{})/(N(N-2)(N-4)(N-7)(N-9)) verified as polynomials",case,cc);
 let y_ord=least(&[sub(&mul(g2d,&c(1)),&mul(g2n,&nm(8))).iter().map(|x|-x).collect::<P>(),sub(g1d,&mul(g1n,&nm(8))),len_num.clone()]);
 // 8i < N-9 (b) / N-7 (c)  with i < 2 len_den/(N^2 (N-8) len_num)
 let modp=if case=='b'{nm(9)}else{nm(7)};let rhs=mul(&mul(&modp,&mul(&np,&mul(&np,&nm(8)))),&len_num);let l=mul(&c(16),&len_den);
 let y_i=least(&[sub(&sub(&rhs,&l),&c(1))]);
 // the identity v t* with v = i N (N-8)
 let(tn,td)=&tp[2];let vi=mul(&np,&nm(8));let (sign,zc)=if case=='b'{(1,np.clone())}else{(-1,np.clone())};
 let id2=sub(&mul(&mul(&vi,tn),&modp),&mul(&add(&mul(&zc,&modp),&c(8*sign)),td));assert!(id2.iter().all(|&x|x==0));
 println!(" ({}) identity N(N-8) t* = N {} 8/(N-{}) verified; g1<=t8<=g2 for y>={}; 8i<N-{} forced for y>={}",case,if sign>0{"+"}else{"-"},if case=='b'{9}else{7},y_ord,if case=='b'{9}else{7},y_i);
 println!(" ({}) SYMBOLIC OK: all conditions hold for every N={} mod 12 with N>={}",case,r,r+12*worst.max(y_ord).max(y_i));}
fn flt(a:F,b:F)->bool{a.0*b.1<b.0*a.1}
fn fle(a:F,b:F)->bool{a.0*b.1<=b.0*a.1}
fn good(k:i128,nn:i128,ws:&[i128])->Vec<(F,F)>{let m=nn-k-1;let lo=(1,nn);let hi=(nn-1,m*nn);let mut iv:Vec<(F,F)>=vec![];for &w in ws{let z0=(w/nn-2).max(0);let z1=w*(nn-1)/(m*nn)+2;for z in z0..=z1{let l=(z*nn-1,nn*w);let r=(z*nn+1,nn*w);if flt(l,hi)&&flt(lo,r){iv.push((l,r));}}}
 iv.sort_by(|a,b|(a.0 .0*b.0 .1).cmp(&(b.0 .0*a.0 .1)));let mut cur=lo;let mut g=vec![];for &(l,r) in &iv{if fle(r,cur){continue;}if flt(hi,l){break;}if fle(cur,l){g.push((cur,l));}cur=r;}if fle(cur,hi){g.push((cur,hi));}g}
fn ptgood(n:i128,w:i128,t:F)->bool{let x=(w*t.0).rem_euclid(t.1);x*n>=t.1&&(t.1-x)*n>=t.1}
// does the single speed v cover every good piece of G ?
fn vcovers(n:i128,v:i128,g:&[(F,F)])->bool{g.iter().all(|&(a,b)|{let z=(2*v*a.0+a.1).div_euclid(2*a.1);flt((z*n-1,n*v),a)&&flt(b,(z*n+1,n*v))})}
fn main(){
 for (case,r) in [('b',1i128),('c',3)]{
  println!("CASE {}",case);symbolic(case,r);
  // numeric check of the five points at actual N
  let(mut tot,mut fail)=(0u64,0u64);let mut failn=vec![];let mut n=r+12;let mut extra=vec![1_200_000+r,12_000_000+r];
  let mut list=vec![];while n<=200_000{list.push(n);n+=12;}list.append(&mut extra);
  for &n in &list{let s=spd(case,n);let p=pts(case,n);tot+=1;let mut ok=true;
   for i in 0..5{let t=p[i];if !(fle((1,n),t)&&fle(t,(n-1,(n-9)*n))){ok=false;}for &w in &s{if !ptgood(n,w,t){ok=false;}}}
   for &w in &s{if (w*p[3].0).div_euclid(p[3].1)!=(w*p[4].0).div_euclid(p[4].1){ok=false;}}
   if !(fle(p[3],p[1])&&fle(p[1],p[4])){ok=false;}
   if !ok{fail+=1;if failn.len()<10{failn.push(n);}}}
  println!(" numeric points: N tested={} failures={} {:?}",tot,fail,failn);
  // exhaustive v search, independent of the lemma: v up to 2*floor(2/(N l_max)) over the whole of R(G)
  let(mut nn,mut vt,mut hits)=(0u64,0u64,0u64);let mut hitn=vec![];let t0=std::time::Instant::now();
  let mut n=r+12;while n<=600{if n>=10{let s=spd(case,n);let g=good(8,n,&s);assert!(!g.is_empty());nn+=1;
    // longest piece
    let mut best:F=(0,1);for &(a,b) in &g{let l=(b.0*a.1-a.0*b.1,a.1*b.1);if flt(best,l){best=l;}}
    let w=2*best.1/(n*best.0);for v in 1..=2*w{vt+=1;if vcovers(n,v,&g){hits+=1;if hitn.len()<10{hitn.push((n,v));}}}}
   n+=12;if t0.elapsed().as_secs()>200{println!(" exhaustive stopped at N={}",n);break;}}
  println!(" exhaustive: N values={} (up to {}) v tested={} covering v found={} {:?} secs={}",nn,n-12,vt,hits,hitn,t0.elapsed().as_secs());
 }
 // positive control: a real k=9 cover with its last speed removed
 let n=330i128;let g8:Vec<i128>=vec![329,327,325,324,323,322,20864,15088];let g=good(9,n,&g8);
 let mut best:F=(0,1);for &(a,b) in &g{let l=(b.0*a.1-a.0*b.1,a.1*b.1);if flt(best,l){best=l;}}
 let w=2*best.1/(n*best.0);let mut hits=vec![];for v in 1..=w.max(40000)*2{if vcovers(n,v,&g){let mut a=g8.clone();a.push(v);assert!(good(9,n,&a).is_empty());hits.push(v);}}
 println!("POSITIVE CONTROL k=9 N=330: pieces={} vbound={} hits={} first={:?} contains35310={}",g.len(),w,hits.len(),&hits[..hits.len().min(6)],hits.contains(&35310));
}
