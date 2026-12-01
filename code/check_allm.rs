// Exact checks of the worked leaf printed in paper.tex (first leaf of AllM/Cert000.lean). i128, overflow checks.
type P = Vec<i128>;
fn add(a:&P,b:&P,s:i128)->P{let n=a.len().max(b.len());(0..n).map(|i|a.get(i).copied().unwrap_or(0)+s*b.get(i).copied().unwrap_or(0)).collect()}
fn mul(a:&P,b:&P)->P{let mut r=vec![0;a.len()+b.len()-1];for(i,x)in a.iter().enumerate(){for(j,y)in b.iter().enumerate(){r[i+j]+=x*y;}}r}
fn sc(c:i128,a:&P)->P{a.iter().map(|x|c*x).collect()}
fn lt(a:(i128,i128),b:(i128,i128))->bool{a.0*b.1<b.0*a.1} // positive denominators
// sweep: do the open intervals ((zN-1)/w,(zN+1)/w) cover [1,(N-1)/m] in x=tN ?
fn covered(n:i128,w:&[i128])->bool{let m=n-36;let end=(n-1,m);let mut iv=vec![];
 for &v in w{for z in (v/n-2).max(0)..=(v*(n-1)/(n*m)+3){let l=(z*n-1,v);let r=(z*n+1,v);if lt((1,1),r)&&lt(l,end)||l==end{iv.push((l,r));}}}
 iv.sort_by(|a,b|(a.0 .0*b.0 .1).cmp(&(b.0 .0*a.0 .1)));
 let mut reach=(1i128,1i128);let mut first=true;
 for(l,r)in iv{ if lt(l,reach){ if lt(reach,r){reach=r;first=false;} } }
 !first && lt(end,reach)}
fn main(){
 let (nu,m_,b)=(59i128,70i128,339i128); let h=[1i128,4,8,18];
 let s=[(14i128,4i128,1i128,17i128,0i128),(1,1,1,18,0),(10,8,1,19,0)];
 let src=std::fs::read_to_string(std::env::args().nth(1).expect("usage: check_allm PATH/TO/LRSpectrumFull/AllM/Cert000.lean")).unwrap();
 let first=&src[src.find("{ nu := 59, M := 70, b := 339,").unwrap()..]; assert!(first.contains("H := [1,4,8,18],\n    S := [(14,4,1,17,0), (1,1,1,18,0), (10,8,1,19,0)]"));
 let cs=&first[first.find("C := [").unwrap()+6..first.find("] }").unwrap()];
 let nums:Vec<i128>=cs.split(|c:char|!c.is_ascii_digit()).filter(|x|!x.is_empty()).map(|x|x.parse().unwrap()).collect();
 let c:Vec<(usize,i128,i128)>=nums.chunks(3).map(|t|(t[0] as usize,t[1],t[2])).collect();
 assert!(b%m_==nu);
 let nn:P=vec![b,m_]; let m=add(&nn,&vec![36],-1);
 let piv:Vec<i128>=(0..36).filter(|a|!h.contains(a)).collect();
 let mut sp:Vec<(i128,P)>=piv.iter().map(|&a|(1,add(&nn,&vec![a],-1))).collect();
 for &(d,a,n,q,r) in &s{ sp.push((d,add(&mul(&add(&nn,&vec![a],-1),&add(&sc(n,&nn),&vec![q],-1)),&vec![r*d],1))); }
 println!("speeds {} pivots {} links {}",sp.len(),piv.len(),c.len());
 let ev=|p:&P,u:i128|p.iter().rev().fold(0,|acc,x|acc*u+x);
 for (d,p) in &sp{ for u in 0..3{assert!(ev(p,u)%d==0);} }
 let name=|i:usize|if i<32{format!("P{}",piv[i])}else{format!("S{}",i-31)};
 println!("chain: {}",c.iter().map(|&(i,z,y)|if i<32{assert!(z==1&&y==0);name(i)}else{format!("{}[z={}+{}u]",name(i),z,y)}).collect::<Vec<_>>().join(" "));
 let z=|k:usize|vec![c[k].1,c[k].2];
 for k in 0..c.len()-1{ if c[k].0>=32||c[k+1].0>=32{
   let (d,p)=&sp[c[k].0];let(e,q)=&sp[c[k+1].0];
   // (zN+1)w' - (z'N-1)w, times d*e
   let a=sc(*d,&mul(&add(&mul(&z(k),&nn),&vec![1],1),q)); let bb=sc(*e,&mul(&add(&mul(&z(k+1),&nn),&vec![-1],1),p));
   let sl=add(&a,&bb,-1); assert!(sl[0]>0&&sl.iter().all(|&x|x>=0));
   println!("join {}->{} ({}->{}) slack*{} = {:?}",k+1,k+2,name(c[k].0),name(c[k+1].0),d*e,sl);}}
 for u in [0i128,1,2,7,100]{ let n=b+m_*u; let w:Vec<i128>=sp.iter().map(|(d,p)|ev(p,u)/d).collect();
   let ok=covered(n,&w); let mut drops=vec![]; for j in 32..35{let mut v=w.clone();v.remove(j);drops.push(covered(n,&v));}
   println!("sweep N={} covered={} after_dropping_S1_S2_S3={:?} speeds_ext={:?}",n,ok,drops,&w[32..]);}
 // all 36 trivial pivots cover; 35 of them do not
 let n=b; let all:Vec<i128>=(0..36).map(|a|n-a).collect(); println!("36 pivots cover={} first35={}",covered(n,&all),covered(n,&all[..35]));
 // hole coordinates y=(x-N/(N-h))N^2 at N=339
 let w:Vec<i128>=sp.iter().map(|(d,p)|ev(p,0)/d).collect(); let nf=n as f64;
 for &hh in &h{ let y=|x:f64|(x-nf/(nf-hh as f64))*nf*nf;
   let lf=(nf+1.0)/(nf-(hh-1) as f64); let rg=(nf-1.0)/(nf-(hh+1) as f64);
   println!("hole {} [{:.3},{:.3}]",hh,y(lf),y(rg));
   for &(i,z0,_) in &c{ if i>=32{ let l=(z0*n-1) as f64/w[i] as f64; let r=(z0*n+1) as f64/w[i] as f64; if r>lf&&l<rg{println!("   {} z={} ({:.3},{:.3}) centre {:.3} halfwidth {:.3}",name(i),z0,y(l),y(r),(y(l)+y(r))/2.0,(y(r)-y(l))/2.0);}}}}
}
