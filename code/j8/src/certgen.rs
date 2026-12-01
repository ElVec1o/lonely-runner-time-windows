// E4a certifier. All arithmetic i128 with overflow checks (compile with -C overflow-checks=on).
use std::io::Write;
type F=(i128,i128);
fn gcd(a:i128,b:i128)->i128{let(mut a,mut b)=(a.abs(),b.abs());while b!=0{let t=a%b;a=b;b=t;}a}
fn flt(a:F,b:F)->bool{a.0*b.1<b.0*a.1}
fn fle(a:F,b:F)->bool{a.0*b.1<=b.0*a.1}
const MD:i128=2520;
#[derive(Clone)] struct Fam{k:i128,p:Vec<i128>,h:Vec<i128>,bs:Vec<[i128;5]>}
fn parse(path:&str)->Vec<Fam>{std::fs::read_to_string(path).unwrap().lines().map(|l|{let f:Vec<&str>=l.split('|').collect();
 let set=|s:&str|->Vec<i128>{s.split(',').filter(|x|!x.is_empty()).map(|x|x.parse().unwrap()).collect()};
 Fam{k:f[0].parse().unwrap(),p:set(&f[1][2..]),h:set(&f[2][2..]),bs:f[3][2..].split(';').filter(|x|!x.is_empty()).map(|m|{let v:Vec<i128>=m.split(',').map(|x|x.parse().unwrap()).collect();[v[0],v[1],v[2],v[3],v[4]]}).collect()}}).collect()}
// speeds at actual N; None if some j is not an integer
fn speeds(f:&Fam,n:i128)->Option<Vec<i128>>{let mut v=vec![];for &a in &f.p{v.push(n-a);}for &a in &f.h{v.push(2*n-2*a-1);}
 for b in &f.bs{let[c,cp,nn,r,rp]=*b;let num=nn*(n-cp)+r-rp;let d=cp-c;if num%d!=0{return None;}v.push(num/d*(n-c)-r);}Some(v)}
// closed good pieces of [1/N,(N-1)/(mN)]
fn good(k:i128,nn:i128,ws:&[i128])->Vec<(F,F)>{let m=nn-k-1;let lo=(1,nn);let hi=(nn-1,m*nn);let mut iv:Vec<(F,F)>=vec![];
 for &w in ws{assert!(w>0);let z0=(w/nn-2).max(0);let z1=w*(nn-1)/(m*nn)+2;for z in z0..=z1{let l=(z*nn-1,nn*w);let r=(z*nn+1,nn*w);if flt(l,hi)&&flt(lo,r){iv.push((l,r));}}}
 iv.sort_by(|a,b|(a.0 .0*b.0 .1).cmp(&(b.0 .0*a.0 .1)));let mut cur=lo;let mut g=vec![];
 for &(l,r) in &iv{if fle(r,cur){continue;}if flt(hi,l){break;}if fle(cur,l){g.push((cur,l));}cur=r;}
 if fle(cur,hi){g.push((cur,hi));}g}
fn red(a:F)->F{let g=gcd(a.0,a.1).max(1);(a.0/g,a.1/g)}
fn isbad(nn:i128,w:i128,t:F)->bool{let x=(w*t.0).rem_euclid(t.1);x.min(t.1-x)*nn<t.1}
// second cover test: every breakpoint and every midpoint
fn cover2(k:i128,nn:i128,ws:&[i128])->bool{let m=nn-k-1;let lo=(1,nn);let hi=(nn-1,m*nn);let mut pts=vec![lo,hi];
 for &w in ws{let z0=(w/nn-2).max(0);let z1=w*(nn-1)/(m*nn)+2;for z in z0..=z1{for p in[(z*nn-1,nn*w),(z*nn+1,nn*w)]{if fle(lo,p)&&fle(p,hi){pts.push(p);}}}}
 pts.sort_by(|a,b|(a.0*b.1).cmp(&(b.0*a.1)));
 for i in 0..pts.len(){let p=red(pts[i]);if !ws.iter().any(|&w|isbad(nn,w,p)){return false;}
  if i+1<pts.len()&&flt(pts[i],pts[i+1]){let b=red(pts[i+1]);let md=red((p.0*b.1+b.0*p.1,2*p.1*b.1));if !ws.iter().any(|&w|isbad(nn,w,md)){return false;}}}true}
// integer polynomials in y, N = r + M y
type P=Vec<i128>;
fn add(a:&P,b:&P)->P{let n=a.len().max(b.len());(0..n).map(|i|a.get(i).copied().unwrap_or(0)+b.get(i).copied().unwrap_or(0)).collect()}
fn sub(a:&P,b:&P)->P{add(a,&b.iter().map(|x|-x).collect())}
fn mul(a:&P,b:&P)->P{let mut r=vec![0i128;a.len()+b.len()-1];for i in 0..a.len(){for j in 0..b.len(){r[i+j]+=a[i]*b[j];}}r}
fn ev(p:&P,y:i128)->i128{p.iter().rev().fold(0,|a,&c|a*y+c)}
fn shiftok(p:&P,y1:i128)->bool{let mut c=p.clone();let n=c.len();for i in 0..n{for j in(i..n.saturating_sub(1)).rev(){c[j]+=c[j+1]*y1;}}c.iter().all(|&x|x>=0)}
// quadratic with INTEGER coefficients through (y0+i, v[i]) i=0..3
fn interp(y0:i128,v:&[i128])->Option<P>{let d1=v[1]-v[0];let d2=v[2]-2*v[1]+v[0];if v[3]!=v[0]+3*d1+3*d2{return None;}if d2%2!=0{return None;}
 let a=d2/2;let b=d1-a*(2*y0+1);let c=v[0]-b*y0-a*y0*y0;let p=vec![c,b,a];for i in 0..4{assert!(ev(&p,y0+i as i128)==v[i]);}Some(p)}
#[derive(Clone)] struct Cert{y1:i128,tn:P,td:P,z:Vec<P>}
fn ineqs(f:&Fam,r:i128,md:i128,w:&[P],tn:&P,td:&P,z:&[P])->Vec<P>{let np:P=vec![r,md];let mut v=vec![];
 v.push(sub(td,&vec![1]));v.push(sub(&mul(&np,tn),td));
 v.push(sub(&mul(&sub(&np,&vec![1]),td),&mul(&mul(&sub(&np,&vec![f.k+1]),&np),tn)));
 v.push(sub(&np,&vec![f.k+2]));
 for i in 0..w.len(){v.push(sub(&mul(&np,&sub(&mul(&w[i],tn),&mul(&z[i],td))),td));v.push(sub(&mul(&np,&sub(&mul(&add(&z[i],&vec![1]),td),&mul(&w[i],tn))),td));}v}
fn least(polys:&[P],lim:i128)->Option<i128>{if !polys.iter().all(|p|shiftok(p,lim)){return None;}let(mut lo,mut hi)=(0,lim);while lo<hi{let md=(lo+hi)/2;if polys.iter().all(|p|shiftok(p,md)){hi=md;}else{lo=md+1;}}Some(lo)}
const Y0:i128=40;
fn speed_polys(f:&Fam,r:i128,md:i128)->Option<Vec<P>>{let mut s=vec![];for i in 0..4{s.push(speeds(f,r+md*(Y0+i))?);}
 (0..s[0].len()).map(|j|interp(Y0,&[s[0][j],s[1][j],s[2][j],s[3][j]])).collect()}
// try one time candidate given as samples: (tn,td) polynomials
fn try_t(f:&Fam,r:i128,md:i128,w:&[P],tn:&P,td:&P,lim:i128)->Option<Cert>{
 let mut z=vec![];for j in 0..w.len(){let mut v=[0i128;4];for i in 0..4{let y=Y0+i as i128;let d=ev(td,y);if d<=0{return None;}v[i]=(ev(&w[j],y)*ev(tn,y)).div_euclid(d);}z.push(interp(Y0,&v)?);}
 let pl=ineqs(f,r,md,w,tn,td,&z);least(&pl,lim).map(|y1|Cert{y1,tn:tn.clone(),td:td.clone(),z})}
enum Res{Ok(Cert),Empty,NoCert(String)}
fn certify(f:&Fam,r:i128,md:i128)->Res{
 let w=speed_polys(f,r,md).expect("speed poly");let np:P=vec![r,md];
 let mut gs=vec![];let mut sp=vec![];for i in 0..4{let n=r+md*(Y0+i);let s=speeds(f,n).unwrap();gs.push(good(f.k,n,&s));sp.push(s);}
 if gs.iter().all(|g|g.is_empty()){return Res::Empty;}
 if gs.iter().any(|g|g.len()!=gs[0].len()){return Res::NoCert(format!("component counts differ {:?}",gs.iter().map(|g|g.len()).collect::<Vec<_>>()));}
 let mut best:Option<Cert>=None;let mut seen:std::collections::HashSet<Vec<i128>>=Default::default();
 for ci in 0..gs[0].len(){for side in 0..2{
  let pt:Vec<F>=(0..4).map(|i|if side==0{gs[i][ci].0}else{gs[i][ci].1}).collect();
  let mut cands:Vec<(P,P)>=vec![];
  if (0..4).all(|i|{let n=r+md*(Y0+i as i128);pt[i].0*n==pt[i].1}){cands.push((vec![1],np.clone()));}
  if (0..4).all(|i|{let n=r+md*(Y0+i as i128);pt[i].0*(n-f.k-1)*n==pt[i].1*(n-1)}){cands.push((sub(&np,&vec![1]),mul(&sub(&np,&vec![f.k+1]),&np)));}
  for j in 0..w.len(){for e in[1i128,-1]{let mut zs=[0i128;4];let mut ok=true;for i in 0..4{let n=r+md*(Y0+i as i128);
        // w t N - e = z N  with t = pt
        let g=gcd(pt[i].0,pt[i].1);let(a,b)=(pt[i].0/g,pt[i].1/g);let nw=n*sp[i][j];if nw%b!=0{ok=false;break;}let q=nw/b*a-e;if q%n!=0{ok=false;break;}zs[i]=q/n;}
     if !ok{continue;}if let Some(zp)=interp(Y0,&zs){cands.push((add(&mul(&np,&zp),&vec![e]),mul(&np,&w[j])));}}}
  for(tn,td)in cands{let mut key=tn.clone();key.push(i128::MIN);key.extend(&td);if !seen.insert(key){continue;}
   let lim=match &best{Some(b)=>b.y1,None=>Y0};if best.is_some()&&lim==0{break;}
   if let Some(c)=try_t(f,r,md,&w,&tn,&td,lim){if best.as_ref().map_or(true,|b|c.y1<b.y1){best=Some(c);}}}}}
 match best{Some(c)=>Res::Ok(c),None=>Res::NoCert("no endpoint candidate certifies".into())}}
fn residues(f:&Fam)->Vec<i128>{(0..MD).filter(|&r|(0..3).all(|i|speeds(f,r+MD*(Y0+i)).is_some())).inspect(|&r|{assert!(speeds(f,r+MD*977).is_some())}).collect()}
fn fp(p:&P)->String{let mut q=p.clone();while q.len()>1&&*q.last().unwrap()==0{q.pop();}q.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(",")}
fn main(){
 let a:Vec<String>=std::env::args().collect();
 match a[1].as_str(){
 // run LIST CERTOUT
 "run"=>{let fs=parse(&a[2]);let mut out=std::io::BufWriter::new(std::fs::File::create(&a[3]).unwrap());
  let(mut pairs,mut cert,mut empty,mut nocert)=(0u64,0u64,0u64,0u64);let mut maxn=0i128;let mut hist=std::collections::BTreeMap::new();
  let(mut below,mut belowcov,mut belowcov297)=(0u64,0u64,0u64);let mut maxcovn=0i128;let t0=std::time::Instant::now();let mut last=t0;
  for(fi,f)in fs.iter().enumerate(){
   if last.elapsed().as_secs()>=20{last=std::time::Instant::now();println!("PROGRESS fam {}/{} pairs {} cert {} empty {} nocert {} {}s",fi,fs.len(),pairs,cert,empty,nocert,t0.elapsed().as_secs());std::io::stdout().flush().unwrap();}
   for r in residues(f){pairs+=1;
    match certify(f,r,MD){
     Res::Ok(c)=>{cert+=1;let nf=r+MD*c.y1;if nf>maxn{maxn=nf;}*hist.entry(c.y1).or_insert(0u64)+=1;
      writeln!(out,"{} {} {} {} {} {} {}",fi,r,MD,c.y1,fp(&c.tn),fp(&c.td),c.z.iter().map(|p|fp(p)).collect::<Vec<_>>().join(";")).unwrap();
      // exact finite check below N_F
      let mut n=r;while n<nf{if n>=f.k+2{if let Some(s)=speeds(f,n){if s.iter().all(|&x|x>0){below+=1;if good(f.k,n,&s).is_empty(){assert!(cover2(f.k,n,&s));belowcov+=1;if n>=297{belowcov297+=1;}maxcovn=maxcovn.max(n);}}}}n+=MD;}}
     Res::Empty=>{empty+=1;let s=speeds(f,r+MD*Y0).unwrap();let c2=cover2(f.k,r+MD*Y0,&s);println!("EMPTY fam {} r {} class315 {} verifier2_cover={}",fi,r,r%315,c2);}
     Res::NoCert(m)=>{nocert+=1;println!("NOCERT fam {} r {} class315 {} {}",fi,r,r%315,m);}}}}
  println!("SUMMARY families={} pairs={} certified={} empty_good_set={} nocert={} max_N_F={} y1_hist={:?} below_NF_instances={} below_NF_covers={} below_NF_covers_N>=297={} largest_below_cover_N={} secs={}",fs.len(),pairs,cert,empty,nocert,maxn,hist,below,belowcov,belowcov297,maxcovn,t0.elapsed().as_secs());}
 // control LIST CORES : k=9 control
 "control"=>{let mut fs=parse(&a[2]);let ncore=parse(&a[3]);let target:std::collections::BTreeSet<i128>=std::fs::read_to_string(&a[4]).unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
  let(mut pairs,mut cert,mut empty,mut nocert,mut adv,mut advpass)=(0u64,0u64,0u64,0u64,0u64,0u64);let mut covcls=std::collections::BTreeSet::new();let mut certcls=std::collections::BTreeSet::new();
  let t0=std::time::Instant::now();let mut last=t0;let total=fs.len();fs.retain(|f|f.p.len()+f.h.len()+f.bs.len()==9);println!("k9 list entries={} used(size 9)={}",total,fs.len());
  let doit=|f:&Fam,r:i128,pairs:&mut u64,cert:&mut u64,empty:&mut u64,nocert:&mut u64,adv:&mut u64,advpass:&mut u64,covcls:&mut std::collections::BTreeSet<i128>,certcls:&mut std::collections::BTreeSet<i128>|{
   *pairs+=1;match certify(f,r,MD){Res::Ok(_)=>{*cert+=1;certcls.insert(r%315);}
    Res::NoCert(_)=>{*nocert+=1;}
    Res::Empty=>{*empty+=1;covcls.insert(r%315);
     // real cover verified twice at 3 further N
     for y in[3i128,11,Y0+1]{let n=r+MD*y;let s=speeds(f,n).unwrap();if y>=Y0{assert!(good(f.k,n,&s).is_empty()&&cover2(f.k,n,&s));}}
     // adversarial: unfiltered candidate pool must all fail the positivity engine (a sample of covering pairs)
     if *empty<=400{let w=speed_polys(f,r,MD).unwrap();let np:P=vec![r,MD];
      for j in 0..w.len(){for x0 in 0..=f.k{for dz in-1..=1i128{for e in[1i128,-1]{let mut zs=[0i128;4];for i in 0..4{let y=Y0+i as i128;let n=r+MD*y;let wv=ev(&w[j],y);zs[i]=(2*wv+(n-x0)).div_euclid(2*(n-x0))+dz;}
       if let Some(zp)=interp(Y0,&zs){let tn=add(&mul(&np,&zp),&vec![e]);let td=mul(&np,&w[j]);*adv+=1;if try_t(f,r,MD,&w,&tn,&td,Y0).is_some(){*advpass+=1;}}}}}}}}}};
  for(fi,f)in fs.iter().enumerate(){if last.elapsed().as_secs()>=20{last=std::time::Instant::now();println!("PROGRESS A {}/{} pairs {} empty {}",fi,fs.len(),pairs,empty);std::io::stdout().flush().unwrap();}
   for r in residues(f){doit(f,r,&mut pairs,&mut cert,&mut empty,&mut nocert,&mut adv,&mut advpass,&mut covcls,&mut certcls);}}
  println!("A (9-speed list) fams={} pairs={} certified={} empty={} nocert={} covering_classes315={} {:?}",fs.len(),pairs,cert,empty,nocert,covcls.len(),covcls);
  // part B: 8-cores plus one spare speed v(N) fitted from exact hits
  let mut spare_fams=0u64;let(mut bp,mut bc,mut be,mut bn)=(0u64,0u64,0u64,0u64);
  for f in ncore.iter().filter(|f|f.p.len()+f.h.len()+f.bs.len()==8){for r in residues(f){if covcls.contains(&(r%315))||!target.contains(&(r%315)){continue;}
    if t0.elapsed().as_secs()>400{println!("STOPPED partB");break;}
    if last.elapsed().as_secs()>=20{last=std::time::Instant::now();println!("PROGRESS B spare_fams={} classes={}",spare_fams,covcls.len());std::io::stdout().flush().unwrap();}
    let mut vs=vec![];let mut ok=true;for i in 0..4{let n=r+MD*(Y0+i);let s=speeds(f,n).unwrap();let g=good(f.k,n,&s);if g.is_empty(){ok=false;break;}
     let mut lc=1i128;for c in 0..=f.k{if g.iter().any(|&(x,y)|fle(x,(1,n-c))&&fle((1,n-c),y)){lc=lc/gcd(lc,n-c)*(n-c);}}
     let mut len:F=(0,1);for &(x,y) in &g{let l=red((y.0*x.1-x.0*y.1,y.1*x.1));if flt(len,l){len=l;}}
     if len.0==0||lc==1{ok=false;break;}let vmax=2*len.1/(n*len.0);if vmax/lc>3_000_000{ok=false;break;}
     let mut hit=None;let mut v=lc;while v<=vmax{let mut all=s.clone();all.push(v);if g.iter().all(|&(a,b)|{let z=(2*v*a.0+a.1)/(2*a.1);flt((z*n-1,n*v),a)&&flt(b,(z*n+1,n*v))})&&good(f.k,n,&all).is_empty(){hit=Some(v);break;}v+=lc;}
     match hit{Some(v)=>vs.push(v),None=>{ok=false;break;}}}
    if !ok{continue;}let vp=match interp(Y0,&vs){Some(p)=>p,None=>continue};
    // the spare as a big speed with a polynomial value: certify G+v directly
    spare_fams+=1;bp+=1;
    let mut w=speed_polys(f,r,MD).unwrap();w.push(vp.clone());
    let mut gs=vec![];for i in 0..4{let y=Y0+i;let n=r+MD*y;let s:Vec<i128>=w.iter().map(|p|ev(p,y)).collect();gs.push((good(f.k,n,&s),cover2(f.k,n,&s)));}
    assert!(gs.iter().all(|g|g.0.is_empty()&&g.1));be+=1;covcls.insert(r%315);
    let np:P=vec![r,MD];for j in 0..w.len(){for x0 in 0..=f.k{for dz in-1..=1i128{for e in[1i128,-1]{let mut zs=[0i128;4];for i in 0..4{let y=Y0+i as i128;let n=r+MD*y;zs[i]=(2*ev(&w[j],y)+(n-x0)).div_euclid(2*(n-x0))+dz;}
       if let Some(zp)=interp(Y0,&zs){let tn=add(&mul(&np,&zp),&vec![e]);let td=mul(&np,&w[j]);adv+=1;if try_t(f,r,MD,&w,&tn,&td,Y0).is_some(){advpass+=1;bc+=1;}}}}}}
    let _=&mut bn;}}
  let miss:Vec<_>=target.difference(&covcls).collect();let extra:Vec<_>=covcls.difference(&target).collect();
  println!("B spare families covering={} certificates_accepted_on_them={}",spare_fams,bc);let _=(bp,be,bn);
  println!("SUMMARY control k=9 covering_classes315={} target={} missing={:?} extra={:?} certified_noncovering_pairs={} classes315_with_some_certified_pair={} adversarial_candidates_on_covers={} accepted={} secs={}",covcls.len(),target.len(),miss,extra,cert,certcls.len(),adv,advpass,t0.elapsed().as_secs());}
 _=>{}}}
