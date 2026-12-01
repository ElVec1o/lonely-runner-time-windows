// Independent exact decision of Lemma 8.1 per N: no use of the proof's times.
// Good set of U on I = I minus open bad components (rationals, i128). v covers it iff every closed piece
// [a,b] lies in one component ((zN-1)/(Nv),(zN+1)/(Nv)). Longest piece L bounds v < 2/(N L).
use std::cmp::Ordering;
#[derive(Clone,Copy,Debug)] struct Q(i128,i128);
fn cmp(a:Q,b:Q)->Ordering{(a.0.checked_mul(b.1).unwrap()).cmp(&b.0.checked_mul(a.1).unwrap())}
fn good_set(n:i128,u:&[i128])->Vec<(Q,Q)>{
    let lo=Q(1,n); let hi=Q(n-1,(n-9)*n);
    let mut pieces=vec![(lo,hi)];
    for &w in u{
        let z0=w/n-1; let z1=w*(n-1)/((n-9)*n)+2;
        for z in z0.max(0)..=z1{
            let a=Q(z*n-1,n*w); let b=Q(z*n+1,n*w); let mut nx=vec![];
            for &(l,h) in &pieces{
                if cmp(h,a)!=Ordering::Greater || cmp(l,b)!=Ordering::Less {nx.push((l,h));continue;}
                if cmp(l,a)!=Ordering::Greater {nx.push((l,a));}
                if cmp(b,h)!=Ordering::Greater {nx.push((b,h));}
            }
            pieces=nx;
        }
    }
    pieces
}
fn bad_on(n:i128,v:i128,p:(Q,Q))->bool{
    // nearest integer z to v*a
    let (a,b)=p; let x=v*a.0; let z=(2*x+a.1).div_euclid(2*a.1);
    n*x > (z*n-1)*a.1 && n*v*b.0 < (z*n+1)*b.1
}
fn main(){
    let top:i128=std::env::args().nth(1).unwrap().parse().unwrap();
    for case in [1u8,3]{
        let (mut cnt,mut tested,mut fails)=(0u64,0u64,vec![]);
        let mut n:i128= if case==1 {13} else {15};
        while n<=top{
            let mut u=vec![n-1,n-3,n-5,n-6,n-7];
            if case==1{for (p,q,d) in [(2,7,6),(4,9,4),(1,6,6)]{assert_eq!((n-p)*(n-q)%d,0);u.push((n-p)*(n-q)/d);}}
            else{for (p,q,d) in [(2,9,6),(4,7,4)]{assert_eq!((n-p)*(n-q)%d,0);u.push((n-p)*(n-q)/d);}}
            let mut g=good_set(n,&u);
            assert!(!g.is_empty());
            // longest piece first
            g.sort_by(|x,y|{let lx=(x.1 .0 as f64/x.1 .1 as f64)-(x.0 .0 as f64/x.0 .1 as f64);let ly=(y.1 .0 as f64/y.1 .1 as f64)-(y.0 .0 as f64/y.0 .1 as f64);ly.partial_cmp(&lx).unwrap()});
            // exact bound: v*N*(b-a) < 2
            let (a,b)=g[0]; let num=b.0*a.1-a.0*b.1; let den=a.1*b.1;
            if num==0{println!("DEGENERATE longest piece N={}",n); n+=12; continue;}
            let vmax=(2*den-1)/(n*num);
            let mut hit=None;
            // only v with v bad at the first endpoint of the longest piece can cover
            for v in 1..=vmax{ tested+=1; if bad_on(n,v,g[0]) && g.iter().all(|&p|bad_on(n,v,p)){hit=Some(v);break;} }
            if let Some(v)=hit{fails.push((n,v));}
            if n<=15 || n%600<12 {println!("case {} N={} pieces={} vmax={} hit={:?}",case,n,g.len(),vmax,hit);}
            cnt+=1; n+=12;
        }
        println!("SUMMARY case={} Ns={} v_tested={} covers={:?}",case,cnt,tested,fails);
    }
    // controls: drop one speed of U must allow a covering extra speed (the dropped one)
    for n in [25i128,37,49]{
        let mut u=vec![n-1,n-3,n-5,n-6,n-7,(n-2)*(n-7)/6,(n-4)*(n-9)/4,(n-1)*(n-6)/6];
        let full=good_set(n,&u); let x=u.remove(0); let g=good_set(n,&u);
        let ok=g.iter().all(|&p|bad_on(n,x,p)); println!("CONTROL N={} full_pieces={} dropped={} dropped_covers_rest={} (expect false: U+v never covers)",n,full.len(),x,ok);
        let mut g2=good_set(n,&u); g2.retain(|&p|!bad_on(n,x,p)); assert_eq!(g2.len()>0,true);
    }
    // positive control: known nine-speed cover at N=64, remove 660 and recover it
    let n=64i128; // k=9 window
    let u=[56i128,57,58,59,61,63,384,496];
    let lo=Q(1,n); let hi=Q(n-1,54*n); let mut pieces=vec![(lo,hi)];
    for &w in &u{ for z in 0..=w*63/(54*64)+2{ let a=Q(z*n-1,n*w);let b=Q(z*n+1,n*w);let mut nx=vec![];
        for &(l,h) in &pieces{ if cmp(h,a)!=Ordering::Greater||cmp(l,b)!=Ordering::Less{nx.push((l,h));continue;} if cmp(l,a)!=Ordering::Greater{nx.push((l,a));} if cmp(b,h)!=Ordering::Greater{nx.push((b,h));}} pieces=nx;}}
    let found:Vec<i128>=(1..=5000).filter(|&v|pieces.iter().all(|&p|bad_on(n,v,p))).collect();
    println!("POSCONTROL N=64 pieces={} covering_v={:?}",pieces.len(),&found[..found.len().min(6)]);
}
