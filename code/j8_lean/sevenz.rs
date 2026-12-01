// UNTRUSTED: floor polynomials Z(y) for the times of Lemma seven (J8.tex), N = r + 12 y.
fn interp(y0: i128, v: &[i128]) -> Vec<i128> {
    let d1 = v[1]-v[0]; let d2 = v[2]-2*v[1]+v[0];
    assert!(v[3]==v[0]+3*d1+3*d2 && d2%2==0);
    let a=d2/2; let b=d1-a*(2*y0+1); let c=v[0]-b*y0-a*y0*y0; let mut q=vec![c,b,a];
    while q.len()>1 && *q.last().unwrap()==0 { q.pop(); } q
}
fn main() {
    for r in [1i128, 3] {
        let sp = |n: i128| -> Vec<i128> { let mut v = vec![n-1,n-3,n-5,n-6,n-7];
            if r==1 { v.push((n-2)*(n-7)/6); v.push((n-1)*(n-6)/6); v.push((n-4)*(n-9)/4); }
            else { v.push((n-4)*(n-7)/4); v.push((n-2)*(n-9)/6); } v };
        let t = |k: usize, n: i128| -> (i128,i128) { match k {
            0 => (1, n), 1 => (1, n-8),
            2 => if r==1 {(n-1, n*(n-9))} else {(n+1, n*(n-7))},
            3 => if r==1 {(n*n-n+6, n*(n-2)*(n-7))} else {(n*n-3*n+4, n*(n-4)*(n-7))},
            _ => if r==1 {(n*n-5*n-4, n*(n-4)*(n-9))} else {(n*n-3*n-6, n*(n-2)*(n-9))} } };
        let mut all = vec![];
        for k in 0..5 {
            let s: Vec<(Vec<i128>,i128,i128)> = (0..4).map(|i| { let n = r+12*(40+i); let (a,b)=t(k,n); (sp(n),a,b) }).collect();
            let z: Vec<Vec<i128>> = (0..s[0].0.len()).map(|j| interp(40, &s.iter().map(|(w,a,b)| (w[j]*a).div_euclid(*b)).collect::<Vec<_>>())).collect();
            println!("r={} time{} z={:?}", r, k, z); all.push(z);
        }
        println!("r={} floors equal at g1,g2: {}", r, all[3]==all[4]);
    }
}
