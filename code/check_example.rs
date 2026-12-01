// Checks the worked illustration of the section on Theorem A (short version).
// args: certA.txt  J8/CertData/C000.lean   (exact i128 arithmetic)
fn ev(p: &[i128], y: i128) -> i128 { p.iter().rev().fold(0, |a, c| a * y + c) }
fn nums(s: &str) -> Vec<i128> { s.split(',').map(|x| x.trim().parse().unwrap()).collect() }
fn check_cert(r: i128, y1: i128, tn: &[i128], td: &[i128], z: &[Vec<i128>], big_rev: bool) {
    assert_eq!(y1, 0);
    for y in 0..20i128 {
        let n = r + 2520 * y;
        assert_eq!(ev(tn, y), n + 1);
        assert_eq!(ev(td, y), n * (n - 6));
        let mut big = vec![(n - 10) / 4, (n - 8) / 6, (n - 7) / 7];
        if big_rev { big.reverse(); }
        let mut want = vec![1i128; 5]; want.extend(big);
        assert_eq!(z.iter().map(|p| ev(p, y)).collect::<Vec<_>>(), want);
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let res: Vec<i128> = (0..2520).filter(|n| n % 84 == 14).collect();
    assert_eq!(res.len(), 30);
    // companion data: lines of family 0
    let mut seen = vec![];
    for l in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let f: Vec<&str> = l.split_whitespace().collect();
        if f[0] != "0" { continue; }
        let r: i128 = f[1].parse().unwrap();
        let z: Vec<Vec<i128>> = f[6].split(';').map(nums).collect();
        check_cert(r, f[3].parse().unwrap(), &nums(f[4]), &nums(f[5]), &z, false);
        seen.push(r);
    }
    assert_eq!(seen, res);
    println!("certA family 0: 30 lines equal the printed formula");
    // Lean data: block c0_0 of f0
    let s = std::fs::read_to_string(&a[2]).unwrap();
    assert!(s.contains("def f0 : Fm := ⟨106,128,"));
    assert_eq!(106, [1, 3, 5, 6].iter().map(|i| 1 << i).sum::<i32>());
    let mut seen = vec![];
    for part in s.split("noncomputable def c0_").skip(1) {
        let body = part.split(":=").nth(1).unwrap();
        let body = &body[..body.find("\n\n").or_else(|| body.find("theorem")).unwrap_or(body.len())];
        for l in body.lines().filter(|l| l.trim_start().starts_with('⟨')) {
            let t = l.trim().trim_start_matches('⟨');
            let head: Vec<&str> = t.splitn(3, ',').collect();
            let r: i128 = head[0].parse().unwrap();
            let y1: i128 = head[1].parse().unwrap();
            let rest = head[2];
            let i = rest.find(']').unwrap(); let tn = nums(&rest[1..i]);
            let rest = &rest[i + 2..]; let i = rest.find(']').unwrap(); let td = nums(&rest[1..i]);
            let zs = &rest[i + 2..]; let zs = &zs[1..zs.find("]]").unwrap() + 1];
            let z: Vec<Vec<i128>> = zs.split("],").map(|x| nums(x.trim_matches(|c| c == '[' || c == ']'))).collect();
            check_cert(r, y1, &tn, &td, &z, true);
            seen.push(r);
        }
    }
    seen.sort(); seen.dedup();
    println!("Lean f0: residues checked in blocks c0_*: {}", seen.len());
    assert_eq!(seen, res);
    // direct check at many N: t in window, all eight speeds good (all N = 14 mod 84)
    let mut cnt = 0;
    for u in 0..20000i128 {
        let n = 14 + 84 * u; let (tn, td) = (n + 1, n * (n - 6));
        assert!(tn * n >= td && tn * (n - 9) * n <= (n - 1) * td);
        let w = [n-1, n-3, n-5, n-6, 2*n-15, (n-4)*(n-10)/4, (n-2)*(n-8)/6, n*(n-7)/7];
        assert!((n-4)*(n-10) % 4 == 0 && (n-2)*(n-8) % 6 == 0 && n*(n-7) % 7 == 0);
        for &v in &w { let r = (v * tn).rem_euclid(td); let d = r.min(td - r); assert!(d * n >= td, "N={n} v={v}"); }
        // negative control: the time moved left by 1/(td*N) must fail (speed N-6 is tight)
        let (tn2, td2) = (tn * n - 1, td * n);
        let r = ((n - 6) * tn2).rem_euclid(td2); assert!(r.min(td2 - r) * n < td2);
        cnt += 1;
    }
    // limit intervals [(r-1)s,(r+1)s], r = -Q(x), cover R(x)
    let q1 = |x: i128| (x-4)*(x-10)/4; let q2 = |x: i128| (x-2)*(x-8)/6; let q3 = |x: i128| x*(x-7)/7;
    let l = |r: i128, s: i128| ((r-1)*s, (r+1)*s);
    assert_eq!((l(-q2(2),6), l(-q1(4),4), l(-q3(7),7), l(-q2(8),6), l(-q1(8),4)), ((-6,6),(-4,4),(-7,7),(-6,6),(4,12)));
    assert_eq!(q3(0), 0);
    println!("direct check: {cnt} values of N, all good; control rejected; limit intervals as printed. ALL CHECKS PASSED");
}
