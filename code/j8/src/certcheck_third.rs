// Referee's third certificate checker. Criterion: after y = y1+z every inequality polynomial has
// all coefficients >= 0 (sufficient for all z>=0). i128, every operation checked.
use std::collections::{HashMap, BTreeSet};
type P = Vec<i128>;
fn add(a: &P, b: &P) -> P { (0..a.len().max(b.len())).map(|i| a.get(i).copied().unwrap_or(0).checked_add(b.get(i).copied().unwrap_or(0)).unwrap()).collect() }
fn neg(a: &P) -> P { a.iter().map(|&x| -x).collect() }
fn sub(a: &P, b: &P) -> P { add(a, &neg(b)) }
fn mul(a: &P, b: &P) -> P { let mut r = vec![0i128; a.len() + b.len() - 1]; for i in 0..a.len() { for j in 0..b.len() { r[i + j] = r[i + j].checked_add(a[i].checked_mul(b[j]).unwrap()).unwrap(); } } r }
fn shift(p: &P, y1: i128) -> P { let mut r: P = vec![0]; let lin = vec![y1, 1]; for &c in p.iter().rev() { r = add(&mul(&r, &lin), &vec![c]); } r }
fn nonneg(p: &P) -> bool { p.iter().all(|&x| x >= 0) }
fn ev(p: &P, y: i128) -> i128 { p.iter().rev().fold(0i128, |a, &c| a.checked_mul(y).unwrap().checked_add(c).unwrap()) }
struct Fam { p: Vec<i128>, h: Vec<i128>, b: Vec<[i128; 5]> }
fn list(s: &str) -> Vec<i128> { s.split(',').filter(|t| !t.is_empty()).map(|t| t.parse().unwrap()).collect() }
impl Fam {
    fn integral(&self, nn: i128) -> bool { self.b.iter().all(|b| (b[2] * (nn - b[1]) + b[3] - b[4]).rem_euclid(b[1] - b[0]) == 0) }
    fn speeds(&self, nn: i128) -> Vec<i128> { let mut v: Vec<i128> = self.p.iter().map(|&a| nn - a).collect(); v.extend(self.h.iter().map(|&a| 2 * nn - 2 * a - 1));
        for b in &self.b { let num = b[2] * (nn - b[1]) + b[3] - b[4]; assert!(num % (b[1] - b[0]) == 0); v.push(num / (b[1] - b[0]) * (nn - b[0]) - b[3]); } v }
    fn key(&self) -> (u32, u32, Vec<[i128; 3]>) {
        let m = |v: &Vec<i128>| v.iter().fold(0u32, |x, &a| x | 1 << a);
        let mut q: Vec<[i128; 3]> = self.b.iter().map(|b| { let mut o = [0i128; 3]; for (i, nn) in [1000i128, 1001, 1002].iter().enumerate() { let d = b[1] - b[0]; let num = 2520 * ((b[2] * (nn - b[1]) + b[3] - b[4]) * (nn - b[0]) - b[3] * d); assert!(num % d == 0); o[i] = num / d; } o }).collect();
        q.sort(); (m(&self.p), m(&self.h), q) }
}
// exact existence of a good time at N: good set is closed, its least point is 1/N or some (zN+1)/(Nw)
fn has_good(nn: i128, ws: &[i128]) -> bool {
    let m = nn - 9;
    let good = |a: i128, b: i128| a * nn >= b && a * m * nn <= (nn - 1) * b && ws.iter().all(|&w| { let x = (w * a).rem_euclid(b); x * nn >= b && (b - x) * nn >= b });
    if good(1, nn) { return true; }
    for &w in ws { let mut z = 0; loop { let (a, b) = (z * nn + 1, nn * w); if a * m * nn > (nn - 1) * b { break; } if good(a, b) { return true; } z += 1; } }
    false
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let fams: Vec<Fam> = std::fs::read_to_string(&a[1]).unwrap().lines().map(|l| { let f: Vec<&str> = l.split('|').collect(); assert!(f[0] == "8");
        Fam { p: list(&f[1][2..]), h: list(&f[2][2..]), b: f[3][2..].split(';').map(|s| { let v = list(s); assert!(v.len() == 5); [v[0], v[1], v[2], v[3], v[4]] }).collect() } }).collect();
    for f in &fams { assert!(f.p.len() + f.h.len() + f.b.len() == 8); assert!(f.p.iter().all(|&x| (0..=8).contains(&x))); assert!(f.h.iter().all(|&x| (1..=7).contains(&x))); for b in &f.b { assert!(b[1] != b[0] && (b[1] - b[0]) * b[2] > 0 && 2520 % (b[1] - b[0]) == 0); } }
    // integral pairs, computed on a whole period with a second period as check
    let mut pairs = BTreeSet::new(); let mut per = HashMap::new();
    for (i, f) in fams.iter().enumerate() { let mut c = 0; for r in 0..2520i128 { let x = f.integral(r + 2520); assert!(x == f.integral(r + 2520 * 7)); if x { pairs.insert((i, r)); c += 1; } } assert!(c > 0, "family without integral class"); *per.entry(c).or_insert(0) += 1; }
    let mut done: HashMap<(usize, i128), i128> = HashMap::new(); let (mut ok, mut bad, mut spot, mut spotbad) = (0u64, 0u64, 0u64, 0u64); let mut maxy1 = 0; let mut maxco: i128 = 0;
    for (ln, line) in std::fs::read_to_string(&a[2]).unwrap().lines().enumerate() {
        let t: Vec<&str> = line.split(' ').collect(); assert!(t.len() == 7);
        let fi: usize = t[0].parse().unwrap(); let r: i128 = t[1].parse().unwrap(); let md: i128 = t[2].parse().unwrap(); let y1: i128 = t[3].parse().unwrap();
        assert!(md == 2520 && y1 >= 0 && pairs.contains(&(fi, r)));
        let tn0 = list(t[4]); let td0 = list(t[5]); let z0: Vec<P> = t[6].split(';').map(list).collect(); assert!(z0.len() == 8 && !tn0.is_empty() && !td0.is_empty());
        let f = &fams[fi];
        let np: P = vec![r + md * y1, md];
        let tn = shift(&tn0, y1); let td = shift(&td0, y1);
        let mut w: Vec<P> = vec![];
        for &q in &f.p { w.push(sub(&np, &vec![q])); }
        for &q in &f.h { w.push(sub(&mul(&np, &vec![2]), &vec![2 * q + 1])); }
        for b in &f.b { let d = b[1] - b[0]; let j = add(&mul(&vec![b[2]], &sub(&np, &vec![b[1]])), &vec![b[3] - b[4]]); assert!(j.iter().all(|&c| c % d == 0)); let j: P = j.iter().map(|&c| c / d).collect(); w.push(sub(&mul(&j, &sub(&np, &vec![b[0]])), &vec![b[3]])); }
        let mut good = nonneg(&sub(&td, &vec![1]));
        good &= nonneg(&sub(&mul(&np, &tn), &td));
        good &= nonneg(&sub(&mul(&sub(&np, &vec![1]), &td), &mul(&mul(&sub(&np, &vec![9]), &np), &tn)));
        good &= nonneg(&sub(&np, &vec![10]));
        for i in 0..8 { let z = shift(&z0[i], y1); let fr = sub(&mul(&w[i], &tn), &mul(&z, &td));
            let l = sub(&mul(&np, &fr), &td); let u = sub(&mul(&np, &sub(&td, &fr)), &td);
            for &c in l.iter().chain(u.iter()) { maxco = maxco.max(c.abs()); }
            good &= nonneg(&l) && nonneg(&u); }
        if good { ok += 1; assert!(done.insert((fi, r), y1).is_none()); maxy1 = maxy1.max(y1); } else { bad += 1; if bad < 5 { println!("FAIL line {}", ln + 1); } }
        // direct numeric evaluation, independent of polynomial algebra
        for y in (y1..y1 + 21).chain([y1 + 997]) { let nn = r + 2520 * y; let a_ = ev(&tn0, y); let b_ = ev(&td0, y); spot += 1;
            let s = f.speeds(nn);
            let v = b_ > 0 && a_ * nn >= b_ && a_ * (nn - 9) * nn <= (nn - 1) * b_ && s.iter().all(|&sp| { let x = (sp.checked_mul(a_).unwrap()).rem_euclid(b_); x * nn >= b_ && (b_ - x) * nn >= b_ });
            if !v { spotbad += 1; } }
    }
    let missing = pairs.iter().filter(|k| !done.contains_key(k)).count();
    // below-threshold instances, every integral N>=10
    let (mut below, mut belowbad, mut below297) = (0u64, 0u64, 0u64);
    for (&(fi, r), &y1) in &done { for y in 0..y1 { let nn = r + 2520 * y; if nn < 10 { continue; } let s = fams[fi].speeds(nn); assert!(s.iter().all(|&x| x > 0)); below += 1; if nn >= 297 { below297 += 1; } if !has_good(nn, &s) { belowbad += 1; } } }
    println!("pairs_per_family_hist={:?}", { let mut v: Vec<_> = per.into_iter().collect(); v.sort(); v });
    println!("SUMMARY mycert families={} integral_pairs={} accepted={} rejected={} missing={} max_y1={} maxcoef={} spot_evals={} spot_failures={} below={} below_ge297={} below_without_good={}", fams.len(), pairs.len(), ok, bad, missing, maxy1, maxco, spot, spotbad, below, below297, belowbad);
    // family list vs enumerations
    let keys: BTreeSet<_> = fams.iter().map(|f| f.key()).collect(); println!("distinct family keys={}", keys.len());
    // rv.rs output (T-empty size 8)
    let mut rvk = BTreeSet::new();
    for l in std::fs::read_to_string(&a[3]).unwrap().lines() { let c: Vec<&str> = l.split('\t').collect(); if c[1] != "8" || !c[2].is_empty() { continue; }
        let hd: Vec<&str> = c[0].split('|').collect(); let (p, h): (u32, u32) = (hd[0].parse().unwrap(), hd[1].parse().unwrap());
        let mut q: Vec<[i128; 3]> = c[4].split(';').map(|d| { let v: Vec<&str> = d.split(',').collect(); let sn: i128 = v[0].parse().unwrap(); let sd: i128 = v[1].parse().unwrap(); let x: i128 = v[2].parse().unwrap(); let r: i128 = v[3].parse().unwrap(); let g: Vec<i128> = v[4].split('/').map(|z| z.parse().unwrap()).collect();
            let mut o = [0i128; 3]; for (i, nn) in [1000i128, 1001, 1002].iter().enumerate() { let num = 2520 * (((nn - x) * g[1] - g[0]) * sd * (nn - x) - r * g[1] * sn); let den = g[1] * sn; assert!(num % den == 0); o[i] = num / den; } o }).collect();
        q.sort(); rvk.insert((p, h, q)); }
    println!("rv T-empty size8: {} both={} onlySigmaA={} onlyRv={}", rvk.len(), keys.intersection(&rvk).count(), keys.difference(&rvk).count(), rvk.difference(&keys).count());
    if a.len() > 4 {
        let mut my = BTreeSet::new();
        for l in std::fs::read_to_string(&a[4]).unwrap().lines() { let c: Vec<&str> = l.split(' ').collect(); if c[0] != "8" || c[1] != "1" { continue; }
            let mut q: Vec<[i128; 3]> = c[4].split(';').map(|s| { let v = list(s); [v[0], v[1], v[2]] }).collect(); q.sort(); my.insert((c[2].parse::<u32>().unwrap(), c[3].parse::<u32>().unwrap(), q)); }
        println!("myenum T-empty size8: {} both={} onlySigmaA={} onlyMine={}", my.len(), keys.intersection(&my).count(), keys.difference(&my).count(), my.difference(&keys).count());
    }
}
