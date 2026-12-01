// Referee's own enumerator. No measure cascade: fixed pool of all two-hole types with n<=NMAX,
// branching on the leftmost uncovered point of the first uncovered hole.
use std::collections::{HashMap, HashSet, BTreeSet};
const K: i64 = 8;
const MD: usize = 840;
type Mask = [u64; 14];
#[derive(Clone)] struct Ty { d: i64, n: i64, res: Vec<(usize, i64)>, iv: Vec<(usize, i64, i64)>, mask: Mask, quad: [i128; 3] }
struct Cfg { holes: Vec<i64>, rg: Vec<(i64, i64)>, sc: i64 }
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
// 2520*w(N) for the type through (c,c2,n,r,r2); w = j(N-c)-r, j=(n(N-c2)+r-r2)/(c2-c)
fn wval(c: i64, c2: i64, n: i64, r: i64, r2: i64, nn: i64) -> i128 { let d = (c2 - c) as i128; let jn = (n as i128) * ((nn - c2) as i128) + (r - r2) as i128; let num = 2520 * (jn * (nn - c) as i128 - r as i128 * d); assert!(num % d == 0); num / d }
thread_local!(static MC: std::cell::RefCell<HashMap<(i64, i64, i64), Option<Mask>>> = Default::default());
fn maskof(d: i64, n: i64, k: i64) -> Option<Mask> { let key = (d, n.rem_euclid(d), k.rem_euclid(d)); if let Some(m) = MC.with(|c| c.borrow().get(&key).copied()) { return m; }
    let mut mask = [0u64; 14]; let mut any = false; for a in 0..MD as i64 { if (key.1 * a + key.2).rem_euclid(d) == 0 { mask[a as usize / 64] |= 1 << (a % 64); any = true; } }
    let v = if any { Some(mask) } else { None }; MC.with(|c| c.borrow_mut().insert(key, v)); v }
fn make(cf: &Cfg, c: i64, c2: i64, n: i64, r: i64, r2: i64) -> Option<Ty> {
    let h = &cf.holes; let d = c2 - c; let s = cf.sc / n * d;
    let mut res = vec![];
    for (ix, &x) in h.iter().enumerate() {
        if (n * (x - c)) % d != 0 { continue; }
        let e = n * (x - c) / d;
        let num = (r + e * (c2 - x)) * d - (x - c) * (r - r2);
        if num % d != 0 { return None; }
        res.push((ix, num / d));
    }
    let mask = match maskof(d, n, r - r2 - n * c2) { Some(m) => m, None => return None };
    let quad = [wval(c, c2, n, r, r2, 1000), wval(c, c2, n, r, r2, 1001), wval(c, c2, n, r, r2, 1002)];
    let mut iv = vec![];
    for &(ix, v) in &res { let lo = (v - 1) * s; let hi = (v + 1) * s; let (a, b) = cf.rg[ix]; if lo <= b && a <= hi { iv.push((ix, lo, hi)); } }
    let g = gcd(d, n);
    Some(Ty { d: d / g, n: n / g, res, iv, mask, quad })
}
// all types with some |n|<=nmax data whose interval at hole ix satisfies lo <= a < hi and which meet a second range
fn cands_at(cf: &Cfg, nmax: i64, ix: usize, a: i64, need_to: i64) -> Vec<Ty> {
    let mut seen: HashSet<[i128; 3]> = HashSet::new(); let mut out = vec![]; let x = cf.holes[ix];
    for (jy, &y) in cf.holes.iter().enumerate() { if jy == ix { continue; }
        let dd = (y - x).abs();
        for n in 1..=nmax {
            let s = cf.sc / n * dd; let q = a.div_euclid(s);
            for r in [q, q + 1] {
                if (r + 1) * s < need_to { continue; }
                let (ra, rb) = cf.rg[jy]; let lo = -((-ra).div_euclid(s)) - 1; let hi = rb.div_euclid(s) + 1;
                for r2 in lo..=hi {
                    let t = if x < y { make(cf, x, y, n, r, r2) } else { make(cf, y, x, n, r2, r) };
                    if let Some(t) = t { assert!(t.iv.iter().any(|&(i, l, h)| i == ix && l <= a && a < h)); if seen.insert(t.quad) { out.push(t); } }
                }
            }
        }
    }
    out
}
fn unc(cf: &Cfg, ch: &[Ty], skip: usize, ix: usize) -> Option<(i64, i64)> {
    // leftmost uncovered open piece of range ix
    let (a, b) = cf.rg[ix]; if a == b { return None; }
    let mut cur = a;
    loop {
        let mut moved = false;
        for (k, t) in ch.iter().enumerate() { if k == skip { continue; } for &(i, lo, hi) in &t.iv { if i == ix && lo <= cur && cur < hi { cur = hi; moved = true; } } }
        if cur >= b { return None; }
        if !moved { break; }
    }
    let mut nx = b;
    for (k, t) in ch.iter().enumerate() { if k == skip { continue; } for &(i, lo, _) in &t.iv { if i == ix && lo > cur && lo < nx { nx = lo; } } }
    Some((cur, nx))
}
fn full(cf: &Cfg, ch: &[Ty], skip: usize) -> bool { (0..cf.holes.len()).all(|i| unc(cf, ch, skip, i).is_none()) }
struct St<'a> { cf: &'a Cfg, nmax: i64, slots: usize, ban: HashSet<[i128; 3]>, found: HashMap<Vec<[i128; 3]>, (bool, i64)>, nodes: u64, crt: bool }
fn dfs(st: &mut St, ch: &mut Vec<Ty>, mask: Mask) {
    st.nodes += 1;
    let mut first = None;
    for i in 0..st.cf.holes.len() { if let Some(p) = unc(st.cf, ch, usize::MAX, i) { first = Some((i, p)); break; } }
    let (ix, (a, b)) = match first {
        None => { if (0..ch.len()).all(|d| !full(st.cf, ch, d)) { let mut v: Vec<[i128; 3]> = ch.iter().map(|t| t.quad).collect(); v.sort();
            let te = (0..st.cf.holes.len()).all(|i| ch.iter().any(|t| t.res.contains(&(i, 0)))); let mn = ch.iter().map(|t| t.n).max().unwrap_or(0); st.found.insert(v, (te, mn)); } return; }
        Some(x) => x };
    if ch.len() == st.slots { return; }
    // last slot: the interval must contain the whole leftmost uncovered piece
    let need_to = if ch.len() + 1 == st.slots { b } else { a };
    let cands = cands_at(st.cf, st.nmax, ix, a, need_to);
    let mut added = vec![];
    for t in cands {
        if st.ban.contains(&t.quad) { continue; }
        let mut m = mask; for w in 0..14 { m[w] &= t.mask[w]; }
        if st.crt && m.iter().all(|&x| x == 0) { continue; }
        let q = t.quad;
        ch.push(t);
        let ok = if ch.len() == st.slots { full(st.cf, ch, usize::MAX) } else { true };
        if ok { dfs(st, ch, m); }
        ch.pop(); st.ban.insert(q); added.push(q);
    }
    for q in added { st.ban.remove(&q); }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ks: usize = a[1].parse().unwrap(); let nmax: i64 = a[2].parse().unwrap(); let crt = a[3] == "crt";
    let mut sc: i64 = 1; for i in 1..=nmax { sc = sc / gcd(sc, i) * i; } sc *= 2;
    let mut out = String::new(); let mut total = 0; let mut cnt: HashMap<(usize, bool), u64> = HashMap::new(); let mut ncfg = 0; let mut nodes = 0; let mut maxn_used = 0; let t0 = std::time::Instant::now(); let mut last = t0;
    for p in 0u32..512 { for hh in 0u32..128 {
        let h = hh << 1;
        let base = (p.count_ones() + h.count_ones()) as usize; if base > ks - 1 { continue; }
        if a.len() > 5 { let lo: u32 = a[5].parse().unwrap(); let hi: u32 = a[6].parse().unwrap(); if p < lo || p >= hi || ks - base > 3 { continue; } }
        if !(0..8).all(|c| p >> c & 1 == 1 || p >> (c + 1) & 1 == 1 || h >> c & 1 == 1) { continue; }
        ncfg += 1;
        let holes: Vec<i64> = (0..=K).filter(|c| p >> c & 1 == 0).collect();
        let rg: Vec<(i64, i64)> = holes.iter().map(|&c| { let zl = if c > 0 && h >> (c - 1) & 1 == 1 { 2 } else { 1 }; let zr = if h >> c & 1 == 1 { 2 } else { 1 }; (-c * sc / zl, c * sc / zr) }).collect();
        let cf = Cfg { holes, rg, sc };
        let mut st = St { cf: &cf, nmax, slots: ks - base, ban: HashSet::new(), found: HashMap::new(), nodes: 0, crt };
        dfs(&mut st, &mut vec![], [!0u64; 14]);
        nodes += st.nodes;
        let mut sols: Vec<_> = st.found.iter().collect(); sols.sort();
        for (qs, &(tempty, mn)) in sols {
            total += 1;
            let size = base + qs.len(); *cnt.entry((size, tempty)).or_insert(0) += 1;
            maxn_used = maxn_used.max(mn);
            out.push_str(&format!("{} {} {} {} {}\n", size, tempty as u8, p, h, qs.iter().map(|q| format!("{},{},{}", q[0], q[1], q[2])).collect::<Vec<_>>().join(";")));
        }
    } }
    std::fs::write(&a[4], out).unwrap();
    let mut c: Vec<_> = cnt.into_iter().collect(); c.sort();
    println!("SUMMARY ks={} nmax={} crt={} configs={} nodes={} minimal_covers={} by(size,Tempty)={:?} max_reduced_n_used={} secs={}", ks, nmax, crt, ncfg, nodes, total, c, maxn_used, t0.elapsed().as_secs());
}
