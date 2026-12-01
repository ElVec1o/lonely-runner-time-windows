// Exact "replace r speeds" search at finite N, independent of the classification.
// Given a base set, find r arbitrary positive speeds that make it cover I = [1/N,(N-1)/((N-k-1)N)].
// Completeness: with r slots left and J the longest uncovered piece (length L), one of the r speeds
// covers measure >= L/r of J; by the one-speed bound 2L/N + 2(N-2)/(N^2 w) this bounds w.
// With r=1 the speed must contain all of J in one bad interval.
use std::io::Write;
#[derive(Clone, Copy, Debug)] struct Q(i128, i128);
fn lt(a: Q, b: Q) -> bool { a.0.checked_mul(b.1).unwrap() < b.0.checked_mul(a.1).unwrap() }
fn le(a: Q, b: Q) -> bool { !lt(b, a) }
fn fl(a: Q) -> f64 { a.0 as f64 / a.1 as f64 }
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
// subtract open bad set of w from a union of closed pieces
fn cut(n: i128, w: i128, ps: &[(Q, Q)], out: &mut Vec<(Q, Q)>) {
    out.clear();
    for &(a, b) in ps {
        let mut cur = a;
        let mut z = (w * a.0).div_euclid(a.1);
        let mut dead = false;
        loop {
            let l = Q(z * n - 1, n * w); let r = Q(z * n + 1, n * w);
            if lt(b, l) { break; }
            if le(r, cur) { z += 1; continue; }
            if le(cur, l) { out.push((cur, l)); }
            cur = r;
            if lt(b, cur) { dead = true; break; }
            z += 1;
        }
        if !dead && le(cur, b) { out.push((cur, b)); }
    }
}
fn bad_at(n: i128, w: i128, t: Q) -> bool { let x = (w * t.0).rem_euclid(t.1); x.min(t.1 - x) * n < t.1 }
struct S { n: i128, nodes: u64, cap: u64, capped: bool, wlim: i128, skipped: u64, sols: Vec<Vec<i128>>, maxsols: usize }
fn dfs(s: &mut S, u: &[(Q, Q)], chosen: &mut Vec<i128>, r: usize, minw_banned: &std::collections::HashSet<i128>) {
    if s.sols.len() >= s.maxsols { return; }
    s.nodes += 1; if s.nodes > s.cap { s.capped = true; return; }
    if u.is_empty() { let mut v = chosen.clone(); v.sort(); if !s.sols.contains(&v) { s.sols.push(v); } return; }
    if r == 0 { return; }
    let n = s.n;
    let mut best = 0; let mut bl = -1.0f64;
    for (i, &(a, b)) in u.iter().enumerate() { let l = (b.0 as f64 * a.1 as f64 - a.0 as f64 * b.1 as f64) / (a.1 as f64 * b.1 as f64); if l > bl { bl = l; best = i; } }
    let (a, b) = u[best];
    let zero = !lt(a, b);
    if zero {
        // all pieces are points: the lcm of the denominators covers them all
        let mut l: i128 = 1; for &(x, _) in u { let d = x.1 / gcd(x.0, x.1); l = match (l / gcd(l, d)).checked_mul(d) { Some(v) if v < (1i128 << 62) => v, _ => { s.skipped += 1; return; } }; }
        println!("POINTRESIDUAL n={} chosen={:?} lcm={}", n, chosen, l); chosen.push(l); let mut v = chosen.clone(); v.sort(); s.sols.push(v); chosen.pop(); return;
    }
    // exact length as rational
    let len = Q(b.0 * a.1 - a.0 * b.1, a.1 * b.1);
    let mut cands: Vec<i128> = vec![];
    if r == 1 {
        // w with closed [a,b] inside (zN-1,zN+1)/(Nw): (zN-1)/(Nb') ... w > (zN-1)/(N a) and w < (zN+1)/(N b)
        let wmax = 2.0 / (n as f64 * fl(len)) + 1.0;
        if wmax > s.wlim as f64 { s.skipped += 1; return; }
        let zmax = (wmax * fl(b)) as i128 + 2;
        for z in 0..=zmax {
            let lo = ((z * n - 1) * a.1).div_euclid(n * a.0) + 1; // w a > z - 1/N
            let hn = (z * n + 1) * b.1; let hd = n * b.0; let hi = (hn - 1).div_euclid(hd); // w b < z + 1/N
            let mut w = lo.max(1);
            while w <= hi { if u.iter().all(|&(x, _)| bad_at(n, w, x)) { cands.push(w); } w += 1; }
        }
    } else {
        let frac = 1.0 / r as f64 - 2.0 / n as f64;
        assert!(frac > 0.0);
        let wmax = (2.0 * (n as f64 - 2.0) / (n as f64 * n as f64 * fl(len) * frac)) * 1.000001 + 2.0;
        if wmax > s.wlim as f64 { s.skipped += 1; return; }
        let need = fl(len) / r as f64 * 0.999999;
        // components meeting [a,b]: for each index z the speeds w with (zN+1)/(Nw) > a and (zN-1)/(Nw) < b
        let wmax = wmax as i128; let fa = fl(a); let fb = fl(b);
        let mut w = 1i128;
        while w <= wmax {
            let wf = w as f64;
            let z0 = (wf * fa - 1.0 / n as f64).floor() as i64; let z1 = (wf * fb + 1.0 / n as f64).ceil() as i64;
            let mut m = 0.0;
            for z in z0..=z1 { let l = ((z as f64) - 1.0 / n as f64) / wf; let h = ((z as f64) + 1.0 / n as f64) / wf; let o = h.min(fb) - l.max(fa); if o > 0.0 { m += o; } }
            if m >= need { cands.push(w); }
            w += 1;
        }
    }
    let mut banned = minw_banned.clone();
    let mut nu = vec![];
    for w in cands {
        if banned.contains(&w) || chosen.contains(&w) { continue; }
        cut(n, w, u, &mut nu);
        chosen.push(w); let c = nu.clone(); dfs(s, &c, chosen, r - 1, &banned); chosen.pop();
        banned.insert(w);
    }
}
pub fn search(k: i128, n: i128, base: &[i128], r: usize, cap: u64, wlim: i128, maxsols: usize) -> (Vec<Vec<i128>>, u64, bool, u64) {
    let m = n - k - 1; let mut u = vec![(Q(1, n), Q(n - 1, m * n))]; let mut o = vec![];
    for &w in base { cut(n, w, &u, &mut o); std::mem::swap(&mut u, &mut o); }
    let mut s = S { n, nodes: 0, cap, capped: false, wlim, skipped: 0, sols: vec![], maxsols };
    dfs(&mut s, &u, &mut vec![], r, &Default::default());
    // verify every solution independently at breakpoints and midpoints
    for v in &s.sols { let mut all = base.to_vec(); all.extend(v); assert!(verify_cover(k, n, &all), "bad solution {:?} n={}", v, n); }
    (s.sols, s.nodes, s.capped, s.skipped)
}
fn red(a: Q) -> Q { let g = gcd(a.0, a.1).max(1); Q(a.0 / g, a.1 / g) }
fn verify_cover(k: i128, n: i128, ws: &[i128]) -> bool {
    if ws.iter().any(|&w| w > 3_000_000) { return true; }
    let m = n - k - 1; let lo = Q(1, n); let hi = Q(n - 1, m * n); let mut pts = vec![lo, hi];
    for &w in ws { let z0 = w / n - 1; let z1 = w * (n - 1) / (m * n) + 2; for z in z0.max(0)..=z1 { for p in [Q(z * n - 1, n * w), Q(z * n + 1, n * w)] { if le(lo, p) && le(p, hi) { pts.push(p); } } } }
    pts.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)));
    for i in 0..pts.len() { let p = red(pts[i]); if !ws.iter().any(|&w| bad_at(n, w, p)) { return false; }
        if i + 1 < pts.len() && lt(pts[i], pts[i + 1]) { let q = red(pts[i + 1]); let md = red(Q(p.0 * q.1 + q.0 * p.1, 2 * p.1 * q.1)); if !ws.iter().any(|&w| bad_at(n, w, md)) { return false; } } }
    true
}
fn list(s: &str) -> Vec<i128> { s.split(',').filter(|t| !t.is_empty()).map(|t| t.parse().unwrap()).collect() }
fn fam_speeds(l: &str, nn: i128) -> Option<Vec<i128>> {
    let f: Vec<&str> = l.split('|').collect(); let mut v: Vec<i128> = list(&f[1][2..]).iter().map(|&a| nn - a).collect(); v.extend(list(&f[2][2..]).iter().map(|&a| 2 * nn - 2 * a - 1));
    for s in f[3][2..].split(';').filter(|s| !s.is_empty()) { let b = list(s); let d = b[1] - b[0]; let num = b[2] * (nn - b[1]) + b[3] - b[4]; if num % d != 0 { return None; } v.push(num / d * (nn - b[0]) - b[3]); }
    Some(v)
}
fn combos(len: usize, r: usize) -> Vec<Vec<usize>> { if r == 0 { return vec![vec![]]; } let mut out = vec![]; for c in combos(len, r - 1) { let st = c.last().map_or(0, |&x| x + 1); for i in st..len { let mut d = c.clone(); d.push(i); out.push(d); } } out }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t0 = std::time::Instant::now(); let mut last = t0;
    match a[1].as_str() {
        // control: k n speeds(comma) r  -> remove every r-subset and search
        "drop" => { let k: i128 = a[2].parse().unwrap(); let n: i128 = a[3].parse().unwrap(); let sp = list(&a[4]); let r: usize = a[5].parse().unwrap();
            let (mut tot, mut found, mut orig, mut capn, mut skip) = (0, 0, 0, 0, 0);
            for c in combos(sp.len(), r) { if t0.elapsed().as_secs() > 150 { println!("TIMESTOP"); break; }
                let base: Vec<i128> = sp.iter().enumerate().filter(|(i, _)| !c.contains(i)).map(|x| *x.1).collect(); let mut want: Vec<i128> = c.iter().map(|&i| sp[i]).collect(); want.sort();
                let (s, _, cp, sk) = search(k, n, &base, r, 2_000_000, 20_000_000, 40); tot += 1; if !s.is_empty() { found += 1; } if s.contains(&want) { orig += 1; } if cp { capn += 1; } if sk > 0 { skip += 1; }
                if last.elapsed().as_secs() >= 20 { last = std::time::Instant::now(); println!("PROGRESS {} found {} orig {}", tot, found, orig); std::io::stdout().flush().unwrap(); } }
            println!("SUMMARY drop k={} n={} r={} subsets={} with_solution={} original_recovered={} capped={} with_skips={}", k, n, r, tot, found, orig, capn, skip); }
        // sigma: familyfile r nmin nmax seconds seed : random family, class instance, random r-subset removed
        "sigma" => { let k: i128 = 8; let lines: Vec<String> = std::fs::read_to_string(&a[2]).unwrap().lines().map(|s| s.to_string()).collect(); let r: usize = a[3].parse().unwrap(); let nmin: i128 = a[4].parse().unwrap(); let nmax: i128 = a[5].parse().unwrap(); let secs: u64 = a[6].parse().unwrap(); let mut x: u64 = a[7].parse().unwrap();
            let pad = a.len() > 8; // pad: 7-speed families, remove r-1 and search r
            let mut rng = move |m: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % m };
            let (mut tot, mut hits, mut capn, mut full_complete) = (0u64, 0u64, 0u64, 0u64); let mut fams_seen = std::collections::HashSet::new();
            while t0.elapsed().as_secs() < secs {
                let fi = rng(lines.len() as u64) as usize; let start = nmin + rng((nmax - nmin + 1) as u64) as i128;
                let mut got = None; for nn in start..start + 2520 { if let Some(v) = fam_speeds(&lines[fi], nn) { got = Some((nn, v)); break; } }
                let (nn, sp) = match got { Some(g) => g, None => continue };
                let rem = if pad { r - 1 } else { r };
                let cs = combos(sp.len(), rem); let c = &cs[rng(cs.len() as u64) as usize];
                let base: Vec<i128> = sp.iter().enumerate().filter(|(i, _)| !c.contains(i)).map(|x| *x.1).collect();
                assert!(base.len() + r <= 8);
                let (s, _, cp, sk) = search(k, nn, &base, r, 200_000, 5_000_000, 1);
                tot += 1; fams_seen.insert(fi); if cp { capn += 1; } if !cp && sk == 0 { full_complete += 1; }
                if let Some(v) = s.first() { hits += 1; println!("HIT n={} fam={} base={:?} add={:?}", nn, fi, base, v); }
                if last.elapsed().as_secs() >= 20 { last = std::time::Instant::now(); println!("PROGRESS tried {} hits {} complete {}", tot, hits, full_complete); std::io::stdout().flush().unwrap(); }
            }
            println!("SUMMARY sigma r={} N=[{},{}] pad={} tried={} families={} fully_complete={} capped={} covers_found={} secs={}", r, nmin, nmax, pad, tot, fams_seen.len(), full_complete, capn, hits, t0.elapsed().as_secs()); }
        // base: k nmin nmax r offsets : base = {N-o}, search r more, for each N
        "base" => { let k: i128 = a[2].parse().unwrap(); let lo: i128 = a[3].parse().unwrap(); let hi: i128 = a[4].parse().unwrap(); let r: usize = a[5].parse().unwrap(); let off = list(&a[6]);
            let (mut done, mut complete, mut hit) = (0, 0, 0);
            for nn in lo..=hi { if t0.elapsed().as_secs() > 150 { println!("TIMESTOP at {}", nn); break; }
                let base: Vec<i128> = off.iter().map(|&o| nn - o).collect(); let (s, nodes, cp, sk) = search(k, nn, &base, r, 3_000_000, 5_000_000, 1); done += 1; if !cp && sk == 0 { complete += 1; }
                if let Some(v) = s.first() { hit += 1; println!("HIT n={} base={:?} add={:?}", nn, base, v); }
                if last.elapsed().as_secs() >= 20 { last = std::time::Instant::now(); println!("PROGRESS N={} nodes={} complete {}", nn, nodes, complete); std::io::stdout().flush().unwrap(); } }
            println!("SUMMARY base k={} off={:?} r={} N={}..{} done={} fully_complete={} N_with_cover={}", k, off, r, lo, hi, done, complete, hit); }
        _ => {}
    }
}
