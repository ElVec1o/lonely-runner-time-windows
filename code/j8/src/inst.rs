// controls, cross-check, exact instantiation, E3
use super::*;
use std::collections::{HashMap, HashSet, BTreeSet};


#[derive(Clone)]
pub struct Line { pub k: i64, pub pm: u32, pub hm: u32, pub bs: Vec<(i64, i64, i64, i64, i64)>, pub t: String, pub size: usize, pub raw: String }
fn set(s: &str) -> u32 { s.split(',').filter(|x| !x.is_empty()).fold(0, |m, x| m | 1 << x.parse::<u32>().unwrap()) }
pub fn read(path: &str) -> Vec<Line> {
    std::fs::read_to_string(path).unwrap().lines().map(|l| { let f: Vec<&str> = l.split('|').collect();
        Line { k: f[0].parse().unwrap(), pm: set(&f[1][2..]), hm: set(&f[2][2..]), bs: f[3][2..].split(';').filter(|x| !x.is_empty()).map(|m| { let v: Vec<i64> = m.split(',').map(|x| x.parse().unwrap()).collect(); (v[0], v[1], v[2], v[3], v[4]) }).collect(), t: f[4][2..].to_string(), size: f[5][5..].parse().unwrap(), raw: l.to_string() } }).collect()
}
fn mems(l: &Line) -> (Cfg, Vec<Mem>) { let cf = Cfg::new(l.k, l.pm, l.hm); let v = l.bs.iter().map(|r| mk_mem(&cf, r.0, r.1, r.2, r.3, r.4).unwrap()).collect(); (cf, v) }
fn keyset(ms: &[Mem]) -> BTreeSet<Key> { ms.iter().map(|m| m.key).collect() }
type Sig = (u32, u32, BTreeSet<Key>);
fn sigs(ls: &[Line]) -> HashSet<Sig> { ls.iter().map(|l| { let (_, m) = mems(l); (l.pm, l.hm, keyset(&m)) }).collect() }

// has FILE k P H "c,cp,n,r,rp;..."
pub fn has(a: &[String]) {
    let ls = read(&a[2]); let k: i64 = a[3].parse().unwrap(); let pm = set(&a[4]); let hm = set(&a[5]);
    let cf = Cfg::new(k, pm, hm);
    let want: BTreeSet<Key> = a[6].split(';').map(|m| { let v: Vec<i64> = m.split(',').map(|x| x.parse().unwrap()).collect(); mk_mem(&cf, v[0], v[1], v[2], v[3], v[4]).expect("never integral").key }).collect();
    let mut n = 0;
    for l in &ls { if l.pm == pm && l.hm == hm { let (_, m) = mems(l); let ks = keyset(&m); if ks.is_subset(&want) { n += 1; println!("HIT {} {}", if ks == want { "exact" } else { "subset" }, l.raw.split("|touch").next().unwrap()); } } }
    println!("has: {} hits for P={} H={} {}", n, a[4], a[5], a[6]);
}
// hd6 HDSOLS OURLIST : HD weak solutions, after D1/D3, must contain a listed minimal cover with the same (P,H)
pub fn hd(a: &[String]) {
    let list = read(&a[3]); let ls: Vec<(u32, u32, BTreeSet<Key>)> = list.iter().map(|l| { let (_, m) = mems(l); (l.pm, l.hm, keyset(&m)) }).collect();
    let (mut tot, mut ok, mut fail, mut notweak, mut crt_empty, mut over) = (0, 0, 0, 0, 0, 0);
    let pf = |s: &str| -> Q { let v: Vec<i128> = s.split('/').map(|x| x.parse().unwrap()).collect(); q(v[0], v[1]) };
    for line in std::fs::read_to_string(&a[2]).unwrap().lines() {
        let f: Vec<&str> = line.split('|').collect(); if f.len() < 5 { continue; } tot += 1;
        let k: i64 = f[0].split(',').nth(2).unwrap().parse().unwrap();
        let (mut pm, mut hm) = (0u32, 0u32);
        for t in f[1].split(',').filter(|x| !x.is_empty()) { let v: Vec<i64> = t.split(':').map(|x| x.parse().unwrap()).collect(); let (z, be) = (v[0], v[1]);
            if z == 1 { pm |= 1 << be; }
            else if z == 2 && be.rem_euclid(2) == 0 { pm |= 1 << (be / 2); }
            else if z == 2 { let al = (be - 1).div_euclid(2); if al == 0 { pm |= 1 << 1; } else if al == k { pm |= 1 << k; } else if al > 0 { hm |= 1 << al; } }
            else { let p = (0..=k).find(|&p| (p - 1) * z <= be - 1 && be + 1 <= (p + 1) * z).expect("D1 pivot"); pm |= 1 << p; } }
        let mut bigs: Vec<(Q, Q, Q, Q)> = vec![];
        for t in f[2].split(' ').filter(|x| !x.is_empty()) { if let Some(r) = t.strip_prefix("P:") { let x = pf(r); if x.d == 1 { pm |= 1 << x.n; } } else { let v: Vec<Q> = t[2..].split(';').map(|x| pf(x)).collect(); bigs.push((v[0], v[1], v[2], v[3])); } }
        let ms: Vec<Mem> = 'it: loop {
            let cf = Cfg::new(k, pm, hm); let mut out: Vec<Mem> = vec![];
            for &(s, lam, kap, x0) in &bigs {
                let mut us: Vec<(i64, i64)> = vec![];
                for (i, &x) in cf.holes.iter().enumerate() { if qi(x as i128).sub(x0).div(s).d != 1 { continue; } let r = qi((x * x) as i128).add(lam.mul(qi(x as i128))).add(kap).div(s).mul(qi(-1)); assert!(r.d == 1);
                    let lo = r.sub(qi(1)).mul(s); let hi = r.add(qi(1)).mul(s); if lo.le(cf.er[i]) && qi(0).sub(cf.el[i]).le(hi) { us.push((x, r.n as i64)); } }
                if us.len() == 1 { pm |= 1 << us[0].0; continue 'it; }
                if us.is_empty() { continue; }
                let (c, r) = us[0]; let (cp, rp) = us[1];
                let n = qi((cp - c) as i128).div(s); assert!(n.d == 1);
                let m = mk_mem(&cf, c, cp, n.n as i64, r, rp).expect("integral");
                if !out.iter().any(|o| o.key == m.key) { out.push(m); }
            }
            break out;
        };
        let cf = Cfg::new(k, pm, hm);
        if (pm.count_ones() + hm.count_ones()) as usize + ms.len() > k as usize { over += 1; }
        if !uncovered(&cf, &ms).is_empty() { notweak += 1; println!("NOTWEAK {}", line); continue; }
        let mut am = full_mask(); for m in &ms { am = and(&am, &m.nmask); } if !nz(&am) { crt_empty += 1; }
        let ks = keyset(&ms);
        if ls.iter().any(|e| e.0 == pm && e.1 == hm && e.2.is_subset(&ks)) { ok += 1; } else { fail += 1; println!("MISSING pm={} hm={} keys={:?} {}", pm, hm, ks, line); }
    }
    println!("hd6: hd_solutions={} contained={} missing={} not_weak_after_transform={} oversize={} transformed_with_empty_CRT={}", tot, ok, fail, notweak, over, crt_empty);
}
// pool K KS NB LIST : independent point-branching enumeration over all types with |n|<=NB; compare with cascade list
pub fn pool(a: &[String]) {
    let k: i64 = a[2].parse().unwrap(); let ks: usize = a[3].parse().unwrap(); let nb: i64 = a[4].parse().unwrap(); let list = read(&a[5]);
    let crt = std::env::var_os("NOCRT").is_none();
    let mut found: HashSet<Sig> = HashSet::new(); let ls = sigs(&list); let mut inpool: HashSet<Sig> = HashSet::new();
    let cfgs = all_cfgs(k, ks); let t0 = std::time::Instant::now(); let mut last = t0; let mut totn = 0u64; let mut unres = 0;
    for (ci, &(pm, hm)) in cfgs.iter().enumerate() {
        if ci < std::env::var("FROM").map(|x| x.parse().unwrap()).unwrap_or(0) { continue; }
        if last.elapsed().as_secs() >= 20 { last = std::time::Instant::now(); println!("PROGRESS {}/{} {}s", ci, cfgs.len(), t0.elapsed().as_secs()); std::io::stdout().flush().unwrap(); }
        if t0.elapsed().as_secs() > 500 { println!("STOPPED at cfg {}", ci); unres += cfgs.len() - ci; break; }
        let tcf = std::time::Instant::now();
        let cf = Cfg::new(k, pm, hm); let base = (pm.count_ones() + hm.count_ones()) as usize;
        let mut ms: Vec<Mem> = vec![]; let mut seen = HashSet::new();
        for i in 0..cf.holes.len() { for j in 0..cf.holes.len() { if i >= j { continue; } for n in 1..=nb {
            let (c, cp) = (cf.holes[i], cf.holes[j]); let s = q((cp - c) as i128, n as i128);
            if s.lt(q(1, 2)) { continue; }
            let rg = |ix: usize| -> (i128, i128) { (qi(0).sub(cf.el[ix]).div(s).sub(qi(1)).ceil(), cf.er[ix].div(s).add(qi(1)).floor()) };
            let (a1, b1) = rg(i); let (a2, b2) = rg(j);
            for r in a1..=b1 { for rp in a2..=b2 { if let Some(m) = mk_mem(&cf, c, cp, n, r as i64, rp as i64) { if seen.insert(m.key) { ms.push(m); } } } } } } }
        for s in ls.iter().filter(|s| s.0 == pm && s.1 == hm && s.2.iter().all(|key| seen.contains(key))) { inpool.insert(s.clone()); }
        drop(seen);
        // dfs
        struct P<'a> { cf: &'a Cfg, pool: &'a [Mem], by: Vec<Vec<(Q, Q, usize)>>, chosen: Vec<Mem>, ban: Vec<bool>, left: usize, crt: bool, nodes: u64, found: Vec<BTreeSet<Key>> }
        fn go(p: &mut P) {
            p.nodes += 1; if p.nodes > 100_000_000 { return; }
            let g = uncovered(p.cf, &p.chosen);
            if g.is_empty() { p.found.push(keyset(&p.chosen)); return; }
            if p.left == 0 { return; }
            let (i, a, _) = g[0];
            let left = p.left; let pl = p.pool;
            let list: Vec<usize> = p.by[i].iter().filter(|t| t.0.le(a) && a.lt(t.1)).map(|t| t.2).filter(|&x| !p.ban[x] && (left > 1 || g.iter().all(|gg| pl[x].iv.iter().any(|v| v.0 == gg.0 && v.1.le(gg.1) && gg.2.le(v.2))))).collect();
            let mut done = vec![];
            for x in list {
                let m = p.pool[x].clone();
                let mut okc = true; if p.crt { let mut am = m.nmask; for o in &p.chosen { am = and(&am, &o.nmask); } okc = nz(&am); }
                if okc { p.chosen.push(m); if essential_all(p.cf, &p.chosen) { p.left -= 1; go(p); p.left += 1; } p.chosen.pop(); }
                p.ban[x] = true; done.push(x);
            }
            for x in done { p.ban[x] = false; }
        }
        let mut by = vec![vec![]; cf.holes.len()]; for (x, m) in ms.iter().enumerate() { for t in &m.iv { by[t.0].push((t.1, t.2, x)); } }
        let mut p = P { cf: &cf, pool: &ms, by, chosen: vec![], ban: vec![false; ms.len()], left: ks - base, crt, nodes: 0, found: vec![] };
        go(&mut p); totn += p.nodes; if p.nodes > 100_000_000 { unres += 1; println!("UNRES cfg {}", ci); }
        for f in p.found { found.insert((pm, hm, f)); }
        println!("CFGDONE {} pm={} hm={} nodes={} ms={}", ci, pm, hm, p.nodes, tcf.elapsed().as_millis());
    }
    let in_pool: Vec<&Sig> = inpool.iter().collect();
    let miss_in_cascade = found.iter().filter(|f| !ls.contains(*f)).count();
    let miss_in_pool = in_pool.iter().filter(|s| !found.contains(**s)).count();
    for f in found.iter().filter(|f| !ls.contains(*f)).take(5) { println!("POOL-ONLY {:?}", f); }
    println!("SUMMARY pool k={} ks={} nb={} configs={} nodes={} unresolved={} pool_solutions={} cascade_list={} cascade_within_pool={} pool_not_in_cascade={} cascade_in_pool_not_found={} secs={}", k, ks, nb, cfgs.len(), totn, unres, found.len(), ls.len(), in_pool.len(), miss_in_cascade, miss_in_pool, t0.elapsed().as_secs());
}
// ---------- exact instantiation (independent of the limit model) ----------
// speeds of a list entry at N, from the data only
pub fn speeds(l: &Line, nn: i128) -> Option<Vec<i128>> {
    let m = nn - l.k as i128 - 1; let mut v = vec![];
    for a in 0..=l.k { if l.pm >> a & 1 == 1 { v.push(nn - a as i128); } }
    for a in 0..l.k { if l.hm >> a & 1 == 1 { v.push(2 * nn - 2 * a as i128 - 1); } }
    for &(c, cp, n, r, rp) in &l.bs { let num = n as i128 * (nn - cp as i128) + (r - rp) as i128; let d = (cp - c) as i128; if num % d != 0 { return None; } let w = (num / d) * (nn - c as i128) - r as i128; if w <= m { return None; } v.push(w); }
    let mut s = v.clone(); s.sort(); s.dedup(); if s.len() != v.len() { return None; }
    Some(v)
}
type F = (i128, i128);
fn flt(a: F, b: F) -> bool { a.0 * b.1 < b.0 * a.1 }
fn fle(a: F, b: F) -> bool { a.0 * b.1 <= b.0 * a.1 }
// verifier 1: closed good pieces of [1/N,(N-1)/(mN)]
pub fn good(k: i128, nn: i128, ws: &[i128]) -> Vec<(F, F)> {
    let m = nn - k - 1; let lo = (1, nn); let hi = (nn - 1, m * nn);
    let mut iv: Vec<(F, F)> = vec![];
    for &w in ws { let z0 = (w / nn - 2).max(0); let z1 = w * (nn - 1) / (m * nn) + 2; for z in z0..=z1 { let l = (z * nn - 1, nn * w); let r = (z * nn + 1, nn * w); if flt(l, hi) && flt(lo, r) || !flt(hi, l) && !flt(r, lo) { iv.push((l, r)); } } }
    iv.sort_by(|a, b| (a.0 .0 * b.0 .1).cmp(&(b.0 .0 * a.0 .1)));
    let mut cur = lo; let mut g = vec![];
    for &(l, r) in &iv { if fle(r, cur) { continue; } if flt(hi, l) { break; } if fle(cur, l) { g.push((cur, l)); } cur = r; }
    if fle(cur, hi) { g.push((cur, hi)); }
    g
}
fn red(a: F) -> F { let g = gcd(a.0, a.1).max(1); (a.0 / g, a.1 / g) }
fn isbad(nn: i128, w: i128, t: F) -> bool { let x = (w * t.0).rem_euclid(t.1); x.min(t.1 - x).checked_mul(nn).unwrap() < t.1 }
// verifier 2: every breakpoint and every midpoint, tested directly with ||wt|| < 1/N
pub fn cover2(k: i128, nn: i128, ws: &[i128]) -> bool {
    let m = nn - k - 1; let lo = (1, nn); let hi = (nn - 1, m * nn);
    let mut pts = vec![lo, hi];
    for &w in ws { let z0 = (w / nn - 2).max(0); let z1 = w * (nn - 1) / (m * nn) + 2; for z in z0..=z1 { for p in [(z * nn - 1, nn * w), (z * nn + 1, nn * w)] { if fle(lo, p) && fle(p, hi) { pts.push(p); } } } }
    pts.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)));
    for i in 0..pts.len() { let p = red(pts[i]); if !ws.iter().any(|&w| isbad(nn, w, p)) { return false; }
        if i + 1 < pts.len() && flt(pts[i], pts[i + 1]) { let b = red(pts[i + 1]); let md = red((p.0 * b.1 + b.0 * p.1, 2 * p.1 * b.1)); if !ws.iter().any(|&w| isbad(nn, w, md)) { return false; } } }
    true
}
// inst LIST SIZE [needTempty:0/1]
pub fn inst(a: &[String]) {
    let list = read(&a[2]); let size: usize = a[3].parse().unwrap(); let te = a[4] == "1";
    let noff: i128 = std::env::var("NOFF").map(|x| x.parse().unwrap()).unwrap_or(4); let offs: Vec<i128> = (0..noff).map(|i| MD as i128 * i).collect();
    let (mut nsol, mut ninst, mut ncov, mut dis, mut skipped) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut hitsol = vec![]; let t0 = std::time::Instant::now(); let mut last = t0;
    for (si, l) in list.iter().enumerate() {
        if l.size != size || (te && !l.t.is_empty()) { continue; } nsol += 1;
        if last.elapsed().as_secs() >= 20 { last = std::time::Instant::now(); println!("PROGRESS {}/{} inst {}", si, list.len(), ninst); std::io::stdout().flush().unwrap(); }
        let (_, ms) = mems(l); let mut am = full_mask(); for m in &ms { am = and(&am, &m.nmask); }
        let mut c = 0u64; let mut hits = vec![]; let mut here = 0;
        for res in 0..MD as i128 { if am[(res / 64) as usize] >> (res % 64) & 1 == 0 { continue; }
            let mut first = res; while first < 297 { first += MD as i128; }
            for &o in &offs { let nn = first + o; let ws = match speeds(l, nn) { Some(w) => w, None => { skipped += 1; continue; } };
                assert!(ws.len() == l.size); ninst += 1; here += 1;
                let g = good(l.k as i128, nn, &ws); let c2 = cover2(l.k as i128, nn, &ws);
                if g.is_empty() != c2 { dis += 1; println!("DISAGREE N={} {}", nn, l.raw); }
                if g.is_empty() && c2 { c += 1; hits.push(nn); if std::env::var_os("ALLHITS").is_some() { println!("H {} {}", nn, si); } } } }
        if c > 0 { ncov += c; hits.sort(); hitsol.push(si); println!("REALCOVER sol {} covers {}/{} N={:?} e.g. W={:?} :: {}", si, c, here, &hits[..hits.len().min(8)], speeds(l, hits[0]).unwrap(), l.raw.split("|touch").next().unwrap()); }
    }
    println!("SUMMARY inst sols={} instances={} skipped_nonvalid={} real_covers={} solutions_with_cover={} verifier_disagreements={} secs={}", nsol, ninst, skipped, ncov, hitsol.len(), dis, t0.elapsed().as_secs());
}
// ctl K N "w1,w2,..." : verifiers on explicit speeds, then on each single deletion and +1 perturbation
pub fn ctl(a: &[String]) {
    let k: i128 = a[2].parse().unwrap(); let nn: i128 = a[3].parse().unwrap(); let ws: Vec<i128> = a[4].split(',').map(|x| x.parse().unwrap()).collect();
    println!("given: good_pieces={} cover2={}", good(k, nn, &ws).len(), cover2(k, nn, &ws));
    let mut del = 0; let mut per = 0;
    for i in 0..ws.len() { let mut w = ws.clone(); w.remove(i); if !good(k, nn, &w).is_empty() && !cover2(k, nn, &w) { del += 1; } let mut w = ws.clone(); w[i] += 1; if !good(k, nn, &w).is_empty() && !cover2(k, nn, &w) { per += 1; } }
    println!("deletions rejected by both {}/{} ; +1 perturbations rejected by both {}/{}", del, ws.len(), per, ws.len());
}
// R(G) inside B(v)
fn covers_all(nn: i128, v: i128, g: &[(F, F)]) -> bool { g.iter().all(|&(a, b)| { let z = (2 * v * a.0 + a.1) / (2 * a.1); flt((z * nn - 1, nn * v), a) && flt(b, (z * nn + 1, nn * v)) }) }
// e3 LIST N0 N1 : family-B spare test for every 7-member entry
pub fn e3(a: &[String]) {
    let list = read(&a[2]); let n0: i128 = a[3].parse().unwrap(); let n1: i128 = a[4].parse().unwrap();
    for (si, l) in list.iter().enumerate() {
        if l.size != std::env::var("E3SIZE").map(|x| x.parse().unwrap()).unwrap_or(7) { continue; }
        let (_, ms) = mems(l); let mut am = full_mask(); for m in &ms { am = and(&am, &m.nmask); }
        let k = l.k as i128;
        let (mut inst, mut hits, mut tested, mut finite, mut unres) = (0u64, 0u64, 0u64, 0u64, 0u64);
        let mut tsets: BTreeSet<Vec<i128>> = BTreeSet::new(); let mut npieces: BTreeSet<usize> = BTreeSet::new();
        let t0 = std::time::Instant::now(); let mut sample = vec![];
        for nn in n0..=n1 {
            if am[(nn % MD as i128 / 64) as usize] >> (nn % MD as i128 % 64) & 1 == 0 { continue; }
            let ws = match speeds(l, nn) { Some(w) => w, None => continue }; inst += 1;
            let g = good(k, nn, &ws); npieces.insert(g.len());
            if g.is_empty() { println!("KS-COVER by seven N={} W={:?}", nn, ws); continue; }
            let tc: Vec<i128> = (0..=k).filter(|&c| g.iter().any(|&(x, y)| fle(x, (1, nn - c)) && fle((1, nn - c), y))).collect(); tsets.insert(tc.clone());
            let mut lc = 1i128; for &c in &tc { lc = lc / gcd(lc, nn - c) * (nn - c); }
            // longest piece
            let mut best: Option<(F, F)> = None; let mut bl = qi(0);
            for &(x, y) in &g { let len = q(y.0, y.1).sub(q(x.0, x.1)); if bl.lt(len) { bl = len; best = Some((x, y)); } }
            if best.is_none() { finite += 1; println!("COUNTEREXAMPLE(R3) finite residual N={} W={:?}", nn, ws); continue; }
            if sample.len() < 3 && (nn >= 1000 || sample.is_empty()) { sample.push((nn, g.iter().map(|&(x, y)| { let len = q(y.0, y.1).sub(q(x.0, x.1)); format!("[x={:.3} len*N^4={:.3}]", (nn as f64) - x.1 as f64 / x.0 as f64, len.n as f64 / len.d as f64 * (nn as f64).powi(4)) }).collect::<Vec<_>>().join(" "))); }
            // v < 2/(N l), v multiple of lc
            let vmax = qi(2).div(qi(nn).mul(bl)).floor();
            if vmax / lc > 5_000_000 { unres += 1; continue; }
            let mut v = lc;
            while v <= vmax { tested += 1; if covers_all(nn, v, &g) { let mut all = ws.clone(); all.push(v); let ok = good(k, nn, &all).is_empty() && cover2(k, nn, &all); hits += 1; println!("HIT J({},{}) N={} v={} verified_both={} new={} W={:?}", k, nn - k - 1, nn, v, ok, !ws.contains(&v), all); } v += lc; }
        }
        println!("E3 sol {} :: {} :: instances={} v_tested={} hits={} finite_residuals={} unresolved_N={} rigid_sets_in_R={:?} piece_counts={:?} secs={}", si, l.raw.split("|touch").next().unwrap(), inst, tested, hits, finite, unres, tsets, npieces, t0.elapsed().as_secs());
        for s in sample { println!("   residual N={}: {}", s.0, s.1); }
    }
}
pub fn stats(a: &[String]) {
    let list = read(&a[2]);
    let mut by: HashMap<(usize, bool), usize> = HashMap::new(); let mut maxn = 0; let mut mins = qi(99); let mut one = 0; let mut nonmin7 = 0;
    for l in &list { let (cf, ms) = mems(l); *by.entry((l.size, l.t.is_empty())).or_insert(0) += 1; for b in &l.bs { maxn = maxn.max(b.2.abs()); } for m in &ms { if m.s.lt(mins) { mins = m.s; } if m.iv.len() < 2 { one += 1; } }
        assert!(uncovered(&cf, &ms).is_empty()); if !essential_all(&cf, &ms) { nonmin7 += 1; } }
    let n = sigs(&list).len();
    let mut v: Vec<_> = by.iter().collect(); v.sort();
    println!("stats entries={} distinct={} (size,Tempty)->count {:?} max|n|={} min_step={}/{} members_with_<2_useful_holes={} non_minimal={}", list.len(), n, v, maxn, mins.n, mins.d, one, nonmin7);
}
