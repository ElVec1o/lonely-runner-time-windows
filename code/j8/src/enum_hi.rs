// E2: cascade-complete NF limit model search (private classification document, path redacted, Sec.6 + review corrections). Exact i128 rationals.
mod inst;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::io::Write;

pub fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q { pub n: i128, pub d: i128 }
pub fn q(n: i128, d: i128) -> Q { assert!(d != 0); let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
pub fn qi(n: i128) -> Q { Q { n, d: 1 } }
impl Q {
    pub fn add(self, o: Q) -> Q { if self.d == o.d { q(self.n + o.n, self.d) } else { q(self.n * o.d + o.n * self.d, self.d * o.d) } }
    pub fn sub(self, o: Q) -> Q { self.add(Q { n: -o.n, d: o.d }) }
    pub fn mul(self, o: Q) -> Q { q(self.n * o.n, self.d * o.d) }
    pub fn div(self, o: Q) -> Q { q(self.n * o.d, self.d * o.n) }
    pub fn c(self, o: Q) -> Ordering { if self.d == o.d { self.n.cmp(&o.n) } else { (self.n * o.d).cmp(&(o.n * self.d)) } }
    pub fn lt(self, o: Q) -> bool { self.c(o) == Ordering::Less }
    pub fn le(self, o: Q) -> bool { self.c(o) != Ordering::Greater }
    pub fn floor(self) -> i128 { self.n.div_euclid(self.d) }
    pub fn ceil(self) -> i128 { -((-self.n).div_euclid(self.d)) }
}
fn qmax(a: Q, b: Q) -> Q { if a.lt(b) { b } else { a } }
fn qmin(a: Q, b: Q) -> Q { if a.lt(b) { a } else { b } }

pub const MD: i64 = 2520;
pub const NW: usize = 40;
pub type NMask = [u64; NW];
fn full_mask() -> NMask { let mut m = [!0u64; NW]; m[NW - 1] = (1u64 << (2520 - 39 * 64)) - 1; m }
fn and(a: &NMask, b: &NMask) -> NMask { let mut r = [0u64; NW]; for i in 0..NW { r[i] = a[i] & b[i]; } r }
fn nz(a: &NMask) -> bool { a.iter().any(|&x| x != 0) }

// member: big speed type; data representative (c,cp,n,rho,rhop) with signed D=cp-c, n same sign
#[derive(Clone, Debug)]
pub struct Mem { pub s: Q, pub rep: (i64, i64, i64, i64, i64), pub iv: Vec<(usize, Q, Q)>, pub key: Key, pub nmask: NMask, pub centres: u16 }
pub type Key = (i64, i64, u8, u8, i64, i64); // s num, s den, first two class holes in C, residues there

pub struct Cfg { pub k: i64, pub pm: u32, pub hm: u32, pub holes: Vec<i64>, pub el: Vec<Q>, pub er: Vec<Q> } // range [-el,er]; index by hole position
impl Cfg {
    pub fn new(k: i64, pm: u32, hm: u32) -> Cfg {
        let holes: Vec<i64> = (0..=k).filter(|&c| pm >> c & 1 == 0).collect();
        let el = holes.iter().map(|&c| { let z = if c >= 1 && hm >> (c - 1) & 1 == 1 { 2 } else { 1 }; q(c as i128, z) }).collect();
        let er = holes.iter().map(|&c| { let z = if hm >> c & 1 == 1 { 2 } else { 1 }; q(c as i128, z) }).collect();
        Cfg { k, pm, hm, holes, el, er }
    }
    pub fn segments_ok(&self) -> bool { (0..self.k).all(|c| self.pm >> c & 1 == 1 || self.pm >> (c + 1) & 1 == 1 || self.hm >> c & 1 == 1) }
}
// build member from data: hole values c, cp (actual hole numbers), residues r, rp. None if never integral.
pub fn mk_mem(cf: &Cfg, c: i64, cp: i64, n: i64, r: i64, rp: i64) -> Option<Mem> {
    let dd = cp - c; assert!(dd != 0 && n != 0 && (dd > 0) == (n > 0));
    // integrality of j: dd | n(N-cp)+r-rp ; solvable iff gcd(dd,n) | r-rp
    if (r - rp).rem_euclid(gcd(dd as i128, n as i128) as i64) != 0 { return None; }
    let s = q(dd as i128, n as i128);
    // r(x) quadratic: r(x) = -(x^2+lam x+kap)/s ; lam = -(rp-r)/n - c - cp
    let lam = q(-(rp - r) as i128, n as i128).sub(qi((c + cp) as i128));
    let kap = qi(-r as i128).mul(s).sub(qi((c * c) as i128)).sub(lam.mul(qi(c as i128)));
    let mut iv = vec![]; let mut cls: Vec<(usize, i64)> = vec![]; let mut centres = 0u16;
    for (i, &x) in cf.holes.iter().enumerate() {
        if qi((x - c) as i128).div(s).d != 1 { continue; }
        let rx = qi((x * x) as i128).add(lam.mul(qi(x as i128))).add(kap).div(s).mul(qi(-1));
        assert!(rx.d == 1, "non-integer residue");
        let rv = rx.n as i64;
        cls.push((i, rv)); if rv == 0 { centres |= 1 << i; }
        let lo = qi((rv - 1) as i128).mul(s); let hi = qi((rv + 1) as i128).mul(s);
        if lo.le(cf.er[i]) && qi(0).sub(cf.el[i]).le(hi) { iv.push((i, lo, hi)); }
    }
    assert!(cls.len() >= 2);
    let key: Key = (s.n as i64, s.d as i64, cls[0].0 as u8, cls[1].0 as u8, cls[0].1, cls[1].1);
    // integrality: dd | n(N-cp)+r-rp
    let mut nmask = [0u64; NW];
    let ad = dd.abs();
    let ok: Vec<bool> = (0..ad).map(|a| (n * (a - cp) + r - rp).rem_euclid(ad) == 0).collect();
    for a in 0..MD { if ok[(a % ad) as usize] { nmask[(a / 64) as usize] |= 1 << (a % 64); } }
    Some(Mem { s, rep: (c, cp, n, r, rp), iv, key, nmask, centres })
}
// uncovered components of range i
fn gaps_of(cf: &Cfg, ms: &[Mem], skip: usize, i: usize, out: &mut Vec<(usize, Q, Q)>, buf: &mut Vec<(Q, Q)>) {
    let a = qi(0).sub(cf.el[i]); let b = cf.er[i];
    if a == b { return; }
    buf.clear();
    for (mi, m) in ms.iter().enumerate() { if mi == skip { continue; } for t in &m.iv { if t.0 == i { buf.push((t.1, t.2)); } } }
    buf.sort_by(|x, y| x.0.c(y.0));
    let mut cur = a;
    for &(l, h) in buf.iter() {
        if h.le(cur) { continue; }
        if cur.lt(l) { if b.le(l) { break; } out.push((i, cur, l)); }
        cur = h; if b.le(cur) { break; }
    }
    if cur.lt(b) { out.push((i, cur, b)); }
}
fn uncovered(cf: &Cfg, ms: &[Mem]) -> Vec<(usize, Q, Q)> { let mut o = vec![]; let mut buf = vec![]; for i in 0..cf.holes.len() { gaps_of(cf, ms, usize::MAX, i, &mut o, &mut buf); } o }
// every member must cover a set of positive measure not covered by the others
fn essential_all(cf: &Cfg, ms: &[Mem]) -> bool {
    let mut o = vec![]; let mut buf = vec![];
    'outer: for mi in 0..ms.len() {
        for t in &ms[mi].iv {
            let i = t.0; o.clear(); gaps_of(cf, ms, mi, i, &mut o, &mut buf);
            if o.iter().any(|g| qmax(g.1, t.1).lt(qmin(g.2, t.2))) { continue 'outer; }
        }
        return false;
    }
    true
}
pub struct Opt { pub crt: bool, pub nodecap: u64, pub candcap: u64, pub strong: bool }
pub struct St<'a> { cf: &'a Cfg, opt: &'a Opt, ks: usize, base: usize, ms: Vec<Mem>, ban: HashSet<Key>, pub nodes: u64, pub unres: bool, pub why: &'static str, pub nsol: u64, out: &'a mut dyn Write, pub dead_leaf_gap_min: Option<Q>, pub maxcand: u64 }

fn candidates(st: &mut St, g: &[(usize, Q, Q)], rl: usize) -> Vec<Mem> {
    // longest component
    let mut bi = 0; let mut bl = g[0].2.sub(g[0].1);
    for (j, t) in g.iter().enumerate().skip(1) { let l = t.2.sub(t.1); if bl.lt(l) { bl = l; bi = j; } }
    let (xi, g1, g2) = g[bi]; let cf = st.cf; let x = cf.holes[xi];
    let need = bl.div(qi(rl as i128));
    let other: Option<usize> = if rl == 1 { g.iter().find(|t| t.0 != xi).map(|t| t.0) } else { None };
    let mut res = vec![]; let mut seen: HashSet<Key> = HashSet::new(); let mut gen = 0u64;
    let have: Vec<Key> = st.ms.iter().map(|m| m.key).collect();
    for (ci, &cp) in cf.holes.iter().enumerate() {
        if ci == xi { continue; }
        if let Some(o) = other { if ci != o { continue; } }
        let dd = cp - x; let ad = dd.abs() as i128;
        // s = |D|/n >= l/(2 rl)  <=> n <= 2 rl |D| / l   (strong=negative control: s >= l/rl)
        let fac = if st.opt.strong { 1 } else { 2 };
        let nmax = qi(fac * rl as i128 * ad).div(bl).floor();
        if nmax > 20000 { st.unres = true; st.why = "nmax"; return vec![]; }
        for na in 1..=nmax {
            let s = q(ad, na);
            // overlap([(r-1)s,(r+1)s],[g1,g2]) >= need ; 2s >= need holds
            if s.add(s).lt(need) { continue; }
            let rlo = g1.add(need).div(s).sub(qi(1)).ceil(); let rhi = g2.sub(need).div(s).add(qi(1)).floor();
            if rlo > rhi { continue; }
            let plo = qi(0).sub(cf.el[ci]).div(s).sub(qi(1)).ceil(); let phi = cf.er[ci].div(s).add(qi(1)).floor();
            let n = if dd > 0 { na } else { -na } as i64;
            // if the other gap is forced, restrict rp so that the interval at cp contains it
            let (mut plo, mut phi) = (plo, phi);
            if let Some(o) = other { for t in g.iter().filter(|t| t.0 == o) { plo = plo.max(t.2.div(s).sub(qi(1)).ceil()); phi = phi.min(t.1.div(s).add(qi(1)).floor()); } }
            for r in rlo..=rhi { for rp in plo..=phi {
                gen += 1; if gen > st.opt.candcap { st.unres = true; st.why = "candcap"; return vec![]; }
                // cheap integrality / class pre-key
                let m = match mk_mem(cf, x, cp, n, r as i64, rp as i64) { Some(m) => m, None => continue };
                if !seen.insert(m.key) { continue; }
                if st.ban.contains(&m.key) || have.contains(&m.key) { continue; }
                if st.opt.crt { let mut a = m.nmask; for o in &st.ms { a = and(&a, &o.nmask); } if !nz(&a) { continue; } }
                if rl == 1 && !g.iter().all(|t| m.iv.iter().any(|v| v.0 == t.0 && v.1.le(t.1) && t.2.le(v.2))) { continue; }
                st.ms.push(m); let ess = essential_all(cf, &st.ms); let m = st.ms.pop().unwrap();
                if !ess { continue; }
                res.push(m);
            } }
        }
    }
    if gen > st.maxcand { st.maxcand = gen; }
    res
}
fn dfs(st: &mut St) {
    st.nodes += 1; if st.nodes > st.opt.nodecap { st.unres = true; st.why = "nodecap"; }
    if st.unres { return; }
    let g = uncovered(st.cf, &st.ms);
    if g.is_empty() { record(st); return; }
    let rl = st.ks - st.base - st.ms.len();
    if rl == 0 { return; }
    let c = candidates(st, &g, rl);
    let mut done = vec![];
    for m in c {
        if st.unres { break; }
        let key = m.key;
        st.ms.push(m); dfs(st); st.ms.pop();
        st.ban.insert(key); done.push(key);
    }
    for k in done { st.ban.remove(&k); }
}
pub fn mem_str(m: &Mem) -> String { let r = m.rep; format!("{},{},{},{},{}", r.0, r.1, r.2, r.3, r.4) }
fn record(st: &mut St) {
    st.nsol += 1;
    let cf = st.cf;
    let mut centres = 0u16; for m in &st.ms { centres |= m.centres; }
    let t: Vec<String> = (0..cf.holes.len()).filter(|&i| centres >> i & 1 == 0).map(|i| cf.holes[i].to_string()).collect();
    let mut a = full_mask(); for m in &st.ms { a = and(&a, &m.nmask); }
    let res: Vec<usize> = (0..MD as usize).filter(|&r| a[r / 64] >> (r % 64) & 1 == 1).collect();
    // touching set: points of a range (c>=1) in no member's open interval
    let mut touch = vec![];
    for i in 0..cf.holes.len() {
        let lo = qi(0).sub(cf.el[i]); let hi = cf.er[i]; if lo == hi { continue; }
        let mut pts = vec![lo, hi]; for m in &st.ms { for v in &m.iv { if v.0 == i { for p in [v.1, v.2] { if lo.le(p) && p.le(hi) { pts.push(p); } } } } }
        pts.sort_by(|a, b| a.c(*b)); pts.dedup();
        for p in pts { if !st.ms.iter().any(|m| m.iv.iter().any(|v| v.0 == i && v.1.lt(p) && p.lt(v.2))) { touch.push(format!("{}@{}/{}", cf.holes[i], p.n, p.d)); } }
    }
    let list = |m: u32| (0..=cf.k).filter(|&c| m >> c & 1 == 1).map(|c| c.to_string()).collect::<Vec<_>>().join(",");
    let mut ms: Vec<&Mem> = st.ms.iter().collect(); ms.sort_by_key(|m| m.key);
    let line = format!("{}|P={}|H={}|B={}|T={}|size={}|nres={}:{}|touch={}", cf.k, list(cf.pm), list(cf.hm), ms.iter().map(|m| mem_str(m)).collect::<Vec<_>>().join(";"), t.join(","), st.base + st.ms.len(), res.len(), res.iter().take(6).map(|r| r.to_string()).collect::<Vec<_>>().join(","), touch.join(" "));
    writeln!(st.out, "{}", line).unwrap();
}
pub fn all_cfgs(k: i64, ks: usize) -> Vec<(u32, u32)> {
    assert!(k <= 9, "residue modulus 2520 handles k<=9");
    let mut v = vec![];
    for pm in 0u32..(1 << (k + 1)) { for hh in 0u32..(1 << (k - 1)) { let hm = hh << 1;
        if (pm.count_ones() + hm.count_ones()) as usize > ks - 1 { continue; }
        if !Cfg::new(k, pm, hm).segments_ok() { continue; }
        v.push((pm, hm)); } }
    v
}
fn envu(k: &str, d: u64) -> u64 { std::env::var(k).ok().map(|v| v.parse().unwrap()).unwrap_or(d) }
fn parse_set(s: &str) -> u32 { s.split(',').filter(|x| !x.is_empty()).fold(0, |m, x| m | 1 << x.parse::<u32>().unwrap()) }
// solve k ks outprefix   env: NOCRT, NODECAP, CANDCAP, STRONG, ONLYP, ONLYH, TCAP
fn solve(a: &[String]) {
    let k: i64 = a[2].parse().unwrap(); let ks: usize = a[3].parse().unwrap(); let pre = &a[4];
    let opt = Opt { crt: std::env::var_os("NOCRT").is_none(), nodecap: envu("NODECAP", 1_000_000), candcap: envu("CANDCAP", 3_000_000), strong: std::env::var_os("STRONG").is_some() };
    let tcap = envu("TCAP", 7200);
    let mut cfgs = all_cfgs(k, ks);
    if let Ok(p) = std::env::var("ONLYP") { let pm = parse_set(&p); let hm = parse_set(&std::env::var("ONLYH").unwrap_or_default()); cfgs.retain(|c| c.0 == pm && c.1 == hm); }
    // resume: configs recorded in .ckpt are done; solutions of unrecorded configs are dropped from .sols
    let ckpath = format!("{}.ckpt", pre); let spath = format!("{}.sols", pre); let part = format!("{}.part", pre);
    let mut done = HashSet::new(); let mut slen = 0u64;
    let mut totn = 0u64; let mut tots = 0u64; let mut unres = vec![];
    if let Ok(t) = std::fs::read_to_string(&ckpath) { for l in t.lines() { let f: Vec<&str> = l.split(' ').collect(); if f.len() != 8 || f[7] != "." { continue; } let ci: usize = f[0].parse().unwrap(); done.insert(ci); totn += f[3].parse::<u64>().unwrap(); tots += f[4].parse::<u64>().unwrap(); if f[5] != "ok" { unres.push(ci); } slen = f[6].parse().unwrap(); } }
    let sf = std::fs::OpenOptions::new().create(true).write(true).open(&spath).unwrap(); sf.set_len(slen).unwrap(); drop(sf);
    let mut sf = std::fs::OpenOptions::new().append(true).open(&spath).unwrap();
    let mut ck = std::fs::OpenOptions::new().create(true).append(true).open(&ckpath).unwrap();
    println!("solve k={} ks={} configs={} resumed={} crt={} nodecap={} strong={}", k, ks, cfgs.len(), done.len(), opt.crt, opt.nodecap, opt.strong);
    let t0 = std::time::Instant::now(); let mut last = t0; let mut stopped = false; let mut maxc = 0; let mut ran = 0usize;
    for (ci, &(pm, hm)) in cfgs.iter().enumerate() {
        if done.contains(&ci) { continue; }
        if t0.elapsed().as_secs() > tcap { stopped = true; break; }
        if last.elapsed().as_secs() >= 20 { last = std::time::Instant::now(); println!("PROGRESS {}/{} {}s eta~{}s nodes={} sols={} unres={}", ci, cfgs.len(), t0.elapsed().as_secs(), t0.elapsed().as_secs() as usize * (cfgs.len() - ci) / (ran + 1), totn, tots, unres.len()); std::io::stdout().flush().unwrap(); }
        let cf = Cfg::new(k, pm, hm); let base = (pm.count_ones() + hm.count_ones()) as usize;
        let mut w = std::io::BufWriter::new(std::fs::File::create(&part).unwrap());
        let t1 = std::time::Instant::now();
        let (nodes, nsol, u, why, mc) = { let mut st = St { cf: &cf, opt: &opt, ks, base, ms: vec![], ban: HashSet::new(), nodes: 0, unres: false, why: "ok", nsol: 0, out: &mut w, dead_leaf_gap_min: None, maxcand: 0 }; dfs(&mut st); (st.nodes, st.nsol, st.unres, st.why, st.maxcand) };
        w.flush().unwrap(); drop(w);
        let data = std::fs::read(&part).unwrap(); sf.write_all(&data).unwrap(); slen += data.len() as u64;
        writeln!(ck, "{} {} {} {} {} {} {} .", ci, pm, hm, nodes, nsol, why, slen).unwrap();
        totn += nodes; tots += nsol; ran += 1; if mc > maxc { maxc = mc; }
        if u { unres.push(ci); println!("UNRESOLVED cfg {} pm={} hm={} nodes={} sols_so_far={} why={}", ci, pm, hm, nodes, nsol, why); }
        if t1.elapsed().as_secs() >= 20 { println!("slow cfg {} pm={} hm={} nodes={} sols={} secs={}", ci, pm, hm, nodes, nsol, t1.elapsed().as_secs()); }
    }
    let _ = std::fs::remove_file(&part);
    println!("SUMMARY k={} ks={} configs={} nodes={} sols={} unresolved={} {:?} stopped_by_tcap={} max_cand_generated_at_node={} secs={}", k, ks, cfgs.len(), totn, tots, unres.len(), &unres[..unres.len().min(100)], stopped, maxc, t0.elapsed().as_secs());
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() { "solve" => solve(&a), "stats" => inst::stats(&a), "has" => inst::has(&a), "hd6" => inst::hd(&a), "pool" => inst::pool(&a), "inst" => inst::inst(&a), "ctl" => inst::ctl(&a), "e3" => inst::e3(&a), _ => panic!("mode") }
}
