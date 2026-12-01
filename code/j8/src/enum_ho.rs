// HO independent check of P={1,3,5,7}; written from BRIEF.md only. Exact i128 rationals, overflow-checked.
use std::collections::{HashMap, HashSet, BTreeSet};
use std::io::Write;
use std::time::Instant;

fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Q { n: i128, d: i128 }
impl Q {
    fn new(n: i128, d: i128) -> Q { assert!(d != 0); let g = gcd(n, d); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
    fn int(n: i128) -> Q { Q { n, d: 1 } }
    fn add(self, o: Q) -> Q { Q::new(self.n.checked_mul(o.d).unwrap().checked_add(o.n.checked_mul(self.d).unwrap()).unwrap(), self.d.checked_mul(o.d).unwrap()) }
    fn neg(self) -> Q { Q { n: -self.n, d: self.d } }
    fn sub(self, o: Q) -> Q { self.add(o.neg()) }
    fn mul(self, o: Q) -> Q { Q::new(self.n.checked_mul(o.n).unwrap(), self.d.checked_mul(o.d).unwrap()) }
    fn div(self, o: Q) -> Q { Q::new(self.n.checked_mul(o.d).unwrap(), self.d.checked_mul(o.n).unwrap()) }
    fn floor(self) -> i128 { self.n.div_euclid(self.d) }
    fn ceil(self) -> i128 { -((-self.n).div_euclid(self.d)) }
    fn zero(self) -> bool { self.n == 0 }
    fn s(self) -> String { if self.d == 1 { format!("{}", self.n) } else { format!("{}/{}", self.n, self.d) } }
}
impl PartialOrd for Q { fn partial_cmp(&self, o: &Q) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
impl Ord for Q { fn cmp(&self, o: &Q) -> std::cmp::Ordering { self.n.checked_mul(o.d).unwrap().cmp(&o.n.checked_mul(self.d).unwrap()) } }
fn qmin(a: Q, b: Q) -> Q { if a <= b { a } else { b } }
fn qmax(a: Q, b: Q) -> Q { if a >= b { a } else { b } }

type Res = [u64; 40]; // N mod 2520
#[derive(Clone, Debug)]
struct Ty { step: Q, b: Q, d: Q, class: u16, r: [i64; 9], res: Res, data: (i64, i64, i64, i64, i64) }
type Key = (Q, Q, Q, u16);
impl Ty {
    fn key(&self) -> Key { (self.step, self.b, self.d, self.class) }
    fn iv(&self, x: usize) -> (Q, Q) { let r = self.r[x] as i128; (Q::int(r - 1).mul(self.step), Q::int(r + 1).mul(self.step)) }
    fn has(&self, x: usize) -> bool { self.class >> x & 1 == 1 }
    fn poly(&self) -> String { format!("{},{},{}@{}", Q::int(1).div(self.step).s(), self.b.s(), self.d.s(), self.class) }
}
// algebra only (no meeting test): class, residues, integrality, polynomial
fn raw(holes: &[usize], c: i64, cp: i64, n: i64, rho: i64, rhop: i64) -> Option<Ty> {
    let dd = cp - c; assert!(dd != 0 && n != 0 && (n > 0) == (dd > 0));
    let step = Q::new(dd as i128, n as i128);
    let mut class = 0u16; let mut r = [0i64; 9];
    for &x in holes {
        let x = x as i64;
        if (n * (x - c)) % dd != 0 { continue; }
        let e = n * (x - c) / dd;
        if ((x - c) * (rho - rhop)) % dd != 0 { return None; }
        class |= 1 << x;
        r[x as usize] = rho + e * (cp - x) - (x - c) * (rho - rhop) / dd;
    }
    let mut res = [0u64; 40]; let mut any = false;
    for nn in 0..2520i64 { if (n * (nn - cp) + rho - rhop).rem_euclid(dd.abs()) == 0 { res[(nn / 64) as usize] |= 1 << (nn % 64); any = true; } }
    if !any { return None; }
    let a = Q::new(n as i128, dd as i128);
    let beta = Q::new((rho - rhop - n * cp) as i128, dd as i128);
    let b = beta.sub(a.mul(Q::int(c as i128)));
    let d = beta.mul(Q::int(c as i128)).neg().sub(Q::int(rho as i128));
    Some(Ty { step, b, d, class, r, res, data: (c, cp, n, rho, rhop) })
}

#[derive(Clone)]
struct Cfg { k: usize, holes: Vec<usize>, lo: [Q; 9], hi: [Q; 9], strict0: bool, neg: u8 }
impl Cfg {
    fn new(k: usize, p: u16, h: u16) -> Cfg {
        let mut c = Cfg { k, holes: vec![], lo: [Q::int(0); 9], hi: [Q::int(0); 9], strict0: false, neg: 0 };
        for x in 0..=k {
            if p >> x & 1 == 1 { continue; }
            c.holes.push(x);
            let zl = if x >= 1 && h >> (x - 1) & 1 == 1 { 2 } else { 1 };
            let zr = if h >> x & 1 == 1 { 2 } else { 1 };
            if x >= 1 { c.lo[x] = Q::new(-(x as i128), zl); c.hi[x] = Q::new(x as i128, zr); }
        }
        c
    }
    fn meets(&self, t: &Ty, x: usize) -> bool {
        if !t.has(x) { return false; }
        if x == 0 { let a = t.r[0].abs(); return if self.strict0 { a == 0 } else { a <= 1 }; }
        let (l, u) = t.iv(x); l <= self.hi[x] && u >= self.lo[x]
    }
    fn nmeet(&self, t: &Ty) -> usize { self.holes.iter().filter(|&&x| self.meets(t, x)).count() }
    fn rbound(&self, x: usize, s: Q) -> i64 { // |rho| <= floor(x/s + 1)
        if x == 0 { 1 } else { Q::int(x as i128).div(s).add(Q::int(1)).floor() as i64 }
    }
    fn make(&self, c: usize, cp: usize, n: i64, rho: i64, rhop: i64) -> Option<Ty> {
        let t = raw(&self.holes, c as i64, cp as i64, n, rho, rhop)?;
        if self.meets(&t, c) && self.meets(&t, cp) { Some(t) } else { None }
    }
}
type Unc = Vec<Vec<(Q, Q)>>; // indexed by hole value, open pieces of positive length
fn subtract(u: &Unc, t: &Ty) -> Unc {
    let mut out = u.clone();
    for x in 1..u.len() {
        if u[x].is_empty() || !t.has(x) { continue; }
        let (l, h) = t.iv(x); let mut v = Vec::new();
        for &(a, b) in &u[x] {
            if h <= a || l >= b { v.push((a, b)); continue; }
            if a < l { v.push((a, l)); }
            if h < b { v.push((h, b)); }
        }
        out[x] = v;
    }
    out
}
fn lens(u: &Unc) -> Vec<Q> { u.iter().map(|v| v.iter().fold(Q::int(0), |m, &(a, b)| m.add(b.sub(a)))).collect() }
fn total(l: &[Q]) -> Q { l.iter().fold(Q::int(0), |m, &a| m.add(a)) }
fn cap(l: &[Q], s: Q) -> Q { let two = s.add(s); l.iter().fold(Q::int(0), |m, &a| if a.zero() { m } else { m.add(qmin(two, a)) }) }
fn overlaps(u: &Unc, t: &Ty) -> bool {
    for x in 1..u.len() { if u[x].is_empty() || !t.has(x) { continue; } let (l, h) = t.iv(x); for &(a, b) in &u[x] { if qmax(a, l) < qmin(b, h) { return true; } } }
    false
}
fn full(cf: &Cfg) -> Unc { let mut u: Unc = vec![vec![]; cf.k + 1]; for &x in &cf.holes { if x >= 1 { u[x].push((cf.lo[x], cf.hi[x])); } } u }
// independent coverage check: test every elementary cell between consecutive endpoints by its midpoint
fn is_cover(cf: &Cfg, set: &[Ty]) -> bool {
    for &x in &cf.holes {
        if x == 0 { continue; }
        let mut pts = vec![cf.lo[x], cf.hi[x]];
        for t in set { if t.has(x) { let (l, h) = t.iv(x); for p in [l, h] { if p > cf.lo[x] && p < cf.hi[x] { pts.push(p); } } } }
        pts.sort(); pts.dedup();
        for w in pts.windows(2) {
            let m = w[0].add(w[1]).div(Q::int(2));
            if !set.iter().any(|t| t.has(x) && { let (l, h) = t.iv(x); l <= m && m <= h }) { return false; }
        }
    }
    true
}
struct Search {
    cf: Cfg, slots: usize, nodes: u64, node_cap: u64, capped: bool, lib: HashMap<Q, std::rc::Rc<Vec<Ty>>>, steps: Vec<Q>,
    out: Vec<Vec<Ty>>, minstep: Q, last_progress: Instant, start: Instant, top: (usize, usize), nonmin: u64, label: String,
}
const NMAX: i64 = 600;
impl Search {
    fn new(cf: Cfg, slots: usize, label: String) -> Search {
        let mut set = BTreeSet::new();
        for &a in &cf.holes { for &b in &cf.holes { if b > a { for n in 1..=NMAX { set.insert(Q::new((b - a) as i128, n as i128)); } } } }
        let steps: Vec<Q> = set.into_iter().rev().collect();
        Search { cf, slots, nodes: 0, node_cap: 5_000_000_000, capped: false, lib: HashMap::new(), steps, out: vec![], minstep: Q::int(99), last_progress: Instant::now(), start: Instant::now(), top: (0, 0), nonmin: 0, label }
    }
    fn new_light(cf: Cfg, slots: usize, label: String) -> Search { Search::new(cf, slots, label) }
    fn library(&mut self, s: Q) -> std::rc::Rc<Vec<Ty>> {
        if let Some(v) = self.lib.get(&s) { return v.clone(); }
        assert!(self.lib.len() < 400, "library grew past 400 steps");
        let mut seen = HashSet::new(); let mut v = Vec::new();
        let hs = self.cf.holes.clone();
        for &c in &hs { for &cp in &hs {
            if cp <= c { continue; }
            let nq = Q::int((cp - c) as i128).div(s); if nq.d != 1 { continue; }
            let n = nq.n as i64;
            let (m, mp) = (self.cf.rbound(c, s), self.cf.rbound(cp, s));
            assert!((2 * m + 1) * (2 * mp + 1) < 2_000_000, "library step too small");
            for rho in -m..=m { for rhop in -mp..=mp { if let Some(t) = self.cf.make(c, cp, n, rho, rhop) { if seen.insert(t.key()) { v.push(t); } } } }
        } }
        v.sort_by_key(|t| (t.b, t.d, t.class));
        let rc = std::rc::Rc::new(v); self.lib.insert(s, rc.clone()); rc
    }
    fn later(prev: Option<&Ty>, t: &Ty) -> bool {
        match prev { None => true, Some(p) => t.step < p.step || (t.step == p.step && (t.b, t.d, t.class) > (p.b, p.d, p.class)) }
    }
    fn record(&mut self, set: &[Ty]) {
        assert!(is_cover(&self.cf, set), "recorded set fails independent coverage check");
        for i in 0..set.len() {
            let mut w = set.to_vec(); w.remove(i);
            if is_cover(&self.cf, &w) { self.nonmin += 1; return; }
        }
        self.out.push(set.to_vec());
    }
    fn capok(&self, r: usize, c: Q, m: Q) -> bool {
        let lhs = Q::int(r as i128).mul(c);
        if self.cf.neg == 1 || (self.cf.neg == 2 && r > 1) { lhs.div(Q::int(2)) >= m } else { lhs >= m }
    }
    // all types of step in range whose interval contains every uncovered piece
    fn last_slot(&self, u: &Unc, prev: Option<&Ty>) -> Vec<Ty> {
        let occ: Vec<usize> = (1..u.len()).filter(|&x| !u[x].is_empty()).collect();
        assert!(!occ.is_empty());
        let hull: Vec<(Q, Q)> = occ.iter().map(|&x| (u[x][0].0, u[x][u[x].len() - 1].1)).collect();
        let len = hull.iter().fold(Q::int(0), |m, &(a, b)| qmax(m, b.sub(a)));
        let smin = len.div(Q::int(2));
        let ux = occ[0];
        let others: Vec<usize> = if occ.len() >= 2 { vec![occ[1]] } else { self.cf.holes.iter().cloned().filter(|&x| x != ux).collect() };
        let mut seen = HashSet::new(); let mut res = Vec::new();
        for &v in &others {
            let (c, cp) = if ux < v { (ux, v) } else { (v, ux) };
            let dd = (cp - c) as i128;
            let nmax = Q::int(dd).div(smin).floor() as i64;
            assert!(nmax < 100_000, "last slot n too large");
            for n in 1..=nmax {
                let s = Q::new(dd, n as i128);
                if let Some(p) = prev { if s > p.step { continue; } }
                // admissible residues at ux: interval contains hull
                let a = hull[0].1.div(s).sub(Q::int(1)).ceil() as i64;
                let b = hull[0].0.div(s).add(Q::int(1)).floor() as i64;
                if a > b { continue; }
                let (vlo, vhi) = if occ.len() >= 2 {
                    (hull[1].1.div(s).sub(Q::int(1)).ceil() as i64, hull[1].0.div(s).add(Q::int(1)).floor() as i64)
                } else { let m = self.cf.rbound(v, s); (-m, m) };
                for ru in a..=b { for rv in vlo..=vhi {
                    let (rho, rhop) = if ux < v { (ru, rv) } else { (rv, ru) };
                    if let Some(t) = self.cf.make(c, cp, n, rho, rhop) {
                        if !Search::later(prev, &t) { continue; }
                        let ok = occ.iter().zip(&hull).all(|(&x, &(l, h))| t.has(x) && { let (il, ih) = t.iv(x); il <= l && h <= ih });
                        if ok && seen.insert(t.key()) { res.push(t); }
                    }
                } }
            }
        }
        res
    }
    fn dfs(&mut self, set: &mut Vec<Ty>, u: &Unc) {
        self.nodes += 1;
        if self.nodes > self.node_cap { self.capped = true; return; }
        let l = lens(u); let m = total(&l);
        if m.zero() { let s = set.clone(); self.record(&s); return; }
        let r = self.slots - set.len();
        if r == 0 { return; }
        if self.nodes % 4096 == 0 && self.last_progress.elapsed().as_secs() >= 30 {
            self.last_progress = Instant::now();
            let el = self.start.elapsed().as_secs_f64();
            let frac = self.top.0.max(1) as f64 / self.top.1.max(1) as f64;
            eprintln!("progress {} nodes={} rate={:.0}/s top={}/{} covers={} eta~{:.0}s(rough)", self.label, self.nodes, self.nodes as f64 / el, self.top.0, self.top.1, self.out.len(), el / frac - el);
        }
        let prev = set.last().cloned();
        if r == 1 {
            for t in self.last_slot(u, prev.as_ref()) {
                if !self.capok(1, cap(&l, t.step), m) { continue; }
                set.push(t); let nu = subtract(u, set.last().unwrap()); assert!(total(&lens(&nu)).zero());
                self.dfs(set, &nu); set.pop();
            }
            return;
        }
        let mut i = 0;
        loop {
            assert!(i < self.steps.len(), "ran past NMAX steps");
            let s = self.steps[i]; i += 1;
            if let Some(p) = &prev { if s > p.step { continue; } }
            if !self.capok(r, cap(&l, s), m) { break; } // cap is monotone in s
            let lib = self.library(s);
            for t in lib.iter() {
                if !Search::later(prev.as_ref(), t) || !overlaps(u, t) { continue; }
                if s < self.minstep { self.minstep = s; }
                let nu = subtract(u, t); set.push(t.clone()); self.dfs(set, &nu); set.pop();
                if self.capped { return; }
            }
        }
    }
    // top level with per-depth-0-candidate checkpoint
    fn run(&mut self, ck: Option<&str>) {
        let u = full(&self.cf);
        let l = lens(&u); let m = total(&l);
        if ck.is_none() || m.zero() || self.slots < 2 { let mut s = vec![]; self.dfs(&mut s, &u); return; }
        let mut tops = Vec::new();
        let steps = self.steps.clone();
        for s in steps { if !self.capok(self.slots, cap(&l, s), m) { break; } for t in self.library(s).iter() { if overlaps(&u, t) { tops.push(t.clone()); } } }
        let path = ck.unwrap(); let mut f = std::fs::File::create(path).unwrap();
        self.nodes += 1; self.top.1 = tops.len();
        for (i, t) in tops.iter().enumerate() {
            self.top.0 = i; let before = self.out.len();
            let nu = subtract(&u, t); let mut set = vec![t.clone()]; self.dfs(&mut set, &nu);
            for c in &self.out[before..] { writeln!(f, "REC {}", c.iter().map(|t| format!("{:?}", t.data)).collect::<Vec<_>>().join(";")).unwrap(); }
            writeln!(f, "DONE {} of {} nodes={} capped={}", i + 1, tops.len(), self.nodes, self.capped).unwrap();
            if self.capped { return; }
        }
    }
}
fn joint(set: &[Ty]) -> u32 { let mut r = [!0u64; 40]; r[39] = (1u64 << (2520 - 39 * 64)) - 1; for t in set { for i in 0..40 { r[i] &= t.res[i]; } } r.iter().map(|w| w.count_ones()).sum() }
fn tset(cf: &Cfg, set: &[Ty]) -> Vec<usize> { cf.holes.iter().cloned().filter(|&x| !set.iter().any(|t| t.has(x) && t.r[x] == 0)).collect() }
fn bits(m: u16) -> String { (0..16).filter(|i| m >> i & 1 == 1).map(|i| i.to_string()).collect::<Vec<_>>().join(",") }
fn line(cf: &Cfg, p: u16, h: u16, set: &[Ty]) -> String {
    format!("P={}|H={}|size={}|joint={}|T={}|{}|{}", bits(p), bits(h), p.count_ones() as usize + h.count_ones() as usize + set.len(), joint(set),
        tset(cf, set).iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","),
        set.iter().map(|t| t.poly()).collect::<Vec<_>>().join(";"),
        set.iter().map(|t| format!("{:?}", t.data)).collect::<Vec<_>>().join(";"))
}
fn collisions(v: &[Vec<Ty>]) -> usize { // same Q, different class, among types occurring in covers
    let mut m: HashMap<(Q, Q, Q), HashSet<u16>> = HashMap::new();
    for s in v { for t in s { m.entry((t.step, t.b, t.d)).or_default().insert(t.class); } }
    m.values().filter(|s| s.len() > 1).count()
}
fn diagnostics() {
    let hs = [0usize, 2, 4, 6, 8];
    for (name, d, want, cls) in [("A", (2, 8, 1, 0, -1), (6, -9, 14), vec![2, 8]), ("B", (0, 4, 1, -9, 0), (4, -13, 36), vec![0, 4, 8]), ("C1", (0, 6, 1, -1, 0), (6, -7, 6), vec![0, 6])] {
        let t = raw(&hs, d.0, d.1, d.2, d.3, d.4).unwrap();
        let (den, b, c) = want;
        assert_eq!(Q::int(1).div(t.step), Q::new(1, den)); assert_eq!(t.b, Q::new(b, den)); assert_eq!(t.d, Q::new(c, den));
        let m: u16 = cls.iter().map(|&x| 1u16 << x).sum(); assert_eq!(t.class, m, "class {}", name);
        for &x in &hs { if t.has(x) { let q = Q::new(1, den).mul(Q::int((x * x) as i128)).add(t.b.mul(Q::int(x as i128))).add(t.d); assert_eq!(q, Q::int(-t.r[x] as i128)); } }
        if name == "B" { assert_eq!(t.r[8], 1); }
        println!("diagnostic {} OK: Q = {} r={:?}", name, t.poly(), t.r);
    }
}
type PK = (Q, Q, Q, u16); // (a, b, d, classmask)
type Fam = (u32, u32, Vec<PK>);
fn mask_of(s: &str) -> u32 { s.split(',').filter(|x| !x.is_empty()).map(|x| 1u32 << x.parse::<u32>().unwrap()).sum() }
fn qparse(s: &str) -> Q { let mut it = s.split('/'); let n: i128 = it.next().unwrap().parse().unwrap(); Q::new(n, it.next().map(|d| d.parse().unwrap()).unwrap_or(1)) }
struct Rec { fam: Fam, size: usize, t: String, joint: Option<bool> }
fn read_mine(path: &str) -> Vec<Rec> {
    std::fs::read_to_string(path).unwrap().lines().map(|l| { let f: Vec<&str> = l.split('|').collect();
        let mut v: Vec<PK> = f[5].split(';').filter(|x| !x.is_empty()).map(|x| { let (q, m) = x.split_once('@').unwrap(); let c: Vec<Q> = q.split(',').map(qparse).collect(); (c[0], c[1], c[2], m.parse().unwrap()) }).collect(); v.sort();
        Rec { fam: (mask_of(&f[0][2..]), mask_of(&f[1][2..]), v), size: f[2][5..].parse().unwrap(), t: f[4][2..].to_string(), joint: Some(&f[3][6..] != "0") } }).collect()
}
// HI format: 8|P=..|H=..|B=c,c',n,rho,rho';...|T=..|size=..|...
fn read_hi(path: &str) -> Vec<Rec> {
    std::fs::read_to_string(path).unwrap().lines().map(|l| { let f: Vec<&str> = l.split('|').collect();
        let k: usize = f[0].parse().unwrap(); let p = mask_of(&f[1][2..]); let holes: Vec<usize> = (0..=k).filter(|x| p >> x & 1 == 0).collect();
        let mut v: Vec<PK> = f[3][2..].split(';').filter(|x| !x.is_empty()).map(|x| { let c: Vec<i64> = x.split(',').map(|y| y.parse().unwrap()).collect(); let t = raw(&holes, c[0], c[1], c[2], c[3], c[4]).expect("old entry invalid in my algebra"); (Q::int(1).div(t.step), t.b, t.d, t.class) }).collect(); v.sort();
        Rec { fam: (p, mask_of(&f[2][2..]), v), size: f[5][5..].parse().unwrap(), t: f[4][2..].to_string(), joint: None } }).collect()
}
// HJ format: Pmask|Hmask|step:x=r,..;..|size|T|...
fn read_hj(path: &str) -> Vec<Rec> {
    std::fs::read_to_string(path).unwrap().lines().map(|l| { let f: Vec<&str> = l.split('|').collect();
        let g: Vec<&str> = f[2].split('\t').collect();
        let mut v: Vec<PK> = g[0].split(';').filter(|x| !x.is_empty()).map(|x| { let (st, rs) = x.split_once(':').unwrap(); let a = Q::int(1).div(qparse(st));
            let pts: Vec<(i128, i128)> = rs.split(',').map(|y| { let (h, r) = y.split_once('=').unwrap(); (h.parse().unwrap(), r.parse().unwrap()) }).collect();
            let val = |h: i128, r: i128| Q::int(-r).sub(a.mul(Q::int(h * h)));
            let (x0, r0) = pts[0]; let (x1, r1) = pts[1];
            let b = val(x1, r1).sub(val(x0, r0)).div(Q::int(x1 - x0)); let d = val(x0, r0).sub(b.mul(Q::int(x0)));
            for &(h, r) in &pts { assert_eq!(a.mul(Q::int(h * h)).add(b.mul(Q::int(h))).add(d), Q::int(-r)); }
            (a, b, d, pts.iter().map(|&(h, _)| 1u16 << h).sum()) }).collect(); v.sort();
        Rec { fam: (f[0].parse().unwrap(), f[1].parse().unwrap(), v), size: g[1].parse().unwrap(), t: g[2].to_string(), joint: None } }).collect()
}
fn compare(name: &str, mine: Vec<&Rec>, theirs: Vec<&Rec>) {
    for with_class in [true, false] {
        let key = |r: &Rec| -> (Fam, usize, String) { let mut f = r.fam.clone(); if !with_class { for x in f.2.iter_mut() { x.3 = 0; } f.2.sort(); } (f, r.size, r.t.clone()) };
        let a: HashSet<_> = mine.iter().map(|r| key(r)).collect(); let b: HashSet<_> = theirs.iter().map(|r| key(r)).collect();
        let (om, ot) = (a.difference(&b).count(), b.difference(&a).count());
        println!("CMP {} [{}] mine={} (distinct {}) theirs={} (distinct {}) only_mine={} only_theirs={}", name, if with_class { "poly+class, size, T" } else { "poly only, size, T" }, mine.len(), a.len(), theirs.len(), b.len(), om, ot);
        for x in a.difference(&b).take(3) { println!("   only_mine {:?}", x); }
        for x in b.difference(&a).take(3) { println!("   only_theirs {:?}", x); }
    }
}
fn run_cmp(out: &str, nb: &str) {
    let base = read_mine(&format!("{}/p1357_base.txt", out)); let strict = read_mine(&format!("{}/p1357_strict0.txt", out));
    let hj = |n: &str| read_hj(&format!("{}/hj_out/{}.txt", nb, n));
    let sa = read_hi(&format!("{}/hi_out/SigmaA.txt", nb)); let sb = read_hi(&format!("{}/hi_out/SigmaB.txt", nb));
    let (k88c, k87, k87c, k66, k88p) = (hj("k88c"), hj("k87"), hj("k87c"), hj("k66"), hj("k88p"));
    let here = |r: &&Rec| r.fam.0 == 170 && r.fam.1 == 0;
    compare("P1357 T-empty joint vs SigmaA", base.iter().filter(|r| r.joint == Some(true) && r.t.is_empty()).collect(), sa.iter().filter(here).collect());
    compare("P1357 all joint vs k88c", base.iter().filter(|r| r.joint == Some(true)).collect(), k88c.iter().filter(here).collect());
    compare("P1357 size7 joint vs SigmaB(a)", base.iter().filter(|r| r.joint == Some(true) && r.size == 7).collect(), sb.iter().filter(here).collect());
    compare("P1357 size7 nojoint vs k87 lines", base.iter().filter(|r| r.size == 7).collect(), k87.iter().filter(here).collect());
    compare("P1357 T-empty joint vs k88p lines", base.iter().filter(|r| r.joint == Some(true) && r.t.is_empty()).collect(), k88p.iter().filter(here).collect());
    let a87 = read_mine(&format!("{}/all_k8_s7.txt", out)); let a66 = read_mine(&format!("{}/all_k6_s6.txt", out)); let a86 = read_mine(&format!("{}/all_k8_s6.txt", out));
    compare("all k8 s7 nojoint vs k87", a87.iter().collect(), k87.iter().collect());
    compare("all k8 s7 joint vs k87c", a87.iter().filter(|r| r.joint == Some(true)).collect(), k87c.iter().collect());
    let bprime0 = |r: &&Rec| r.fam.2.is_empty();
    for r in a66.iter().filter(bprime0) { println!("k66 b'=0 extra: Pmask={} Hmask={} T={}", r.fam.0, r.fam.1, r.t); }
    compare("all k6 s6 (without b'=0) vs k66", a66.iter().filter(|r| !bprime0(r)).collect(), k66.iter().collect());
    let te = a66.iter().filter(|r| !bprime0(r) && r.t.is_empty()).count();
    println!("k66 split without b'=0: T nonempty {} / T empty {}", a66.len() - a66.iter().filter(bprime0).count() - te, te);
    println!("k86 covers: {}", a86.len());
    let full: HashSet<(Fam, bool)> = base.iter().map(|r| (r.fam.clone(), r.joint.unwrap())).collect();
    println!("strict0 subset of base: {} of {} contained", strict.iter().filter(|r| full.contains(&(r.fam.clone(), r.joint.unwrap()))).count(), strict.len());
    for n in ["negall", "negnonlast"] { let v = read_mine(&format!("{}/p1357_{}.txt", out, n)); println!("{}: {} of {} inside base; lost {}", n, v.iter().filter(|r| full.contains(&(r.fam.clone(), r.joint.unwrap()))).count(), v.len(), base.len() - v.len()); }
    // equal-Q / different-class collisions inside the P1357 covers
    let mut m: std::collections::BTreeMap<(Q, Q, Q), BTreeSet<u16>> = Default::default(); let mut mj = m.clone();
    for r in &base { for k in &r.fam.2 { m.entry((k.0, k.1, k.2)).or_default().insert(k.3); if r.joint == Some(true) { mj.entry((k.0, k.1, k.2)).or_default().insert(k.3); } } }
    for (q, c) in m.iter().filter(|(_, c)| c.len() > 1) { println!("collision a={} b={} d={} classmasks={:?} among_joint={:?}", q.0.s(), q.1.s(), q.2.s(), c, mj.get(q)); }
    let both = base.iter().filter(|r| { let mut s = HashSet::new(); r.fam.2.iter().any(|k| !s.insert((k.0, k.1, k.2))) }).count();
    println!("covers containing the same Q twice: {}", both);
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dir = a[2].clone();
    if a[1] == "cmp" { run_cmp(&dir, &a[3]); return; }
    diagnostics();
    if a[1] == "main" {
        let p: u16 = (1 << 1) | (1 << 3) | (1 << 5) | (1 << 7);
        for (name, strict, neg) in [("base", false, 0u8), ("strict0", true, 0), ("negall", false, 1), ("negnonlast", false, 2)] {
            let mut cf = Cfg::new(8, p, 0); cf.strict0 = strict; cf.neg = neg;
            let mut s = Search::new(cf.clone(), 4, name.into());
            s.run(Some(&format!("{}/ck_{}.txt", dir, name)));
            let mut f = std::fs::File::create(format!("{}/p1357_{}.txt", dir, name)).unwrap();
            let mut seen = HashSet::new();
            for c in &s.out { let mut k: Vec<Key> = c.iter().map(|t| t.key()).collect(); k.sort(); assert!(seen.insert(k), "duplicate set"); writeln!(f, "{}", line(&cf, p, 0, c)).unwrap(); }
            let cnt = |j: bool, sz: usize| s.out.iter().filter(|c| (!j || joint(c) > 0) && c.len() + 4 == sz).count();
            let sizes: Vec<String> = (4..=8).map(|z| format!("size{}: all={} joint={}", z, cnt(false, z), cnt(true, z))).collect();
            let tn = s.out.iter().filter(|c| tset(&cf, c).is_empty()).count();
            let tj: Vec<&Vec<Ty>> = s.out.iter().filter(|c| joint(c) > 0 && tset(&cf, c).is_empty()).collect();
            println!("{} status={} nodes={} minstep_nonlast={} nonminimal_rejected={} Qcollisions={} secs={:.1}", name, if s.capped { "UNRESOLVED(cap)" } else { "RESOLVED" }, s.nodes, s.minstep.s(), s.nonmin, collisions(&s.out), s.start.elapsed().as_secs_f64());
            println!("{} covers all={} joint={} | {} | Tempty all={} joint={}", name, s.out.len(), s.out.iter().filter(|c| joint(c) > 0).count(), sizes.join(" ; "), tn, tj.len());
            if name == "base" {
                let mut ok = 0; let mut dels = 0;
                for fam in &tj { for i in 0..fam.len() { let mut w = (*fam).clone(); w.remove(i); dels += 1; if !is_cover(&cf, &w) { ok += 1; } } }
                let sizes: Vec<usize> = tj.iter().map(|c| c.len()).collect();
                println!("deletion control: {}/{} deletions leave a non-cover; family type counts all 4: {}", ok, dels, sizes.iter().all(|&z| z == 4));
            }
        }
    } else {
        let k: usize = a[3].parse().unwrap(); let slots: usize = a[4].parse().unwrap();
        let mut f = std::fs::File::create(format!("{}/all_k{}_s{}.txt", dir, k, slots)).unwrap();
        let (mut ncfg, mut nodes, mut nall, mut nj, mut capped, mut coll) = (0u64, 0u64, 0u64, 0u64, 0u64, 0usize);
        let mut bys: HashMap<(usize, usize, bool), u64> = HashMap::new();
        let mut minstep = Q::int(99); let start = Instant::now(); let mut lp = Instant::now();
        for p in 0u32..(1 << (k + 1)) {
            for hh in 0u32..(1 << (k - 1)) {
                let (p, h) = (p as u16, (hh << 1) as u16);
                let used = (p.count_ones() + h.count_ones()) as usize;
                if used > slots { continue; }
                if !(0..k).all(|c| p >> c & 1 == 1 || p >> (c + 1) & 1 == 1 || h >> c & 1 == 1) { continue; }
                ncfg += 1;
                let cf = Cfg::new(k, p, h);
                let mut s = Search::new_light(cf.clone(), slots - used, format!("P={} H={}", bits(p), bits(h)));
                s.run(None);
                nodes += s.nodes; if s.capped { capped += 1; } if s.minstep < minstep { minstep = s.minstep; }
                coll += collisions(&s.out);
                for c in &s.out { nall += 1; let j = joint(c) > 0; if j { nj += 1; } *bys.entry((used + c.len(), c.len(), j)).or_default() += 1; writeln!(f, "{}", line(&cf, p, h, c)).unwrap(); }
                if lp.elapsed().as_secs() >= 30 { lp = Instant::now(); eprintln!("progress configs={} p={}/{} nodes={} covers={} {:.0}s", ncfg, p, 1 << (k + 1), nodes, nall, start.elapsed().as_secs_f64()); f.flush().unwrap(); }
            }
        }
        let mut v: Vec<_> = bys.into_iter().collect(); v.sort();
        println!("all k={} slots={} configs={} nodes={} status={} covers_all={} covers_joint={} Qcollisions={} minstep={} secs={:.1}", k, slots, ncfg, nodes, if capped == 0 { "RESOLVED" } else { "UNRESOLVED" }, nall, nj, coll, minstep.s(), start.elapsed().as_secs_f64());
        println!("by (size, ntypes, joint): {:?}", v);
    }
}
