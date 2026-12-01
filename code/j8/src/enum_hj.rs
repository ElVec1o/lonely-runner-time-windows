// independent re-enumeration of the NF limit model (reviewer's own code)
use std::collections::{BTreeSet, HashSet};
use std::io::{Write, BufRead};
fn g(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)] struct F(i128, i128);
fn f(n: i128, d: i128) -> F { let s = if d < 0 { -1 } else { 1 }; let x = g(n, d).max(1); F(s * n / x, s * d / x) }
fn fi(n: i128) -> F { F(n, 1) }
impl F {
 fn add(self, o: F) -> F { f(self.0 * o.1 + o.0 * self.1, self.1 * o.1) }
 fn neg(self) -> F { F(-self.0, self.1) }
 fn sub(self, o: F) -> F { self.add(o.neg()) }
 fn mul(self, o: F) -> F { f(self.0 * o.0, self.1 * o.1) }
 fn div(self, o: F) -> F { f(self.0 * o.1, self.1 * o.0) }
 fn lt(self, o: F) -> bool { self.0 * o.1 < o.0 * self.1 }
 fn le(self, o: F) -> bool { self.0 * o.1 <= o.0 * self.1 }
 fn floor(self) -> i128 { self.0.div_euclid(self.1) }
 fn ceil(self) -> i128 { -(-self.0).div_euclid(self.1) }
}
fn mx(a: F, b: F) -> F { if a.lt(b) { b } else { a } }
fn mn(a: F, b: F) -> F { if a.lt(b) { a } else { b } }
const M: usize = 2520;
type Mask = [u64; 40];
struct Cfg { k: i64, p: u32, h: u32, holes: Vec<i64>, rg: Vec<(F, F)> }
fn cfg(k: i64, p: u32, h: u32) -> Cfg {
 let holes: Vec<i64> = (0..=k).filter(|c| p >> c & 1 == 0).collect();
 let rg = holes.iter().map(|&c| { let zl = if c >= 1 && h >> (c - 1) & 1 == 1 { 2 } else { 1 }; let zr = if h >> c & 1 == 1 { 2 } else { 1 }; (f(-c as i128, zl), f(c as i128, zr)) }).collect();
 Cfg { k, p, h, holes, rg }
}
#[derive(Clone)] struct Mem { s: F, x: i64, gam: F, res: Vec<(usize, i64)>, iv: Vec<(usize, F, F)>, mask: Mask }
impl Mem { fn key(&self) -> (F, Vec<(usize, i64)>) { (self.s, self.res.clone()) } }
// step s=|y-x|/na, residue r at hole x, r2 at hole y
fn make(c: &Cfg, x: i64, y: i64, na: i64, r: i64, r2: i64) -> Option<Mem> {
 let s = f((y - x).abs() as i128, na as i128);
 let t = fi((y - x) as i128).div(s); assert!(t.1 == 1);
 let gam = f((r2 - r) as i128, t.0).add(t.mul(s));
 let mut res = vec![]; let mut iv = vec![];
 for (i, &z) in c.holes.iter().enumerate() {
  let tz = fi((z - x) as i128).div(s); if tz.1 != 1 { continue; }
  let rz = fi(r as i128).add(tz.mul(gam)).sub(tz.mul(tz).mul(s)); if rz.1 != 1 { return None; }
  res.push((i, rz.0 as i64));
  let lo = fi(rz.0 - 1).mul(s); let hi = fi(rz.0 + 1).mul(s);
  if lo.le(c.rg[i].1) && c.rg[i].0.le(hi) { iv.push((i, lo, hi)); }
 }
 // j_x = (N-x-gam)/s integral
 let mut mask = [0u64; 40]; let mut any = false;
 assert!(s.0 <= 10 && 2520 % s.0 == 0, "step numerator {}", s.0);
 for a in 0..M { let j = fi(a as i128 - x as i128).sub(gam).div(s); if j.1 == 1 { mask[a / 64] |= 1 << (a % 64); any = true; } }
 if !any { return None; }
 // periodicity check of the modulus
 for a in 0..16i128 { let j0 = fi(a - x as i128).sub(gam).div(s).1 == 1; let j1 = fi(a + 2520 - x as i128).sub(gam).div(s).1 == 1; assert!(j0 == j1); }
 Some(Mem { s, x, gam, res, iv, mask })
}
fn full() -> Mask { let mut m = [!0u64; 40]; m[39] = (1u64 << (M - 39 * 64)) - 1; m }
fn andm(a: &Mask, b: &Mask) -> Mask { let mut r = *a; for i in 0..40 { r[i] &= b[i]; } r }
fn nzm(a: &Mask) -> bool { a.iter().any(|&v| v != 0) }
// uncovered open pieces of range i
fn unc(c: &Cfg, ms: &[Mem], skip: usize, i: usize) -> Vec<(F, F)> {
 let (a, b) = c.rg[i]; if a == b { return vec![]; }
 let mut pieces = vec![(a, b)];
 for (k, m) in ms.iter().enumerate() { if k == skip { continue; } for t in &m.iv { if t.0 != i { continue; }
  let mut nw = Vec::with_capacity(pieces.len() + 1);
  for &(u, v) in &pieces { if t.2.le(u) || v.le(t.1) { nw.push((u, v)); continue; } if u.lt(t.1) { nw.push((u, t.1)); } if t.2.lt(v) { nw.push((t.2, v)); } }
  pieces = nw; } }
 pieces
}
fn minimal(c: &Cfg, ms: &[Mem]) -> bool { (0..ms.len()).all(|d| (0..c.holes.len()).any(|i| !unc(c, ms, d, i).is_empty())) }
struct S<'a> { c: &'a Cfg, slots: usize, ms: Vec<Mem>, ban: HashSet<(F, Vec<(usize, i64)>)>, found: HashSet<String>, lines: Vec<String>, nodes: u64, prune: bool, crt: bool }
fn sig(c: &Cfg, ms: &[Mem]) -> String {
 let mut v: Vec<String> = ms.iter().map(|m| format!("{}/{}:{}", m.s.0, m.s.1, m.res.iter().map(|&(i, r)| format!("{}={}", c.holes[i], r)).collect::<Vec<_>>().join(","))).collect();
 v.sort(); format!("{}|{}|{}", c.p, c.h, v.join(";"))
}
fn record(st: &mut S) {
 if !minimal(st.c, &st.ms) { return; }
 let s = sig(st.c, &st.ms); if !st.found.insert(s.clone()) { return; }
 let c = st.c;
 let t: Vec<String> = (0..c.holes.len()).filter(|&i| !st.ms.iter().any(|m| m.res.contains(&(i, 0)))).map(|i| c.holes[i].to_string()).collect();
 let mut a = full(); for m in &st.ms { a = andm(&a, &m.mask); }
 let nres = (0..M).filter(|&r| a[r / 64] >> (r % 64) & 1 == 1).count();
 let size = (c.p.count_ones() + c.h.count_ones()) as usize + st.ms.len();
 let data: Vec<String> = st.ms.iter().map(|m| format!("{},{},{},{},{}", m.s.0, m.s.1, m.x, m.res.iter().find(|q| c.holes[q.0] == m.x).unwrap().1, format!("{}/{}", m.gam.0, m.gam.1))).collect();
 st.lines.push(format!("{}\t{}\t{}\t{}\t{}\t{}", s, size, t.join(","), nres, data.join(";"), c.k));
}
fn dfs(st: &mut S) {
 st.nodes += 1; assert!(st.nodes < 200_000_000);
 let c = st.c;
 // hole of largest uncovered measure
 let mut best: Option<(F, usize, Vec<(F, F)>)> = None;
 for i in 0..c.holes.len() { let u = unc(c, &st.ms, usize::MAX, i); if u.is_empty() { continue; }
  let mut me = fi(0); for &(a, b) in &u { me = me.add(b.sub(a)); }
  if best.as_ref().map_or(true, |bb| bb.0.lt(me)) { best = Some((me, i, u)); } }
 let (me, xi, u) = match best { None => { record(st); return; } Some(b) => b };
 let rl = st.slots - st.ms.len(); if rl == 0 { return; }
 let need = me.div(fi(rl as i128)); let x = c.holes[xi];
 let mut seen = HashSet::new(); let mut cands = vec![];
 for (yi, &y) in c.holes.iter().enumerate() { if yi == xi { continue; }
  let dd = (y - x).abs() as i128;
  let nmax = fi(2 * dd).div(need).floor(); assert!(nmax < 100000);
  for na in 1..=nmax {
   let s = f(dd, na);
   // residues at x: interval must touch range
   let lo = c.rg[xi].0.div(s).sub(fi(1)).ceil(); let hi = c.rg[xi].1.div(s).add(fi(1)).floor();
   let mut good = vec![];
   for r in lo..=hi { let a = fi(r - 1).mul(s); let b = fi(r + 1).mul(s); let mut cov = fi(0); for &(p, q) in &u { let l = mx(a, p); let h = mn(b, q); if l.lt(h) { cov = cov.add(h.sub(l)); } } if need.le(cov) { good.push(r); } }
   if good.is_empty() { continue; }
   let lo2 = c.rg[yi].0.div(s).sub(fi(1)).ceil(); let hi2 = c.rg[yi].1.div(s).add(fi(1)).floor();
   for &r in &good { for r2 in lo2..=hi2 {
    if let Some(m) = make(c, x, y, na as i64, r as i64, r2 as i64) {
     let key = m.key(); if st.ban.contains(&key) || !seen.insert(key) { continue; }
     if st.crt { let mut a = m.mask; for o in &st.ms { a = andm(&a, &o.mask); } if !nzm(&a) { continue; } }
     if rl == 1 { st.ms.push(m); let done = (0..c.holes.len()).all(|i| unc(c, &st.ms, usize::MAX, i).is_empty()); let m = st.ms.pop().unwrap(); if !done { continue; } cands.push(m); continue; }
     let m = if st.prune { st.ms.push(m); let ok = minimal(c, &st.ms); let m = st.ms.pop().unwrap(); if !ok { continue; } m } else { m };
     cands.push(m);
    } } }
  } }
 let mut added = vec![];
 for m in cands { let key = m.key(); st.ms.push(m); dfs(st); st.ms.pop(); st.ban.insert(key.clone()); added.push(key); }
 for k in added { st.ban.remove(&k); }
}
fn cfgs(k: i64, ks: usize) -> Vec<(u32, u32)> {
 let mut v = vec![];
 for p in 0u32..(1 << (k + 1)) { for hh in 0u32..(1 << (k - 1)) { let h = hh << 1;
  if (p.count_ones() + h.count_ones()) as usize > ks - 1 { continue; }
  if (0..k).any(|c| p >> c & 1 == 0 && p >> (c + 1) & 1 == 0 && h >> c & 1 == 0) { continue; }
  v.push((p, h)); } }
 v
}
// ---- exact finite-N tools ----
// sweep: returns closed good pieces of [1/N,(N-1)/(mN)]; first_only stops at first good point
fn goodpieces(k: i128, n: i128, ws: &[i128], first_only: bool) -> Vec<(F, F)> {
 let m = n - k - 1; let hi = f(n - 1, m * n); let mut cur = f(1, n); let mut out = vec![];
 loop {
  if hi.lt(cur) { break; }
  let mut far: Option<F> = None;
  for &w in ws { let z = (2 * w * cur.0 + cur.1).div_euclid(2 * cur.1);
   if (w * cur.0 - z * cur.1).abs() * n < cur.1 { let r = f(z * n + 1, n * w); if far.map_or(true, |q| q.lt(r)) { far = Some(r); } } }
  if let Some(r) = far { cur = r; continue; }
  // cur is good; find next bad start strictly after (or at) cur
  let mut nx: Option<F> = None;
  for &w in ws { let mut z = (w * cur.0).div_euclid(cur.1) - 1; loop { let l = f(z * n - 1, n * w); if cur.le(l) { if nx.map_or(true, |q| l.lt(q)) { nx = Some(l); } break; } z += 1; } }
  let l = nx.unwrap();
  if hi.le(l) { // check hi itself
   if l == hi { out.push((cur, hi)); } else { out.push((cur, hi)); } break; }
  out.push((cur, l)); if first_only { break; }
  // step into the bad interval(s) starting at l
  let mut r = l; for &w in ws { let z = (w * l.0 + (l.1 - 1)).div_euclid(l.1); for zz in [z - 1, z, z + 1] { if f(zz * n - 1, n * w) == l { let e = f(zz * n + 1, n * w); if r.lt(e) { r = e; } } } }
  assert!(l.lt(r)); cur = r;
 }
 out
}
fn parse_line(l: &str) -> (i64, u32, u32, usize, String, Vec<(i128, i128, i64, i64, F)>) {
 let a: Vec<&str> = l.split('\t').collect(); let h: Vec<&str> = a[0].split('|').collect();
 let data = a[4].split(';').map(|d| { let v: Vec<&str> = d.split(',').collect(); let gm: Vec<i128> = v[4].split('/').map(|q| q.parse().unwrap()).collect(); (v[0].parse().unwrap(), v[1].parse().unwrap(), v[2].parse().unwrap(), v[3].parse().unwrap(), F(gm[0], gm[1])) }).collect();
 (a[5].parse().unwrap(), h[0].parse().unwrap(), h[1].parse().unwrap(), a[1].parse().unwrap(), a[2].to_string(), data)
}
fn speeds(k: i64, p: u32, h: u32, d: &[(i128, i128, i64, i64, F)], n: i128) -> Option<Vec<i128>> {
 let mut v = vec![]; for a in 0..=k { if p >> a & 1 == 1 { v.push(n - a as i128); } if h >> a & 1 == 1 { v.push(2 * n - 2 * a as i128 - 1); } }
 for &(sn, sd, x, r, gm) in d { let j = fi(n - x as i128).sub(gm).div(F(sn, sd)); if j.1 != 1 { return None; } v.push(j.0 * (n - x as i128) - r as i128); }
 Some(v)
}
fn main() {
 let a: Vec<String> = std::env::args().collect();
 match a[1].as_str() {
 "enum" => { // enum k ks out [prune] [crt]
  let k: i64 = a[2].parse().unwrap(); let ks: usize = a[3].parse().unwrap();
  let prune = a.iter().any(|s| s == "prune"); let crt = a.iter().any(|s| s == "crt"); let tonly = a.iter().any(|s| s == "tonly");
  let mut out = std::io::BufWriter::new(std::fs::File::create(&a[4]).unwrap());
  let cs = cfgs(k, ks); let t0 = std::time::Instant::now(); let mut last = t0; let (mut nodes, mut nsol, mut wrote) = (0u64, 0u64, 0u64);
  let mut hist = std::collections::BTreeMap::new();
  let from: usize = std::env::var("FROM").ok().map(|v| v.parse().unwrap()).unwrap_or(0);
  for (ci, &(p, h)) in cs.iter().enumerate() {
   if ci < from { continue; }
   if last.elapsed().as_secs() >= 30 { last = std::time::Instant::now(); println!("PROGRESS {}/{} {}s nodes={} sols={}", ci, cs.len(), t0.elapsed().as_secs(), nodes, nsol); out.flush().unwrap(); }
   let c = cfg(k, p, h); let base = (p.count_ones() + h.count_ones()) as usize;
   let mut st = S { c: &c, slots: ks - base, ms: vec![], ban: HashSet::new(), found: HashSet::new(), lines: vec![], nodes: 0, prune, crt };
   dfs(&mut st); nodes += st.nodes; nsol += st.lines.len() as u64;
   for l in &st.lines { let x: Vec<&str> = l.split('\t').collect(); *hist.entry((x[1].to_string(), x[2].is_empty())).or_insert(0u64) += 1; if !tonly || x[2].is_empty() { writeln!(out, "{}", l).unwrap(); wrote += 1; } }
  }
  println!("SUMMARY enum k={} ks={} prune={} crt={} configs={} nodes={} minimal_covers={} written={} (size,Tempty)={:?} secs={}", k, ks, prune, crt, cs.len(), nodes, nsol, wrote, hist, t0.elapsed().as_secs());
 }
 "cmp" => { // cmp mine theirs
  let mine: BTreeSet<String> = std::io::BufReader::new(std::fs::File::open(&a[2]).unwrap()).lines().map(|l| l.unwrap().split('\t').next().unwrap().to_string()).collect();
  let mut theirs = BTreeSet::new(); let mut tinfo = std::collections::HashMap::new();
  for l in std::fs::read_to_string(&a[3]).unwrap().lines() {
   let q: Vec<&str> = l.split('|').collect(); let k: i64 = q[0].parse().unwrap();
   let set = |s: &str| s.split(',').filter(|v| !v.is_empty()).fold(0u32, |m, v| m | 1 << v.parse::<u32>().unwrap());
   let c = cfg(k, set(&q[1][2..]), set(&q[2][2..]));
   let ms: Vec<Mem> = q[3][2..].split(';').map(|d| { let v: Vec<i64> = d.split(',').map(|z| z.parse().unwrap()).collect(); let (x, y, nn, r, r2) = (v[0], v[1], v[2], v[3], v[4]); make(&c, x, y, nn.abs(), r, r2).expect("their member never integral") }).collect();
   for i in 0..c.holes.len() { assert!(unc(&c, &ms, usize::MAX, i).is_empty(), "their entry not a weak cover"); }
   assert!(minimal(&c, &ms));
   let s = sig(&c, &ms);
   let t: Vec<String> = (0..c.holes.len()).filter(|&i| !ms.iter().any(|m| m.res.contains(&(i, 0)))).map(|i| c.holes[i].to_string()).collect();
   assert!(t.join(",") == q[4][2..], "T differs {}", l);
   let mut am = full(); for m in &ms { am = andm(&am, &m.mask); }
   let nres = (0..M).filter(|&r| am[r / 64] >> (r % 64) & 1 == 1).count();
   let theirn: usize = q[6][5..].split(':').next().unwrap().parse().unwrap(); assert!(nres == theirn, "nres differs {} {} {}", nres, theirn, l);
   tinfo.insert(s.clone(), nres); theirs.insert(s);
  }
  for l in std::io::BufReader::new(std::fs::File::open(&a[2]).unwrap()).lines() { let l = l.unwrap(); let v: Vec<&str> = l.split('\t').collect(); if let Some(&n) = tinfo.get(v[0]) { assert!(n == v[3].parse::<usize>().unwrap()); } }
  println!("CMP mine={} theirs={} both={} only_mine={} only_theirs={}", mine.len(), theirs.len(), mine.intersection(&theirs).count(), mine.difference(&theirs).count(), theirs.difference(&mine).count());
  for s in mine.difference(&theirs).take(5) { println!("ONLYMINE {}", s); }
  for s in theirs.difference(&mine).take(5) { println!("ONLYTHEIRS {}", s); }
 }
 "inst" => { // inst file size Nmin count : exact real covers among T-empty entries of that size
  let size: usize = a[3].parse().unwrap(); let nmin: i128 = a[4].parse().unwrap(); let cnt: i128 = a[5].parse().unwrap();
  let (mut ents, mut inst, mut cov, mut solc) = (0u64, 0u64, 0u64, 0u64); let mut cls = BTreeSet::new(); let mut cfgset = BTreeSet::new();
  let t0 = std::time::Instant::now(); let mut last = t0;
  for l in std::io::BufReader::new(std::fs::File::open(&a[2]).unwrap()).lines() {
   let (k, p, h, sz, t, d) = parse_line(&l.unwrap()); if sz != size || !t.is_empty() { continue; } ents += 1; let mut any = false;
   if last.elapsed().as_secs() >= 30 { last = std::time::Instant::now(); println!("PROGRESS entries={} inst={} covers={}", ents, inst, cov); }
   for res in 0..2520i128 { if speeds(k, p, h, &d, res + 2520 * 10).is_none() { continue; }
    let mut first = res; while first < nmin { first += 2520; }
    for q in 0..cnt { let n = first + 2520 * q; let ws = speeds(k, p, h, &d, n).unwrap(); assert!(ws.iter().all(|&w| w > 0)); inst += 1;
     if goodpieces(k as i128, n, &ws, true).is_empty() { cov += 1; any = true; cls.insert(n % 315); cfgset.insert((p, h)); } } }
   if any { solc += 1; }
  }
  println!("SUMMARY inst entries={} instances={} real_covers={} entries_with_cover={} classes_mod315({})={:?} cfgs={:?} secs={}", ents, inst, cov, solc, cls.len(), cls, cfgset, t0.elapsed().as_secs());
 }
 "spare" => { // spare file size N0 N1 : core + any v
  let size: usize = a[3].parse().unwrap(); let n0: i128 = a[4].parse().unwrap(); let n1: i128 = a[5].parse().unwrap();
  let mut allcls = BTreeSet::new();
  for l in std::io::BufReader::new(std::fs::File::open(&a[2]).unwrap()).lines() {
   let l = l.unwrap(); let (k, p, h, sz, _t, d) = parse_line(&l); if sz != size { continue; }
   let (mut inst, mut hits, mut tested, mut bare, mut points) = (0u64, 0u64, 0u64, 0u64, 0u64); let mut cls = BTreeSet::new(); let mut skip = 0u64;
   for n in n0..=n1 {
    let ws = match speeds(k, p, h, &d, n) { Some(w) => w, None => continue }; inst += 1;
    let gp = goodpieces(k as i128, n, &ws, false); if gp.is_empty() { bare += 1; continue; }
    for &(x, y) in &gp { assert!(x.le(y)); for t in [x, y] { for &w in &ws { let r = (w * t.0).rem_euclid(t.1); assert!(r.min(t.1 - r) * n >= t.1, "bad endpoint"); } } }
    let m = n - k as i128 - 1;
    let mut lc = 1i128; for c in 0..=k as i128 { let tc = f(1, n - c); if gp.iter().any(|&(x, y)| x.le(tc) && tc.le(y)) { lc = lc / g(lc, n - c) * (n - c); } }
    let _ = m;
    let mut len = fi(0); let mut long = gp[0]; for &(x, y) in &gp { let q = y.sub(x); if len.lt(q) { len = q; long = (x, y); } }
    if len.0 == 0 { points += 1; let mut l2 = 1i128; for &(x, _) in &gp { l2 = l2 / g(l2, x.1) * x.1; } hits += 1; cls.insert(n % 315); println!("FINITE-RESIDUAL N={} v={}", n, l2); continue; }
    let vmax = f(2, 1).div(fi(n).mul(len)).floor();
    if vmax / lc > 3_000_000 { skip += 1; continue; }
    let mut v = lc;
    while v <= vmax { tested += 1; let (x, y) = long; let z = (2 * v * x.0 + x.1).div_euclid(2 * x.1);
     let inside = |t: F| (v * t.0 - z * t.1).abs() * n < t.1;
     if inside(x) && inside(y) { if gp.iter().all(|&(p1, q1)| { let z = (2 * v * p1.0 + p1.1).div_euclid(2 * p1.1); let ins = |t: F| (v * t.0 - z * t.1).abs() * n < t.1; ins(p1) && ins(q1) }) { let mut all = ws.clone(); all.push(v); assert!(goodpieces(k as i128, n, &all, true).is_empty()); hits += 1; cls.insert(n % 315); } }
     v += lc; }
   }
   allcls.extend(cls.iter().cloned());
   println!("CORE {} instances={} bare_cover={} v_tested={} hits={} skipped_N={} hit_classes_mod315={}", l.split('\t').next().unwrap(), inst, bare, tested, hits, skip, cls.len());
  }
  println!("SUMMARY spare classes_mod315({})={:?}", allcls.len(), allcls);
 }
 _ => panic!()
 }
}
