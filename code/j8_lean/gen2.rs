// UNTRUSTED generator of the Lean modules J8/Run/*.lean (an integer mirror of J8/{Gen,Search}.lean).
// usage: gen2 full OUT_J8_DIR SigmaA.txt BUILDLIST   (other modes are development probes)
use std::fmt::Write;
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
type Mask = Vec<u64>;
#[derive(Clone)] struct T { code: u64, s: i64, m: Mask, iv: Vec<(i64, i64)>, data: (i64, i64, i64, i64, i64) }
struct Cfg { p: u32, h: u32, den: i64, l: i64, tris: Vec<(i64, i64, i64)>, lib: Vec<T>, r: usize, boxsz: u64 }
fn is_hole(p: u32, x: i64) -> bool { x <= 8 && p >> x & 1 == 0 }
fn build(p: u32, h: u32, den: i64, r: usize) -> Cfg {
    let mut tris = vec![];
    for c in 0..9 { for c2 in c + 1..9 { if is_hole(p, c) && is_hole(p, c2) { for n in 1..=(c2 - c) * den { tris.push((c, c2, n)); } } } }
    tris.sort_by(|a, b| ((a.1 - a.0) * b.2).cmp(&((b.1 - b.0) * a.2)));
    let mut l: i64 = 2; l = l / gcd(l, den) * den;
    for &(c, c2, n) in &tris { let q = n / gcd(n, c2 - c); l = l / gcd(l, q) * q; }
    let zl = |x: i64| -> i64 { if x >= 1 && h >> (x - 1) & 1 == 1 { 2 } else { 1 } };
    let zr = |x: i64| -> i64 { if h >> x & 1 == 1 { 2 } else { 1 } };
    let holes1: Vec<i64> = (1..9).filter(|&x| p >> x & 1 == 0).collect();
    let mut lib = vec![]; let mut boxsz = 0u64;
    for &(c, c2, n) in tris.iter().rev() {
        let d = c2 - c; let mm = c * n / d + 1; let mp = c2 * n / d + 1;
        for rho in -mm..=mm { for rhop in -mp..=mp {
            boxsz += 1;
            let incls = |x: i64| is_hole(p, x) && (n * (x - c)).rem_euclid(d) == 0;
            let res = |x: i64| rho + (n * (x - c)).div_euclid(d) * (c2 - x) - ((x - c) * (rho - rhop)).div_euclid(d);
            let meets = |x: i64, v: i64| (v - 1) * d * zr(x) <= x * n && -(x * n) <= (v + 1) * d * zl(x);
            if !meets(c, res(c)) || !meets(c2, res(c2)) { continue; }
            if !(0..9).all(|x| !incls(x) || ((x - c) * (rho - rhop)).rem_euclid(d) == 0) { continue; }
            if !(0..9).all(|x| !(x < c2 && x != c && incls(x)) || !meets(x, res(x))) { continue; }
            let mut m = vec![0u64; 40]; let mut any = false;
            for nn in 0..2520i64 { if (n * (nn - c2) + rho - rhop).rem_euclid(d) == 0 { m[(nn / 64) as usize] |= 1 << (nn % 64); any = true; } }
            if !any { continue; }
            let s = l * d / n; let w = 64 * l;
            let iv = holes1.iter().map(|&x| if incls(x) { let v = res(x); let a = ((v - 1) * s + w).max(0); let b = ((v + 1) * s + w).max(0).min(2 * w); if a < b { (a, b) } else { (0, 0) } } else { (0, 0) }).collect();
            let enc = |v: i64| (v + 2048).max(0) as u64;
            let code = c as u64 + 16 * (c2 as u64 + 16 * (n as u64 + 4096 * (enc(rho) + 4096 * enc(rhop))));
            lib.push(T { code, s, m, iv, data: (c, c2, n, rho, rhop) });
        } }
    }
    Cfg { p, h, den, l, tris, lib, r, boxsz }
}
type U = Vec<Vec<(i64, i64)>>;
fn sub1(v: &[(i64, i64)], l: i64, h: i64) -> Vec<(i64, i64)> { let mut o = vec![]; for &(a, b) in v { if h <= a || b <= l { o.push((a, b)); } else if l <= a { if !(b <= h) { o.push((h, b)); } } else if b <= h { o.push((a, l)); } else { o.push((a, l)); o.push((h, b)); } } o }
struct S<'a> { cf: &'a Cfg, fl: i64, nodes: u64, visits: u64, covers: Vec<Vec<u64>>, ex: Option<&'a [Vec<u64>]>, fail: bool }
impl<'a> S<'a> {
    fn listed(&mut self, set: &[u64]) -> bool { match self.ex { None => { self.covers.push(set.to_vec()); true } Some(ex) => ex.iter().any(|e| e.iter().all(|x| set.contains(x))) } }
    fn node(&mut self, r: usize, from: usize, u: &U, set: &mut Vec<u64>, mask: &Mask) -> bool {
        if self.fail || self.nodes > 3_000_000 { self.fail = true; return false; }
        self.nodes += 1;
        let lens: Vec<i64> = u.iter().map(|v| v.iter().map(|&(a, b)| b - a).sum()).collect();
        let m: i64 = lens.iter().sum();
        if r == 0 { return if m == 0 { self.listed(set) } else { true }; }
        if m == 0 { return self.listed(set); }
        let lib: &'a [T] = &self.cf.lib;
        if r == 1 {
            let hl = u.iter().map(|v| if v.is_empty() { 0 } else { (v[v.len() - 1].1 - v[0].0).max(0) }).max().unwrap_or(0);
            for t in &lib[from..] {
                if 2 * t.s < hl { return true; }
                self.visits += 1;
                if u.iter().zip(&t.iv).all(|(v, &(a, b))| v.is_empty() || (a <= v[0].0 && v[v.len() - 1].1 <= b)) {
                    if mask.iter().zip(&t.m).any(|(a, b)| a & b != 0) { set.insert(0, t.code); let ok = self.listed(set); set.remove(0); if !ok { return false; } }
                }
            }
            return 2 * self.fl < hl;
        }
        let cap = |s: i64| -> i64 { lens.iter().map(|&n| n.min(2 * s)).sum() };
        for i in from..lib.len() {
            let t = &lib[i];
            if (r as i64) * cap(t.s) < m { return true; }
            self.visits += 1;
            let ov = u.iter().zip(&t.iv).any(|(v, &(a, b))| v.iter().any(|&(x, y)| x < b && a < y && a < b));
            if ov { let nm: Mask = mask.iter().zip(&t.m).map(|(a, b)| a & b).collect();
                if nm.iter().any(|&w| w != 0) { let nu: U = u.iter().zip(&t.iv).map(|(v, &(a, b))| sub1(v, a, b)).collect(); set.insert(0, t.code); let ok = self.node(r - 1, i + 1, &nu, set, &nm); set.remove(0); if !ok { return false; } } }
        }
        (r as i64) * cap(self.fl) < m
    }
}
fn ranges(cf: &Cfg) -> U { let l = cf.l; (1..9i64).filter(|&x| cf.p >> x & 1 == 0).map(|x| { let zl = if cf.h >> (x - 1) & 1 == 1 { 2 } else { 1 }; let zr = if cf.h >> x & 1 == 1 { 2 } else { 1 }; vec![(64 * l - x * l / zl, 64 * l + x * l / zr)] }).collect() }
fn full() -> Mask { let mut m = vec![!0u64; 40]; m[39] = (1u64 << (2520 - 39 * 64)) - 1; m }
fn run<'a>(cf: &'a Cfg, ex: Option<&'a [Vec<u64>]>) -> (bool, S<'a>) { let mut s = S { cf, fl: cf.l / cf.den, nodes: 0, visits: 0, covers: vec![], ex, fail: false }; let mut set = vec![]; let ok = s.node(cf.r, 0, &ranges(cf), &mut set, &full()); (ok, s) }
fn best(p: u32, h: u32, r: usize) -> Option<Cfg> { for den in [1i64, 2, 3, 4, 6, 8, 12, 16, 24] { let cf = build(p, h, den, r); let (ok, s) = run(&cf, None); if s.fail { return None; } if ok { return Some(cf); } } None }
fn minimal(cf: &Cfg, set: &[u64]) -> bool { let by = |c: u64| cf.lib.iter().find(|t| t.code == c).unwrap(); let u0 = ranges(cf); (0..set.len()).all(|k| { let mut u = u0.clone(); for (j, &c) in set.iter().enumerate() { if j != k { let t = by(c); u = u.iter().zip(&t.iv).map(|(v, &(a, b))| sub1(v, a, b)).collect(); } } u.iter().any(|v| !v.is_empty()) }) }
fn configs() -> Vec<(u32, u32)> { let mut v = vec![]; for p in 0u32..512 { for hh in 0u32..128 { let h = hh << 1; if p.count_ones() + h.count_ones() > 8 { continue; } if (0..8).all(|c| p >> c & 1 == 1 || p >> (c + 1) & 1 == 1 || h >> c & 1 == 1) { v.push((p, h)); } } } v }
fn bits(m: u32) -> Vec<u32> { (0..10).filter(|i| m >> i & 1 == 1).collect() }
fn pat(d: (i64,i64,i64,i64,i64)) -> (i64, u64) { let (c,c2,n,rho,rp) = d; let dd = c2 - c; let mut v = 0u64; for m in 0..dd { if (n*(m-c2)+rho-rp).rem_euclid(dd) == 0 { v |= 1 << m; } } (dd, v) }
fn ent(t: &T) -> String { let (d, v) = pat(t.data); format!("⟨{},{},maskB {} {},[{}]⟩", t.code, t.s, d, v, t.iv.iter().map(|&(a,b)| format!("⟨{},{}⟩", a, b)).collect::<Vec<_>>().join(",")) }
fn list(v: Vec<String>) -> String { format!("[{}]", v.join(",")) }
fn tris_s(v: &[(i64,i64,i64)]) -> String { list(v.iter().map(|t| format!("⟨{},{},{}⟩", t.0, t.1, t.2)).collect()) }
/// pieces of the library: consecutive triples (list order) with box at most `bmax`; returns (triple range, library range)
fn chunks(cf: &Cfg, bmax: i64) -> Vec<((usize,usize),(usize,usize))> {
    let mut out = vec![]; let mut a = 0; let mut b = 0i64;
    let boxof = |t: &(i64,i64,i64)| { let d = t.1 - t.0; (2*(t.0*t.2/d+1)+1)*(2*(t.1*t.2/d+1)+1) };
    let count = |t: &(i64,i64,i64)| cf.lib.iter().filter(|e| (e.data.0,e.data.1,e.data.2) == *t).count();
    let mut hi = cf.lib.len(); let mut lc = 0;
    for (i, t) in cf.tris.iter().enumerate() {
        let bx = boxof(t);
        if i > a && b + bx > bmax { out.push(((a,i),(hi-lc,hi))); hi -= lc; lc = 0; a = i; b = 0; }
        b += bx; lc += count(t);
    }
    out.push(((a,cf.tris.len()),(hi-lc,hi))); assert!(hi == lc); out
}
fn expected(cf: &Cfg) -> Vec<Vec<u64>> { let (ok, s) = run(cf, None); assert!(ok || cf.r >= 4); let mut ex = s.covers.clone(); ex.sort(); ex.dedup(); ex }
fn ex_s(ex: &[Vec<u64>]) -> String { list(ex.iter().map(|e| list(e.iter().map(|c| c.to_string()).collect())).collect()) }
/// nodes spent below each top-level position
fn top_nodes(cf: &Cfg, ex: &[Vec<u64>]) -> Vec<u64> {
    let u0 = ranges(cf); let lens: Vec<i64> = u0.iter().map(|v| v.iter().map(|&(a,b)| b-a).sum()).collect(); let m: i64 = lens.iter().sum();
    let cap = |s: i64| -> i64 { lens.iter().map(|&n| n.min(2*s)).sum() };
    let mut out = vec![];
    for (i, t) in cf.lib.iter().enumerate() {
        if (cf.r as i64) * cap(t.s) < m { break; }
        let ov = u0.iter().zip(&t.iv).any(|(v,&(a,b))| v.iter().any(|&(x,y)| x < b && a < y && a < b));
        let mut cnt = 0;
        if ov && t.m.iter().any(|&w| w != 0) { let nu: U = u0.iter().zip(&t.iv).map(|(v,&(a,b))| sub1(v,a,b)).collect();
            let mut s = S { cf, fl: cf.l / cf.den, nodes: 0, visits: 0, covers: vec![], ex: Some(ex), fail: false }; let mut set = vec![t.code];
            assert!(s.node(cf.r - 1, i + 1, &nu, &mut set, &t.m)); cnt = s.nodes; }
        out.push(cnt);
    }
    out
}
fn segments(tn: &[u64], nmax: u64, cmax: usize) -> Vec<(usize,usize,u64)> {
    let mut out = vec![]; let mut a = 0; let mut s = 0;
    for (i,&c) in tn.iter().enumerate() { if i > a && (s + c > nmax || i - a >= cmax) { out.push((a, i-a, s)); a = i; s = 0; } s += c; }
    out.push((a, 1000000, s)); out
}
fn cf_def(name: &str, tn: &str, cf: &Cfg, ex: &[Vec<u64>]) -> String {
    format!("noncomputable def {} : Cf := ⟨{}, {}, {}, {}, {}, {}, {}⟩\n", name, cf.p, cf.h, cf.r, cf.den, cf.l, tn, ex_s(ex))
}
const FINAL: &str = r#"
/-- **Module 8.**  Every range-minimal weak cover of a configuration with nonempty type set, the
mask condition and size at most `8` has size `7` or `8`; if its size is `7` it is one of the
families `SB`, and if its size is `8` and every hole has a centre it is one of the families `SA`. -/
theorem J8_lists {P H : Finset ℕ} (cf : Config P H) (T : Finset Data) (hne : T.Nonempty)
    (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T) (hmc : MaskCond T)
    (hrm : RangeMin P H T) (hsize : P.card + H.card + T.card ≤ 8) :
    7 ≤ P.card + H.card + T.card ∧
    (P.card + H.card + T.card = 7 → InFam SB P H T) ∧
    (P.card + H.card + T.card = 8 → HasCentres P T → InFam SA P H T) :=
  lists_min tableOk SB_nodup SA_nodup cf T hne hadm hwc hmc hrm hsize

/-- No weak cover (range-minimal or not) with the mask condition and nonempty type set has size
at most `6`. -/
theorem J8_no_six {P H : Finset ℕ} (cf : Config P H) (T : Finset Data) (hne : T.Nonempty)
    (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T) (hmc : MaskCond T)
    (hsize : P.card + H.card + T.card ≤ 6) : False :=
  no_six tableOk SB_nodup SA_nodup cf T hne hadm hwc hmc hsize

#print axioms J8_lists
#print axioms J8_no_six
#print axioms empty_types
#print axioms exists_rangeMin
"#;
const HEAD: &str = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option Elab.async false\n";
/// a batch module: whole configurations, one declaration per kernel run
fn batch_module(name: &str, cfgs: &[(Cfg, Vec<Vec<u64>>)], drop_neg: bool) -> String {
    let mut o = format!("import LRSpectrumFull.J8.Split\n{}namespace J8.{}\n", HEAD, name);
    let mut seen: std::collections::BTreeMap<(u32, i64), String> = Default::default();
    for (i, (cf, ex)) in cfgs.iter().enumerate() {
        let tn = seen.entry((cf.p, cf.den)).or_insert_with(|| { let n = format!("t{}_{}", cf.p, cf.den); o.push_str(&format!("noncomputable def {} : List Tri := {}\n", n, tris_s(&cf.tris))); n }).clone();
        o.push_str(&cf_def(&format!("c{}", i), &tn, cf, ex));
        let _ = drop_neg;
        if cf.r == 1 {
            let k = short_k(cf);
            o.push_str(&format!("theorem ok{i} : CfOk c{i} := ⟨by decide +kernel, Or.inr ⟨rfl, {k}, by decide +kernel⟩⟩\n"));
        } else {
            o.push_str(&format!("theorem ok{i} : CfOk c{i} := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩\n"));
        }
    }
    o.push_str(&format!("noncomputable def cs : List Cf := {}\n", list((0..cfgs.len()).map(|i| format!("c{}", i)).collect())));
    o.push_str(&format!("theorem all : AllCf cs := ⟨{}trivial⟩\n", (0..cfgs.len()).map(|i| format!("ok{}, ", i)).collect::<String>()));
    o.push_str(&format!("end J8.{}\n", name));
    o
}
/// number of leading triples with 2 s < hull (they are never used by a last slot at the root)
fn short_k(cf: &Cfg) -> usize {
    let hl = ranges(cf).iter().map(|v| v[0].1 - v[0].0).max().unwrap();
    cf.tris.iter().take_while(|t| 2 * (cf.l * (t.1 - t.0) / t.2) < hl).count()
}
fn short_box(cf: &Cfg) -> i64 { cf.tris[short_k(cf)..].iter().map(|t| { let d = t.1 - t.0; (2*(t.0*t.2/d+1)+1)*(2*(t.1*t.2/d+1)+1) }).sum() }
fn popc9(m: u32) -> u32 { (m & 511).count_ones() }
fn centre_all(cf: &Cfg, set: &[u64]) -> bool {
    (0..9i64).all(|x| !is_hole(cf.p, x) || set.iter().any(|&code| { let (c, c2, n, rho, rp) = cf.lib.iter().find(|t| t.code == code).unwrap().data; let d = c2 - c;
        (n * (x - c)).rem_euclid(d) == 0 && rho + (n * (x - c)).div_euclid(d) * (c2 - x) - ((x - c) * (rho - rp)).div_euclid(d) == 0 }))
}
type D5 = (i64,i64,i64,i64,i64);
fn qnum(d: D5, x: i64) -> (i64, i64) { let (c,c2,n,rho,rp) = d; let dd = c2 - c; ((n*(x-c2)+rho-rp)*(x-c) - rho*dd, dd) }
fn same_type(p: u32, a: D5, b: D5) -> bool {
    (0..3).all(|x| { let (u,v) = qnum(a,x); let (w,z) = qnum(b,x); u*z == w*v }) &&
    (0..9i64).all(|x| !is_hole(p,x) || ((a.2*(x-a.0)).rem_euclid((a.1-a.0).abs()) == 0) == ((b.2*(x-b.0)).rem_euclid((b.1-b.0).abs()) == 0))
}
#[derive(Clone)] struct Fam { p: u32, h: u32, codes: Vec<u64>, data: Vec<D5> }
fn fm_s(f: &Fam) -> String { format!("⟨{},{},[{}]⟩", f.p, f.h, f.codes.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(",")) }
fn compare_paper(path: &str, sa: &[Fam]) -> (usize, usize) {
    let txt = std::fs::read_to_string(path).unwrap(); let mut used = vec![false; sa.len()]; let (mut total, mut matched) = (0, 0);
    let set = |s: &str| -> u32 { s.split(',').filter(|x| !x.is_empty()).map(|x| 1u32 << x.trim().parse::<u32>().unwrap()).sum() };
    for line in txt.lines().filter(|l| !l.trim().is_empty()) {
        let f: Vec<&str> = line.split('|').collect(); total += 1;
        let p = set(&f[1][2..]); let h = set(&f[2][2..]);
        let ds: Vec<D5> = f[3][2..].split(';').map(|d| { let v: Vec<i64> = d.split(',').map(|x| x.trim().parse().unwrap()).collect(); (v[0],v[1],v[2],v[3],v[4]) }).collect();
        let hit = (0..sa.len()).find(|&i| !used[i] && sa[i].p == p && sa[i].h == h && sa[i].data.len() == ds.len() && ds.iter().all(|&d| sa[i].data.iter().any(|&e| same_type(p, d, e))) && sa[i].data.iter().all(|&e| ds.iter().any(|&d| same_type(p, d, e))));
        if let Some(i) = hit { used[i] = true; matched += 1; }
    }
    (total, matched)
}
fn data_module(name: &str, cf: &Cfg, ch: &[((usize,usize),(usize,usize))], ex: &[Vec<u64>]) -> String {
    let mut o = format!("import LRSpectrumFull.J8.Check\n{}namespace J8.Run.{}\n", HEAD, name);
    for (i, c) in ch.iter().enumerate() {
        o.push_str(&format!("noncomputable def ts{} : List Tri := {}\n", i, tris_s(&cf.tris[(c.0).0..(c.0).1])));
        o.push_str(&format!("noncomputable def lit{} : List T := {}\n", i, list(cf.lib[(c.1).0..(c.1).1].iter().map(ent).collect())));
    }
    let mut t = "ts0".to_string(); for i in 1..ch.len() { t = format!("({} ++ ts{})", t, i); }
    let mut l = "lit0".to_string(); for i in 1..ch.len() { l = format!("(lit{} ++ {})", i, l); }
    o.push_str(&format!("noncomputable def tris : List Tri := {}\nnoncomputable def lib : List T := {}\n", t, l));
    o.push_str(&cf_def("cf", "tris", cf, ex));
    o.push_str(&format!("end J8.Run.{}\n", name)); o
}
fn mk(p: u32, h: u32, r: usize) -> (Cfg, Vec<Vec<u64>>) { let cf = if r >= 4 { build(p, h, 2, r) } else { best(p, h, r).unwrap() }; let ex = expected(&cf); (cf, ex) }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        // probe DIR p h r den BOXMAX NODEMAX : data module, generation module, segment module for one configuration
        "probe" => {
            let dir = &a[2]; let p: u32 = a[3].parse().unwrap(); let h: u32 = a[4].parse().unwrap(); let r: usize = a[5].parse().unwrap();
            let bmax: i64 = a[6].parse().unwrap(); let nmax: u64 = a[7].parse().unwrap();
            let cf = if r >= 4 { build(p, h, 2, r) } else { best(p, h, r).unwrap() };
            let ex = expected(&cf); let ch = chunks(&cf, bmax); let tn = top_nodes(&cf, &ex); let sg = segments(&tn, nmax, 1000000);
            println!("lib={} box={} chunks={} segs={} ex={} den={} L={} topmax={}", cf.lib.len(), cf.boxsz, ch.len(), sg.len(), ex.len(), cf.den, cf.l, tn.iter().max().unwrap());
            for s in &sg { println!("seg a={} k={} nodes={}", s.0, s.1, s.2); }
            let mut o = String::from("import LRSpectrumFull.J8.Split\nset_option autoImplicit false\nset_option maxRecDepth 100000\nnamespace J8.PrD\n");
            for (i, c) in ch.iter().enumerate() {
                o.push_str(&format!("noncomputable def ts{} : List Tri := {}\n", i, tris_s(&cf.tris[(c.0).0..(c.0).1])));
                o.push_str(&format!("noncomputable def lit{} : List T := {}\n", i, list(cf.lib[(c.1).0..(c.1).1].iter().map(ent).collect())));
            }
            o.push_str(&format!("noncomputable def lib : List T := {}\n", (0..ch.len()).rev().map(|i| format!("lit{}", i)).collect::<Vec<_>>().join(" ++ ")));
            o.push_str(&format!("noncomputable def ex : List (List Nat) := {}\n", ex_s(&ex)));
            o.push_str("end J8.PrD\n");
            std::fs::write(format!("{}/PrD.lean", dir), o).unwrap();
            let mut o = String::from("import LRSpectrumFull.J8.PrD\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace J8.PrD\n");
            for i in 0..ch.len() { o.push_str(&format!("theorem gen{} : genEq {} {} {} ts{} lit{} = true := by decide +kernel\n", i, p, h, cf.l, i, i)); }
            o.push_str("end J8.PrD\n");
            std::fs::write(format!("{}/PrG.lean", dir), o).unwrap();
            let mut o = String::from("import LRSpectrumFull.J8.PrD\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace J8.PrD\n");
            for (j, s) in sg.iter().enumerate() { o.push_str(&format!("theorem seg{} : topSeg {} {} {} {} lib {} ex {} {} = true := by decide +kernel\n", j, p, h, cf.l, cf.den, r - 2, s.0, s.1)); }
            o.push_str("end J8.PrD\n");
            std::fs::write(format!("{}/PrS.lean", dir), o).unwrap();
        }
        // batch DIR NAME p:h ...
        "batch" => {
            let cfgs: Vec<_> = a[4..].iter().map(|s| { let (x, y) = s.split_once(':').unwrap(); let p: u32 = x.parse().unwrap(); let h: u32 = y.parse().unwrap(); mk(p, h, 8 - (p.count_ones() + h.count_ones()) as usize) }).collect();
            for (c, e) in &cfgs { println!("p={} h={} r={} box={} lib={} ex={}", c.p, c.h, c.r, c.boxsz, c.lib.len(), e.len()); }
            std::fs::write(format!("{}/{}.lean", a[2], a[3]), batch_module(&a[3], &cfgs, false)).unwrap();
        }
        "short" => { let (mut b, mut m) = (0i64, 0i64); for (p, h) in configs() { if 8 - (p.count_ones() + h.count_ones()) as usize == 1 { let cf = best(p, h, 1).unwrap(); let x = short_box(&cf); b += x; m = m.max(x); } } println!("free-1 short box total={} max={}", b, m); }
        // full LEANDIR PAPER_SIGMAA : every run module, the lists, the glue and the table
        "full" => {
            let root = format!("{}/Run", a[2]); std::fs::create_dir_all(&root).unwrap();
            let w = |n: &str, s: String| std::fs::write(format!("{}/{}.lean", root, n), s).unwrap();
            let keys: Vec<(u32,u32)> = configs().into_iter().filter(|&(p,h)| p.count_ones() + h.count_ones() <= 7).collect();
            println!("configs all={} with a free slot={}", configs().len(), keys.len());
            let mut all: Vec<(Cfg, Vec<Vec<u64>>)> = vec![];
            let (mut sb, mut sa) = (vec![], vec![]); let (mut nmin, mut nrec, mut n8t) = (0, 0, 0);
            for &(kp, kh) in &keys {
                let (mut cf, ex) = mk(kp, kh, 8 - (kp.count_ones() + kh.count_ones()) as usize);
                {
                let cf = &cf; let ex = &ex;
                let mut seen = std::collections::BTreeSet::new();
                for e in ex { let mut s = e.clone(); s.sort(); if !seen.insert(s.clone()) { continue; }
                    nrec += 1; let mi = minimal(cf, &s); if mi { nmin += 1; }
                    let size = popc9(cf.p) + popc9(cf.h) + s.len() as u32; assert!(size >= 7);
                    let f = Fam { p: cf.p, h: cf.h, data: s.iter().map(|&c| cf.lib.iter().find(|t| t.code == c).unwrap().data).collect(), codes: s.clone() };
                    if size == 7 { sb.push(f.clone()); }
                    if size == 8 && mi { if centre_all(cf, &s) { sa.push(f); } else { n8t += 1; } }
                }
                }
                cf.lib = Vec::new();
                all.push((cf, ex));
            }
            println!("recorded={} minimal={} SB={} SA={} size8_without_centre={}", nrec, nmin, sb.len(), sa.len(), n8t);
            let (t, m) = compare_paper(&a[3], &sa); println!("paper SigmaA lines={} matched one-to-one={}", t, m);
            assert!(m == t && t == sa.len());
            w("Sigma", format!("import LRSpectrumFull.J8.Check\n{}namespace J8\nnoncomputable def SB : List Fm := {}\nnoncomputable def SA : List Fm := {}\nend J8\n", HEAD, list(sb.iter().map(fm_s).collect()), list(sa.iter().map(fm_s).collect())));
            // small configurations, batched
            let mut order: Vec<String> = vec![]; let mut tabs: Vec<String> = vec![];
            let mut kn = 0; let mut cur: Vec<usize> = vec![]; let mut curbox = 0i64;
            let mut flush = |cur: &mut Vec<usize>, kn: &mut usize, order: &mut Vec<String>, tabs: &mut Vec<String>| {
                if cur.is_empty() { return; }
                let name = format!("K{:03}", *kn); *kn += 1;
                let mut o = format!("import LRSpectrumFull.J8.Run.Sigma\n{}namespace J8.Run.{}\n", HEAD, name);
                let mut seen: std::collections::BTreeMap<(u32, i64), String> = Default::default();
                for (i, &ix) in cur.iter().enumerate() {
                    let (cf, ex) = &all[ix];
                    let tn = seen.entry((cf.p, cf.den)).or_insert_with(|| { let n = format!("t{}_{}", cf.p, cf.den); o.push_str(&format!("noncomputable def {} : List Tri := {}\n", n, tris_s(&cf.tris))); n }).clone();
                    o.push_str(&cf_def(&format!("c{}", i), &tn, cf, ex));
                    if cf.r == 1 { o.push_str(&format!("theorem ok{i} : CfOk c{i} := ⟨by decide +kernel, Or.inr ⟨rfl, {}, by decide +kernel⟩⟩\n", short_k(cf))); }
                    else { o.push_str(&format!("theorem ok{i} : CfOk c{i} := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩\n")); }
                    o.push_str(&format!("theorem chk{i} : checkCf SB SA c{i} = true := by decide +kernel\n"));
                }
                let n = cur.len();
                o.push_str(&format!("noncomputable def cs : List Cf := {}\n", list((0..n).map(|i| format!("c{}", i)).collect())));
                o.push_str(&format!("theorem runs : AllCf cs := ⟨{}trivial⟩\n", (0..n).map(|i| format!("ok{}, ", i)).collect::<String>()));
                o.push_str(&format!("theorem checks : AllChk SB SA cs := ⟨{}trivial⟩\n", (0..n).map(|i| format!("chk{}, ", i)).collect::<String>()));
                o.push_str(&format!("end J8.Run.{}\n", name));
                w(&name, o); order.push(name.clone()); tabs.push(name); cur.clear();
            };
            for rr in [1usize, 2] {
                for ix in 0..all.len() { if all[ix].0.r != rr { continue; }
                    let bx = if rr == 1 { 600 } else { all[ix].0.boxsz as i64 };
                    if !cur.is_empty() && curbox + bx > 30000 { flush(&mut cur, &mut kn, &mut order, &mut tabs); curbox = 0; }
                    cur.push(ix); curbox += bx;
                }
                flush(&mut cur, &mut kn, &mut order, &mut tabs); curbox = 0;
            }
            // large configurations: data, generation, search segments, glue
            let mut glue = String::new(); let mut gimp = String::new(); let mut bigs: Vec<String> = vec![]; let mut bn = 0; let mut nseg = 0; let mut nentries = 0;
            for (light, ex) in &all { if light.r <= 2 { continue; }
                let full = mk(light.p, light.h, light.r).0; let cf = &full;
                let name = format!("B{:02}", bn); bn += 1;
                let ch = chunks(cf, 1200); let tn = top_nodes(cf, ex); let sg = segments(&tn, 6000, 1000000); nseg += sg.len(); nentries += cf.lib.len();
                w(&format!("{}D", name), data_module(&name, cf, &ch, ex));
                let mut o = format!("import LRSpectrumFull.J8.Run.{}D\nimport LRSpectrumFull.J8.Run.Sigma\n{}namespace J8.Run.{}\n", name, HEAD, name);
                for i in 0..ch.len() { o.push_str(&format!("theorem gen{} : genEq {} {} {} ts{} lit{} = true := by decide +kernel\n", i, cf.p, cf.h, cf.l, i, i)); }
                o.push_str("theorem cfg : cfgOk cf.p cf.den cf.L cf.tris = true := by decide +kernel\ntheorem chk : checkCf SB SA cf = true := by decide +kernel\n");
                o.push_str(&format!("theorem len : lib.length ≤ 1000000 := by decide +kernel\nend J8.Run.{}\n", name));
                w(&format!("{}G", name), o); order.push(format!("{}G", name));
                // group segments into modules
                let mut groups: Vec<Vec<usize>> = vec![]; let mut acc = 0u64;
                for (j, s) in sg.iter().enumerate() { if groups.is_empty() || acc + s.2 > 15000 { groups.push(vec![]); acc = 0; } groups.last_mut().unwrap().push(j); acc += s.2; }
                for (g, js) in groups.iter().enumerate() {
                    let gname = format!("{}S{:02}", name, g);
                    let mut o = format!("import LRSpectrumFull.J8.Run.{}D\n{}namespace J8.Run.{}\n", name, HEAD, name);
                    for &j in js { let s = sg[j]; o.push_str(&format!("theorem seg{} : topSeg {} {} {} {} lib {} cf.ex {} {} = true := by decide +kernel\n", j, cf.p, cf.h, cf.l, cf.den, cf.r - 2, s.0, s.1)); }
                    o.push_str(&format!("end J8.Run.{}\n", name));
                    w(&gname, o); order.push(gname.clone()); gimp.push_str(&format!("import LRSpectrumFull.J8.Run.{}\n", gname));
                }
                gimp.push_str(&format!("import LRSpectrumFull.J8.Run.{}G\n", name));
                let mut gen = format!("(genEq_sound _ _ _ _ _ gen0)"); for i in 1..ch.len() { gen = format!("(genP_snoc _ _ _ _ _ _ _ {} gen{})", gen, i); }
                glue.push_str(&format!("namespace J8.Run.{}\ntheorem libEq : genP {} {} {} tris [] = lib :=\n  {}\n", name, cf.p, cf.h, cf.l, gen));
                let last = sg.len() - 1;
                glue.push_str(&format!("theorem rest{} : topRest {} {} {} {} lib {} cf.ex {} = true :=\n  topRest_last _ _ _ _ _ _ _ _ _ len seg{}\n", last, cf.p, cf.h, cf.l, cf.den, cf.r - 2, sg[last].0, last));
                for j in (0..last).rev() { glue.push_str(&format!("theorem rest{} : topRest {} {} {} {} lib {} cf.ex {} = true :=\n  topRest_step _ _ _ _ _ _ _ {} {} {} rfl seg{} rest{}\n", j, cf.p, cf.h, cf.l, cf.den, cf.r - 2, sg[j].0, sg[j].0, sg[j].1, sg[j+1].0, j, j+1)); }
                glue.push_str(&format!("theorem ok : CfOk cf :=\n  ⟨cfg, Or.inl (searchCfg_of_top {} {} {} {} tris lib {} cf.ex libEq rest0)⟩\nend J8.Run.{}\n", cf.p, cf.h, cf.l, cf.den, cf.r - 2, name));
                bigs.push(name);
            }
            let mut o = format!("{}import LRSpectrumFull.J8.SplitSound\nimport LRSpectrumFull.J8.Check\nset_option autoImplicit false\nset_option maxRecDepth 100000\n{}", gimp, glue);
            o.push_str(&format!("namespace J8.Run.Big\nnoncomputable def cs : List Cf := {}\n", list(bigs.iter().map(|b| format!("J8.Run.{}.cf", b)).collect())));
            o.push_str(&format!("theorem runs : AllCf cs := ⟨{}trivial⟩\n", bigs.iter().map(|b| format!("J8.Run.{}.ok, ", b)).collect::<String>()));
            o.push_str(&format!("theorem checks : AllChk SB SA cs := ⟨{}trivial⟩\nend J8.Run.Big\n", bigs.iter().map(|b| format!("J8.Run.{}.chk, ", b)).collect::<String>()));
            w("Big", o); order.push("Big".to_string()); tabs.push("Big".to_string());
            // key list (Init only), table, table keys, final theorems: separate modules
            let head = |imports: &str| format!("{}{}namespace J8\n", imports, HEAD);
            // keys in table order
            let mut tk: Vec<u64> = vec![];
            for rr in [1usize, 2] { for ix in 0..all.len() { if all[ix].0.r == rr { tk.push(256 * all[ix].0.p as u64 + all[ix].0.h as u64); } } }
            for (c, _) in &all { if c.r > 2 { tk.push(256 * c.p as u64 + c.h as u64); } }
            let mut o = head("import LRSpectrumFull.J8.Check\n");
            o.push_str(&format!("noncomputable def tabKeys : List Nat := {}\n", list(tk.iter().map(|k| k.to_string()).collect())));
            o.push_str("noncomputable def keysM (keys : List Nat) (a k : Nat) : Bool :=\n  allB (fun i => allB (fun j =>\n    if segB (a + i) (2 * j) && Nat.ble (popc (a + i) + popc (2 * j)) 7 then\n      memN (256 * (a + i) + 2 * j) keys\n    else true) 128) k\n");
            for i in 0..32 { o.push_str(&format!("theorem keys{} : keysM tabKeys {} 16 = true := by decide +kernel\n", i, 16 * i)); }
            o.push_str("end J8\n"); w("Keys", o); order.push("Keys".to_string());
            let mut imp = String::from("import LRSpectrumFull.J8.Lists\n");
            for t in &tabs { imp.push_str(&format!("import LRSpectrumFull.J8.Run.{}\n", t)); }
            let mut o = head(&imp);
            let mut tab = format!("Run.{}.cs", tabs[0]); let mut rn = format!("Run.{}.runs", tabs[0]); let mut ck = format!("Run.{}.checks", tabs[0]);
            for t in &tabs[1..] { tab = format!("({} ++ Run.{}.cs)", tab, t); rn = format!("(allCf_append _ _ {} Run.{}.runs)", rn, t); ck = format!("(allChk_append SB SA _ _ {} Run.{}.checks)", ck, t); }
            o.push_str(&format!("noncomputable def tab : List Cf := {}\ntheorem tab_runs : AllCf tab :=\n  {}\ntheorem tab_checks : AllChk SB SA tab :=\n  {}\nend J8\n", tab, rn, ck));
            w("Tab", o); order.push("Tab".to_string());
            let mut o = head("import LRSpectrumFull.J8.Run.Tab\nimport LRSpectrumFull.J8.Run.Keys\n");
            o.push_str("theorem tab_keys : tab.map keyOf = tabKeys := by decide +kernel\nend J8\n");
            w("TabKeys", o); order.push("TabKeys".to_string());
            let mut o = head("import LRSpectrumFull.J8.Run.TabKeys\n");
            o.push_str("theorem keys_of_chunkM (keys : List ℕ) (a k : ℕ) (h : keysM keys a k = true) (p j : ℕ)\n    (h1 : a ≤ p) (h2 : p < a + k) (hj : j < 128) (hs : segB p (2 * j) = true)\n    (hp : popc p + popc (2 * j) ≤ 7) : 256 * p + 2 * j ∈ keys := by\n  unfold keysM at h\n  have h3 := (allB_iff _ _).1 h (p - a) (by omega)\n  have h4 := (allB_iff _ _).1 h3 j hj\n  have e : a + (p - a) = p := by omega\n  have hp' : Nat.ble (popc p + popc (2 * j)) 7 = true := by rw [Nat.ble_eq]; exact hp\n  rw [e, hs, Bool.true_and, if_pos hp'] at h4\n  have : subsetN [256 * p + 2 * j] keys = true := by\n    show ite' (memN (256 * p + 2 * j) keys) true false = true\n    rw [h4]; rfl\n  exact subsetN_mem _ _ this _ (List.mem_singleton.2 rfl)\n\n");
            o.push_str("theorem tableOk : TableOk SB SA tab := by\n  refine ⟨tab_runs, tab_checks, fun p hp j hj hs hpc => ?_⟩\n  have key : ∀ i < 32, keysM tabKeys (16 * i) 16 = true := by\n    intro i hi\n    interval_cases i\n");
            for i in 0..32 { o.push_str(&format!("    · exact keys{}\n", i)); }
            o.push_str("  rw [tab_keys]\n  exact keys_of_chunkM _ (16 * (p / 16)) 16 (key (p / 16) (by omega)) p j (by omega) (by omega) hj hs hpc\n\n");
            o.push_str(&format!("theorem SB_nodup : ∀ f ∈ SB, f.codes.Nodup := by\n  have : SB.all (fun f => nodupB f.codes) = true := by decide +kernel\n  exact fun f hf => nodupB_sound _ (List.all_eq_true.1 this f hf)\ntheorem SA_nodup : ∀ f ∈ SA, f.codes.Nodup := by\n  have : SA.all (fun f => nodupB f.codes) = true := by decide +kernel\n  exact fun f hf => nodupB_sound _ (List.all_eq_true.1 this f hf)\ntheorem SB_length : SB.length = {} := by decide +kernel\ntheorem SA_length : SA.length = {} := by decide +kernel\n", sb.len(), sa.len()));
            o.push_str(FINAL);
            o.push_str("end J8\n");
            w("Table", o); order.push("Table".to_string());
            std::fs::write(&a[4], order.join("\n") + "\n").unwrap();
            println!("small modules={} big configs={} segments={} big lib entries={} build list={}", kn, bn, nseg, nentries, order.len());
        }
        _ => panic!("unknown"),
    }
}
