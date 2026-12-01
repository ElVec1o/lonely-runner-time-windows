// gen6c: split checker generator (mirror of LRSpectrumFull.J6.Mix); core copied from code/gen/j5.rs.
// Mirrors LRSpectrumFull.J56.Check (unreduced naturals as u128, overflow checks on), counts work, emits chunk modules.
// usage: gen K MLO MHI BUDGET PERMOD OUTDIR|- [SHIFT]     (OUTDIR "-" = count only; SHIFT 1 = wrong-level control)
type Nn = u128;
#[derive(Clone, Copy)] struct Iv { an: Nn, ad: Nn, bn: Nn, bd: Nn }
impl Iv { fn ln(&self) -> Nn { (self.bn * self.ad).saturating_sub(self.an * self.bd) } fn ld(&self) -> Nn { self.ad * self.bd } }
fn gcd(a: Nn, b: Nn) -> Nn { if b == 0 { a } else { gcd(b, a % b) } }
fn lcm(a: Nn, b: Nn) -> Nn { if a == 0 || b == 0 { 0 } else { a / gcd(a, b) * b } }
fn dv(a: Nn, b: Nn) -> Nn { if b == 0 { 0 } else { a / b } }
struct Cx { n: Nn, plo: Nn, units: u64 }
impl Cx {
    fn piece(&mut self, w: Nn, i: &Iv, z: Nn) -> Option<Iv> {
        self.units += 1;
        let nn = self.n;
        let p = if (z * nn + 1) * i.ad <= i.an * (nn * w) { (i.an, i.ad) } else { (z * nn + 1, nn * w) };
        let q = if i.bn * (nn * w) <= ((z + 1) * nn - 1) * i.bd { (i.bn, i.bd) } else { ((z + 1) * nn - 1, nn * w) };
        if p.0 * q.1 <= q.0 * p.1 { Some(Iv { an: p.0, ad: p.1, bn: q.0, bd: q.1 }) } else { None }
    }
    fn zr(w: Nn, i: &Iv) -> (Nn, Nn) { let lo = dv(w * i.an, i.ad).saturating_sub(1); (lo, dv(w * i.bn, i.bd) + 2) }
    fn good_l(&mut self, w: Nn, g: &[Iv]) -> Vec<Iv> {
        let mut o = vec![];
        for i in g { let (a, b) = Self::zr(w, i); for z in a..b { if let Some(p) = self.piece(w, i, z) { o.push(p) } } }
        o
    }
    fn thr(&self, s: Nn, ln: Nn, ld: Nn) -> Nn {
        let n = self.n;
        if s == 0 { dv(2 * ld, n * ln) + 1 } else { dv(2 * (s + 1) * n.saturating_sub(2) * ld, n * n.saturating_sub(2 * (s + 1)) * ln) + 1 }
    }
    fn big(&self, s: Nn, w: Nn, p: &Iv) -> bool { p.ln() != 0 && self.thr(s, p.ln(), p.ld()) <= w }
    fn skip(&mut self, s: Nn, w: Nn, g: &[Iv]) -> Option<Nn> {
        for i in g { let (a, b) = Self::zr(w, i); for z in a..b { if let Some(p) = self.piece(w, i, z) { if self.big(s, w, &p) {
            return Some(dv(((z + 1) * self.n - 1) * p.bd, self.n * p.bn)); } } } }
        None
    }
    fn lazy_at(&mut self, s: Nn, w: Nn, b: Nn, g: &[Iv]) -> bool {
        for i in g { let (a, e) = Self::zr(w, i); for z in a..e { if let Some(p) = self.piece(w, i, z) { if self.big(s, b, &p) { return true; } } } }
        false
    }
    fn any_good(&mut self, w: Nn, g: &[Iv]) -> bool {
        for i in g { let (a, e) = Self::zr(w, i); for z in a..e { if self.piece(w, i, z).is_some() { return true; } } }
        false
    }
    fn has_pt(&mut self, g: &[Iv], q: Nn) -> bool { self.units += g.len() as u64 / 2 + 1; g.iter().any(|i| i.an * q <= i.ad && i.bd <= q * i.bn) }
    fn mults(m: Nn, lo: Nn, hi: Nn) -> (Nn, Nn) { let a = dv(lo + m - 1, m); let b = dv(hi + m - 1, m); (a, b.max(a)) }
    fn leaf(&mut self, wmin: Nn, g: &[Iv]) -> bool {
        self.units += 1 + g.len() as u64 / 2;
        let j = match longest(g) { None => return false, Some(j) => j };
        let mut st = 1;
        for q in self.plo..self.n + 1 { if self.has_pt(g, q) { st = lcm(st, q) } }
        if j.ln() == 0 || st == 0 { return false; }
        let top = self.thr(0, j.ln(), j.ld());
        let (a, b) = Self::mults(st, wmin, top);
        for x in a..b { if !self.any_good(x * st, g) { return false; } }
        true
    }
    fn witb(&mut self, q: Nn, i: &Iv) -> Option<Nn> {
        let n = self.n;
        self.units += 1;
        if !(11 <= n && q + 1 <= n && 1 <= q && i.an * q + 1 <= i.ad && i.bd + 1 <= q * i.bn) { return None; }
        self.units += 3;
        let (m1, d1, m2, d2) = (i.ad - i.an * q, q * i.ad, q * i.bn - i.bd, q * i.bd);
        let lnum = m1 * d2 + m2 * d1; let lden = d1 * d2;
        let s = if m1 * d2 <= m2 * d1 { (m1, d1, m2, d2) } else { (m2, d2, m1, d1) };
        let a = (n - 2) * s.2 * lden; let b = 2 * lnum * s.3;
        if lnum * s.1 <= (n - 2) * s.0 * lden && b + 1 <= a { Some(dv(s.1, n * s.0).max(dv((n - 2) * s.3 * lden, n * (a - b)))) } else { None }
    }
    fn opts(&mut self, g: &[Iv]) -> Vec<Vec<(Nn, Nn)>> {
        let mut v = vec![];
        for q in self.plo..self.n { for i in g { if let Some(w) = self.witb(q, i) { v.push((q, w)); break; } } }
        let join = |a: (Nn, Nn), b: (Nn, Nn)| (lcm(a.0, b.0), a.1.min(b.1));
        let mut o: Vec<Vec<(Nn, Nn)>> = v.iter().map(|&a| vec![a]).collect();
        let l = v.len();
        if self.has_pt(g, self.n) { for x in 0..l { for y in x + 1..l { let (a, b) = (v[x], v[y]); o.push(vec![join(a, b), (lcm(a.0, self.n), a.1), (lcm(b.0, self.n), b.1)]); } } }
        for x in 0..l { for y in x + 1..l { for z in y + 1..l { let (a, b, c) = (v[x], v[y], v[z]); o.push(vec![join(a, b), join(a, c), join(b, c)]); } } }
        self.units += 2 * o.len() as u64;
        o
    }
    fn dcount(wmin: Nn, d: (Nn, Nn)) -> Nn { if wmin <= d.1 { (dv(d.1, d.0) + 1).saturating_sub(dv(wmin + d.0 - 1, d.0)) } else { 0 } }
    fn wbranch(&mut self, wmin: Nn, g: &[Iv], d: (Nn, Nn)) -> bool {
        if d.0 == 0 { return false; }
        let (a, b) = Self::mults(d.0, wmin, d.1 + 1);
        for x in a..b { let w = x * d.0; if self.lazy_at(0, w, wmin, g) { continue; } let g2 = self.good_l(w, g); if !self.leaf(wmin, &g2) { return false; } }
        true
    }
    fn lp(&mut self, s: Nn, hi: Nn, g: &[Iv], r: usize, mut f: Nn, mut w: Nn) -> bool {
        loop {
            if hi <= w { return true; }
            if f == 0 { return false; }
            f -= 1;
            match self.skip(s, w, g) {
                Some(b) => w = b.max(w) + 1,
                None => { if !self.child(s, r, w, g) { return false; } w += 1; }
            }
        }
    }
    // child of a node with r speeds
    fn child(&mut self, _s: Nn, r: usize, w: Nn, g: &[Iv]) -> bool { let g2 = self.good_l(w, g); self.units += 2; self.run(r - 1, w, &g2) }
    fn sorted(&mut self, r: usize, wmin: Nn, g: &[Iv]) -> bool {
        self.units += 1 + g.len() as u64 / 2;
        let j = match longest(g) { None => return false, Some(j) => j };
        if j.ln() == 0 { return false; }
        let top = self.thr(r as Nn - 1, j.ln(), j.ld());
        self.lp(r as Nn - 2, top, g, r, top.saturating_sub(wmin), wmin)
    }
    fn run(&mut self, r: usize, wmin: Nn, g: &[Iv]) -> bool {
        match r {
            0 => false,
            1 => self.leaf(wmin, g),
            2 => {
                let o = self.opts(g);
                let mut best: Option<(Nn, usize)> = None;
                for (ix, x) in o.iter().enumerate() { let c: Nn = x.iter().map(|&d| Self::dcount(wmin, d)).sum(); match best { Some((b, _)) if b <= c => {} _ => best = Some((c, ix)) } }
                match best {
                    Some((c, ix)) => {
                        let cand = match longest(g) { None => 0, Some(j) => self.thr(1, j.ln(), j.ld()).saturating_sub(wmin) };
                        if cand <= c { self.sorted(2, wmin, g) } else { let opt = o[ix].clone(); opt.iter().all(|&d| self.wbranch(wmin, g, d)) }
                    }
                    None => self.sorted(2, wmin, g),
                }
            }
            _ => self.sorted(r, wmin, g),
        }
    }
}
fn longest(g: &[Iv]) -> Option<Iv> {
    let mut it = g.iter(); let mut b = *it.next()?;
    for j in it { if !(j.ln() * b.ld() <= b.ln() * j.ld()) { b = *j } }
    Some(b)
}

struct Em { k: usize, m: Nn, budget: u64, permod: u64, dir: String, ctr: usize, mod_ix: usize, text: String, mc: u64,
    deps: std::collections::BTreeSet<usize>, owner: std::collections::HashMap<String, usize>, mods: Vec<(String, u64)> }
impl Em {
    fn flush(&mut self) {
        if self.text.is_empty() { return; }
        let name = format!("FinC6x{:04}", self.mod_ix);
        let mut im = String::from("import LRSpectrumFull.J6.Mix\n");
        for d in &self.deps { im += &format!("import LRSpectrumFull.J6.FinC6x{:04}\n", d) }
        let f = format!("/- Generated by code/gen/j6_split.rs. J(6) split check, part {}. -/\n{}\nnamespace LRSpectrumFull.J6\n\nopen LRSpectrumFull.J3 LRSpectrumFull.J56\n\n{}\nend LRSpectrumFull.J6\n", self.mod_ix, im, self.text);
        std::fs::write(format!("{}/{}.lean", self.dir, name), f).unwrap();
        self.mods.push((name, self.mc)); self.text.clear(); self.mc = 0; self.mod_ix += 1; self.deps.clear();
    }
    fn push(&mut self, cost: u64, stmt: String, proof: String) -> String {
        if self.mc + cost > self.permod && !self.text.is_empty() { self.flush(); }
        self.ctr += 1;
        let name = format!("g{}m{}n{}", self.k, self.m, self.ctr);
        for tok in proof.split(|c: char| !c.is_alphanumeric()) { if let Some(&o) = self.owner.get(tok) { if o != self.mod_ix { self.deps.insert(o); } } }
        self.owner.insert(name.clone(), self.mod_ix);
        self.text += &format!("theorem {} : {} :=\n  {}\n\n", name, stmt, proof);
        self.mc += cost; name
    }
}
// returns the name of a theorem `Sem N r wmin G`; hv is a term proving AllValid G
fn node(c: &mut Cx, e: &mut Em, r: usize, wmin: Nn, g: &[Iv], ge: &str, hv: &str) -> String {
    let n = c.n; let plo = c.plo;
    let u0 = c.units;
    let ok = c.run(r, wmin, g);
    let cost = c.units - u0;
    assert!(ok, "run fails m={} r={} wmin={}", e.m, r, wmin);
    if cost <= e.budget {
        return e.push(cost, format!("Sem {} {} {} ({})", n, r, wmin, ge),
            format!("run_sound (plo := {}) (by omega) {} {} _ (by omega) (by omega) (by omega)\n    ({}) (by decide +kernel)", plo, r, wmin, hv));
    }
    assert!(r >= 2, "leaf over budget {} m={}", cost, e.m);
    let s = r as Nn - 2;
    let j = longest(g).unwrap(); let top = c.thr(r as Nn - 1, j.ln(), j.ld());
    let mut parts: Vec<(Nn, Nn, String)> = vec![];
    let mut w = wmin; let mut lo = wmin; let mut acc = 0u64;
    macro_rules! close { ($hi:expr) => { if $hi > lo {
        let nm = e.push(acc, format!("Cov {} {} ({}) {} {}", n, r - 1, ge, lo, $hi),
            format!("cov_chunk (plo := {}) (s := {}) (by omega) (by omega)\n    ({}) (by omega) (by decide +kernel)", plo, s, hv));
        parts.push((lo, $hi, nm)); #[allow(unused_assignments)] { lo = $hi; acc = 0; } } } }
    while w < top {
        let u1 = c.units;
        let (next, deep) = match c.skip(s, w, g) {
            Some(b) => (b.max(w) + 1, false),
            None => { let g2 = c.good_l(w, g); assert!(c.run(r - 1, w, &g2), "child fails m={} w={}", e.m, w); (w + 1, c.units - u1 > e.budget) }
        };
        let step = c.units - u1 + 1;
        if deep {
            close!(w);
            let g2 = c.good_l(w, g);
            let ge2 = format!("goodL {} {} ({})", n, w, ge);
            let hv2 = format!("goodL_valid (N := {}) (w := {}) (by omega) (by omega) ({})", n, w, hv);
            let ch = node(c, e, r - 1, w, &g2, &ge2, &hv2);
            let nm = e.push(1, format!("Cov {} {} ({}) {} {}", n, r - 1, ge, w, w + 1),
                format!("cov_single (by omega) (by omega)\n    ({}) {}", hv, ch));
            parts.push((w, w + 1, nm)); lo = w + 1; acc = 0;
        } else {
            if acc + step > e.budget { close!(w); }
            acc += step;
        }
        w = next;
    }
    close!(w);
    let mut cur = parts[0].2.clone();
    for p in parts.iter().skip(1) { cur = e.push(1, format!("Cov {} {} ({}) {} {}", n, r - 1, ge, wmin, p.1), format!("cov_append {} {}", cur, p.2)); }
    let hi = parts.last().unwrap().1;
    e.push(2, format!("Sem {} {} {} ({})", n, r, wmin, ge),
        format!("sem_node (hi := {}) (by omega) ({})\n    (by decide +kernel) {}", hi, hv, cur))
}
impl Cx {
    fn uncov(&self, c: Nn, t: Nn, a: Nn, w: Nn, p: &Iv) -> bool {
        let n = self.n;
        p.ln() != 0 && 2 * n.saturating_sub(2) * p.ld() * (a * (t + 1) + c * w) + 1 <= p.ln() * n.saturating_sub(2 * (a + c)) * n * w * (t + 1)
    }
    fn topc(&self, c: Nn, t: Nn, a: Nn, j: &Iv) -> Nn {
        let n = self.n;
        let l = j.ln() * n.saturating_sub(2 * (a + c)) * n * (t + 1); let s = 2 * c * n.saturating_sub(2) * j.ld();
        if l <= s { t + 1 } else { (2 * n.saturating_sub(2) * a * (t + 1) * j.ld() / (l - s) + 1).min(t + 1) }
    }
    fn skipc(&mut self, c: Nn, t: Nn, k: Nn, w: Nn, g: &[Iv]) -> Option<Nn> {
        for i in g { let (a, b) = Self::zr(w, i); for z in a..b { if let Some(p) = self.piece(w, i, z) { if self.uncov(c, t, k, w, &p) {
            return Some(dv(((z + 1) * self.n - 1) * p.bd, self.n * p.bn)); } } } }
        None
    }
    fn runc(&mut self, c: usize, t: Nn, k: usize, wmin: Nn, g: &[Iv]) -> bool {
        if k == 0 { return self.run(c, t + 1, g); }
        self.units += 1 + g.len() as u64 / 2;
        let j = match longest(g) { None => return false, Some(j) => j };
        if j.ln() == 0 { return false; }
        let top = self.topc(c as Nn, t, k as Nn, &j);
        if !(t + 1 <= top || self.uncov(c as Nn, t, k as Nn, top, &j)) { return false; }
        let mut w = wmin; let mut f = top.saturating_sub(wmin);
        loop {
            if top <= w { return true; }
            if f == 0 { return false; }
            f -= 1;
            match self.skipc(c as Nn, t, k as Nn - 1, w, g) {
                Some(b) => w = b.max(w) + 1,
                None => { let g2 = self.good_l(w, g); self.units += 2; if !self.runc(c, t, k - 1, w, &g2) { return false; } w += 1; }
            }
        }
    }
}
// returns the name of a theorem `SemC n c T k wmin G`
fn nodec(cx: &mut Cx, e: &mut Em, c: usize, t: Nn, k: usize, wmin: Nn, g: &[Iv], ge: &str, hv: &str) -> String {
    let n = cx.n; let plo = cx.plo;
    let u0 = cx.units;
    assert!(cx.runc(c, t, k, wmin, g), "runc fails m={} c={} k={} wmin={}", e.m, c, k, wmin);
    let cost = cx.units - u0;
    let stmt = format!("SemC {} {} {} {} {} ({})", n, c, t, k, wmin, ge);
    if cost <= e.budget {
        return e.push(cost, stmt, format!("runC_sound (plo := {}) (by omega) (by omega) {} {} _ (by omega) (by omega)\n    ({}) (by decide +kernel)", plo, k, wmin, hv));
    }
    if k == 0 {
        let ch = node(cx, e, c, t + 1, g, ge, hv);
        return e.push(1, stmt, format!("semC_zero {}", ch));
    }
    let kk = k - 1;
    let j = longest(g).unwrap(); let top = cx.topc(c as Nn, t, k as Nn, &j);
    let mut parts: Vec<(Nn, Nn, String)> = vec![];
    let mut w = wmin; let mut lo = wmin; let mut acc = 0u64;
    macro_rules! close { ($hi:expr) => { if $hi > lo {
        let nm = e.push(acc, format!("CovC {} {} {} {} ({}) {} {}", n, c, t, kk, ge, lo, $hi),
            format!("covC_chunk (plo := {}) (by omega) (by omega) (by omega)\n    ({}) (by omega) (by decide +kernel)", plo, hv));
        parts.push((lo, $hi, nm)); #[allow(unused_assignments)] { lo = $hi; acc = 0; } } } }
    while w < top {
        let u1 = cx.units;
        let (next, deep) = match cx.skipc(c as Nn, t, kk as Nn, w, g) {
            Some(b) => (b.max(w) + 1, false),
            None => { let g2 = cx.good_l(w, g); assert!(cx.runc(c, t, kk, w, &g2), "child fails m={} w={}", e.m, w); (w + 1, cx.units - u1 > e.budget) }
        };
        let step = cx.units - u1 + 1;
        if deep {
            close!(w);
            let g2 = cx.good_l(w, g);
            let ge2 = format!("goodL {} {} ({})", n, w, ge);
            let hv2 = format!("goodL_valid (N := {}) (w := {}) (by omega) (by omega) ({})", n, w, hv);
            let ch = nodec(cx, e, c, t, kk, w, &g2, &ge2, &hv2);
            let nm = e.push(1, format!("CovC {} {} {} {} ({}) {} {}", n, c, t, kk, ge, w, w + 1),
                format!("covC_single (by omega) (by omega)\n    ({}) {}", hv, ch));
            parts.push((w, w + 1, nm)); lo = w + 1; acc = 0;
        } else {
            if acc + step > e.budget { close!(w); }
            acc += step;
        }
        w = next;
    }
    close!(w);
    if parts.is_empty() { parts.push((wmin, wmin, { e.push(1, format!("CovC {} {} {} {} ({}) {} {}", n, c, t, kk, ge, wmin, wmin), "fun w a b => absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _)".to_string()) })); }
    let mut cur = parts[0].2.clone();
    for p in parts.iter().skip(1) { cur = e.push(1, format!("CovC {} {} {} {} ({}) {} {}", n, c, t, kk, ge, wmin, p.1), format!("covC_append {} {}", cur, p.2)); }
    let hi = parts.last().unwrap().1;
    e.push(2, stmt, format!("semC_node (hi := {}) (by omega) ({}) (by omega)\n    (by decide +kernel) {}", hi, hv, cur))
}
// usage: gen6c SPEC BUDGET PERMOD OUTDIR|- [SHIFT]   SPEC = comma list of mlo-mhi:c , processed in order
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let budget: u64 = a[2].parse().unwrap(); let permod: u64 = a[3].parse().unwrap(); let dir = a[4].clone();
    let shift: Nn = a.get(5).map(|x| x.parse().unwrap()).unwrap_or(0);
    let mut e = Em { k: 6, m: 0, budget, permod, dir: dir.clone(), ctr: 0, mod_ix: 0, text: String::new(), mc: 0, deps: Default::default(), owner: Default::default(), mods: vec![] };
    let mut total = 0u64; let mut tops: Vec<(Nn, usize, String)> = vec![]; let mut nf = 0;
    let mut ctrs: std::collections::HashMap<Nn, usize> = Default::default();
    for item in a[1].split(',') {
        let (r, cs) = item.split_once(':').unwrap(); let c: usize = cs.parse().unwrap();
        let (l, h) = r.split_once('-').unwrap(); let lo: Nn = l.parse().unwrap(); let hi: Nn = h.parse().unwrap();
        let mut sub = 0u64; let mut subf = 0;
        for m in lo..=hi {
            let n = m + 7 - shift; let t = m * (m + 5) / 6; let k = 6 - c;
            let g = vec![Iv { an: 1, ad: n, bn: n - 1, bd: m * n }];
            let mut cx = Cx { n, plo: m + 1, units: 0 };
            let ok = cx.runc(c, t, k, m + 1, &g);
            total += cx.units; sub += cx.units; if !ok { nf += 1; subf += 1; }
            if dir == "-" { println!("m={} c={} units={} ok={}", m, c, cx.units, ok); continue; }
            assert!(ok);
            e.m = m; e.ctr = *ctrs.get(&m).unwrap_or(&0);
            let nm = nodec(&mut cx, &mut e, c, t, k, m + 1, &g, &format!("window 6 {}", m), "window_valid (by omega) (by omega)");
            ctrs.insert(m, e.ctr);
            tops.push((m, c, nm));
        }
        println!("SUB {} units={} failed={}", item, sub, subf);
    }
    println!("TOTAL spec={} shift={} units={} failed={}", a[1], shift, total, nf);
    if dir == "-" { return; }
    e.flush();
    let mut s = 0; for (nm, c) in &e.mods { println!("MOD {} {}", nm, c); s += c; }
    println!("modules={} emitted_units={}", e.mods.len(), s);
    let mut all = String::from("/- Generated by code/gen/j6_split.rs: all split checks. -/\nimport LRSpectrumFull.J6.SplitC\n");
    for (nm, _) in &e.mods { all += &format!("import LRSpectrumFull.J6.{}\n", nm) }
    all += "\nnamespace LRSpectrumFull.J6\n\nopen LRSpectrumFull.J3 LRSpectrumFull.J56\n\n";
    for (m, c, t) in &tops { all += &format!("theorem p6m{m}c{c} : Part {m} {c} :=\n  part_of_semC (by norm_num) (by norm_num) (by norm_num) (by norm_num) {t}\n\n") }
    // ranges, one theorem per spec item
    for item in a[1].split(',') {
        let (r, cs) = item.split_once(':').unwrap(); let (l, h) = r.split_once('-').unwrap();
        all += &format!("theorem part{cs}_{l}_{h} (m : \u{2115}) (h1 : {l} \u{2264} m) (h2 : m \u{2264} {h}) : Part m {cs} := by\n  interval_cases m\n");
        let lo: Nn = l.parse().unwrap(); let hi: Nn = h.parse().unwrap();
        for m in lo..=hi { all += &format!("  \u{b7} exact p6m{m}c{cs}\n") }
        all += "\n";
    }
    all += "end LRSpectrumFull.J6\n";
    std::fs::write(format!("{}/FinSplit6.lean", dir), all).unwrap();
}
