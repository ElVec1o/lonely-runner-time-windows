// Mirror of LRSpectrumFull/J7/Kernel.lean (u128, overflow checked) and generator of the J7 modules.
// usage: gen7 MLO MHI BUDGET PERMOD OUTDIR|- [SHIFT] [TAG]
//   OUTDIR "-" = count only.  SHIFT 1 = wrong level (N = m+7), count only.
// cost unit "ops" = pieceK calls (good set + search + leaf).  BUDGET/PERMOD are in ops.
use std::fmt::Write as _;
type Nn = u128;
#[derive(Clone, Copy)] struct Iv { an: Nn, ad: Nn, bn: Nn, bd: Nn }
impl Iv { fn ln(&self) -> Nn { (self.bn * self.ad).saturating_sub(self.an * self.bd) } fn ld(&self) -> Nn { self.ad * self.bd } }
fn gcd(a: Nn, b: Nn) -> Nn { if b == 0 { a } else { gcd(b, a % b) } }
fn dv(a: Nn, b: Nn) -> Nn { if b == 0 { 0 } else { a / b } }
fn c1(n: Nn, s: Nn) -> Nn { if s == 0 { 2 } else { 2 * (s + 1) * n.saturating_sub(2) } }
fn c2(n: Nn, s: Nn) -> Nn { if s == 0 { n } else { n * n.saturating_sub(2 * (s + 1)) } }
fn thr(n: Nn, s: Nn, i: &Iv) -> Nn { dv(c1(n, s) * i.ld(), c2(n, s) * i.ln()) + 1 }
fn longest(g: &[Iv]) -> Option<Iv> {
    let mut it = g.iter(); let mut b = *it.next()?;
    for j in it { if !(j.ln() * b.ld() <= b.ln() * j.ld()) { b = *j } }
    Some(b)
}
#[derive(Default, Clone, Copy)] struct St { good: u64, search: u64, leaf: u64, ptest: u64, steps: u64, nodes: u64, leaves: u64, bits: u32 }
struct Cx { n: Nn, plo: Nn, st: St }
impl Cx {
    fn ops(&self) -> u64 { self.st.good + self.st.search + self.st.leaf }
    fn piece(&mut self, nw: Nn, i: &Iv, z: Nn) -> Option<Iv> {
        let n = self.n; let a = z * n + 1; let b = a + (n - 2);
        let l = a * i.ad <= i.an * nw; let r = i.bn * nw <= b * i.bd;
        let (pn, pd) = if l { (i.an, i.ad) } else { (a, nw) };
        let (qn, qd) = if r { (i.bn, i.bd) } else { (b, nw) };
        let x = pn * qd; let y = qn * pd;
        let bt = 128 - x.max(y).leading_zeros(); if bt > self.st.bits { self.st.bits = bt }
        if x <= y { Some(Iv { an: pn, ad: pd, bn: qn, bd: qd }) } else { None }
    }
    fn good(&mut self, w: Nn, g: &[Iv]) -> Vec<Iv> {
        let nw = self.n * w; let mut o = Vec::new();
        for i in g { let lo = dv(w * i.an, i.ad); let hi = dv(w * i.bn, i.bd) + 1; let mut z = lo; while z < hi { self.st.good += 1; if let Some(p) = self.piece(nw, i, z) { o.push(p) } z += 1; } }
        o
    }
    // 0 = no hit, else next w
    fn skip(&mut self, x: Nn, b: Nn, tmin: Nn, on: bool, l: &[(Nn, Iv)], w: Nn) -> Nn {
        if !(on && tmin <= w) { return 0; }
        let nw = self.n * w; let y = w * b;
        for (t, i) in l { self.st.ptest += 1; if *t <= w {
            let lo = dv(w * i.an, i.ad); let hi = dv(w * i.bn, i.bd) + 1; let mut z = lo;
            while z < hi { self.st.search += 1; if let Some(p) = self.piece(nw, i, z) {
                if x * p.ld() + 1 <= y * p.ln() { return dv(((z + 1) * self.n - 1) * p.bd, self.n * p.bn).max(w) + 1; } } z += 1; } } }
        0
    }
    fn any(&mut self, w: Nn, g: &[Iv]) -> bool {
        let nw = self.n * w;
        for i in g { let lo = dv(w * i.an, i.ad); let hi = dv(w * i.bn, i.bd) + 1; let mut z = lo; while z < hi { self.st.leaf += 1; if self.piece(nw, i, z).is_some() { return true; } z += 1; } }
        false
    }
    fn has(q: Nn, g: &[Iv]) -> bool { g.iter().any(|i| i.an * q <= i.ad && i.bd <= q * i.bn) }
    fn leaf(&mut self, wmin: Nn, g: &[Iv]) -> bool {
        self.st.leaves += 1;
        let j = match longest(g) { None => return false, Some(j) => j };
        if j.ln() == 0 { return false; }
        let top = thr(self.n, 0, &j);
        if top <= wmin { return true; }
        let mut m = 1; for q in self.plo..self.n + 1 { if Self::has(q, g) { m = m / gcd(m, q) * q } }
        if m == 0 { return false; }
        let a = (wmin + m - 1) / m; let b = (top + m - 1) / m;
        let mut x = a; while x < b { if !self.any(x * m, g) { return false; } x += 1; }
        true
    }
    // the loop over [lo, hi) with s+1 further speeds
    fn setup(&self, s: Nn, j: &Iv, g: &[Iv]) -> (Nn, Nn, Nn, bool, Vec<(Nn, Iv)>) {
        let (x, b) = (c1(self.n, s), c2(self.n, s));
        let l = g.iter().filter(|i| i.ln() != 0).map(|i| (dv(x * i.ld(), b * i.ln()) + 1, *i)).collect();
        (x, b, thr(self.n, s, j), x * self.n + 1 <= b * (self.n - 2), l)
    }
    fn sorted(&mut self, s: usize, wmin: Nn, g: &[Iv]) -> bool {
        self.st.nodes += 1;
        let j = match longest(g) { None => return false, Some(j) => j };
        if j.ln() == 0 { return false; }
        let hi = thr(self.n, s as Nn + 1, &j);
        let (x, b, tmin, on, l) = self.setup(s as Nn, &j, g);
        let mut w = wmin;
        while w < hi {
            self.st.steps += 1;
            let r = self.skip(x, b, tmin, on, &l, w);
            if r == 0 { let g2 = self.good(w, g); if !self.run(s + 1, w, &g2) { return false; } w += 1; } else { w = r }
        }
        true
    }
    fn run(&mut self, r: usize, wmin: Nn, g: &[Iv]) -> bool {
        match r { 0 => false, 1 => self.leaf(wmin, g), _ => self.sorted(r - 2, wmin, g) }
    }
}

struct Em { m: Nn, budget: u64, permod: u64, dir: String, tag: String, ctr: usize, ix: usize, text: String, mc: u64, deps_used: Vec<usize>, pend: Vec<usize>, pdeps: std::collections::BTreeSet<usize>, pcount: usize, part: usize, asmmax: usize, parts_written: Vec<String>, asmsrc: usize, mods: Vec<(String, u64)>, asm: String, maxchunk: u64 }
impl Em {
    fn flush(&mut self) {
        if self.text.is_empty() { return; }
        let name = format!("D{}{:04}", self.tag, self.ix);
        let f = format!("/- Generated by code/j7/gen7.rs: pure checks, no Mathlib. -/\nimport LRSpectrumFull.J7.Kernel\n\nset_option maxRecDepth 100000\n\nnamespace LRSpectrumFull.J7\n\n{}end LRSpectrumFull.J7\n", self.text);
        std::fs::write(format!("{}/{}.lean", self.dir, name), f).unwrap();
        self.mods.push((name, self.mc)); self.text.clear(); self.mc = 0; self.ix += 1;
    }
    // a pure (data) fact
    fn data(&mut self, cost: u64, stmt: String) -> String {
        if self.mc + cost > self.permod && !self.text.is_empty() { self.flush(); }
        self.ctr += 1; let name = format!("d{}m{}n{}", self.tag, self.m, self.ctr);
        write!(self.text, "theorem {} : {} = true := by decide +kernel\n\n", name, stmt).unwrap();
        self.mc += cost; if cost > self.maxchunk { self.maxchunk = cost }
        self.pend.push(self.ix);
        name
    }
    fn asm_header(&self) -> String {
        let mut f = String::from("/- Generated by code/j7/gen7.rs: assembly. -/\nimport LRSpectrumFull.J7.Sound\n");
        if self.part > 0 { writeln!(f, "import LRSpectrumFull.J7.A{}{:02}p{:03}", self.tag, self.m, self.part - 1).unwrap() }
        for d in &self.pdeps { writeln!(f, "import LRSpectrumFull.J7.D{}{:04}", self.tag, d).unwrap() }
        f.push_str("\nset_option maxRecDepth 100000\n\nnamespace LRSpectrumFull.J7\n\nopen LRSpectrumFull.J56\n\n"); f
    }
    fn close_part(&mut self) {
        let mut f = self.asm_header(); f.push_str(&self.asm); f.push_str("end LRSpectrumFull.J7\n");
        let name = format!("A{}{:02}p{:03}", self.tag, self.m, self.part);
        self.asmsrc += f.len(); std::fs::write(format!("{}/{}.lean", self.dir, name), f).unwrap();
        self.parts_written.push(name); self.part += 1; self.pcount = 0; self.asm.clear(); self.pdeps.clear();
    }
    fn glue(&mut self, stmt: String, proof: String) -> String {
        if self.pcount >= self.asmmax { self.close_part(); }
        self.pcount += 1;
        for d in self.pend.drain(..) { self.pdeps.insert(d); }
        self.ctr += 1; let name = format!("a{}m{}n{}", self.tag, self.m, self.ctr);
        write!(self.asm, "theorem {} : {} :=\n  {}\n\n", name, stmt, proof).unwrap();
        name
    }
}
fn plist(p: &[Nn]) -> String { format!("[{}]", p.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")) }
// returns the name of a glue theorem `Sem N r wmin (node m path)`
fn node(c: &mut Cx, e: &mut Em, path: &mut Vec<Nn>, r: usize, wmin: Nn, g: &[Iv]) -> String {
    let (n, plo, m) = (c.n, c.plo, e.m);
    let u0 = c.ops();
    let st0 = c.st; assert!(c.run(r, wmin, g), "run fails m={} r={} wmin={}", m, r, wmin);
    let cost = c.ops() - u0;
    let sem = format!("Sem {} {} {} (node {} {})", n, r, wmin, m, plist(path));
    if cost <= e.budget {
        let d = e.data(cost + 1, format!("subK {} {} {} (windowK 7 {}) {} {}", n, plo, plist(path), m, r, wmin));
        return e.glue(sem, format!("sem_subK rfl (by omega) (by decide) (by omega) (by omega) (by omega) {}", d));
    }
    c.st = st0; // recount while splitting
    assert!(r >= 2, "leaf over budget {} m={}", cost, m);
    let s = r - 2;
    let j = longest(g).unwrap(); let top = thr(n, s as Nn + 1, &j);
    let (x, b, tmin, on, l) = c.setup(s as Nn, &j, g);
    let mut parts: Vec<(Nn, Nn, String)> = Vec::new();
    let (mut w, mut lo, mut acc) = (wmin, wmin, 0u64);
    macro_rules! close { ($hi:expr) => {{ let h: Nn = $hi; if h > lo {
        let d = e.data(acc + 1, format!("chunkK {} {} {} (windowK 7 {}) {} {} {}", n, plo, plist(path), m, s, lo, h));
        let a = e.glue(format!("Cov {} {} (node {} {}) {} {}", n, s + 1, m, plist(path), lo, h),
            format!("cov_chunkK (plo := {}) rfl (by omega) (by decide) (by omega) (by omega) (by omega) {}", plo, d));
        parts.push((lo, h, a)); lo = h; acc = 0; } }}; }
    while w < top {
        let u1 = c.ops(); let save = c.st;
        let nx = c.skip(x, b, tmin, on, &l, w);
        let mut deep = None;
        let next = if nx == 0 {
            let g2 = c.good(w, g); assert!(c.run(s + 1, w, &g2), "child fails m={} w={}", m, w);
            if c.ops() - u1 > e.budget { deep = Some(g2); }
            w + 1
        } else { nx };
        let step = c.ops() - u1;
        if let Some(g2) = deep {
            c.st = save; let _ = c.skip(x, b, tmin, on, &l, w); let _ = c.good(w, g);
            close!(w);
            path.push(w);
            let ch = node(c, e, path, s + 1, w, &g2);
            path.pop();
            let a = e.glue(format!("Cov {} {} (node {} {}) {} {}", n, s + 1, m, plist(path), w, w + 1),
                format!("cov_singleK (p := {}) rfl (by omega) (by decide) (by omega) {}", plist(path), ch));
            parts.push((w, w + 1, a)); lo = w + 1; acc = 0;
        } else {
            if acc + step > e.budget { close!(w); }
            acc += step;
        }
        w = next;
    }
    close!(w);
    assert!(!parts.is_empty(), "empty range");
    let mut cur = parts[0].2.clone();
    for p in parts.iter().skip(1) { cur = e.glue(format!("Cov {} {} (node {} {}) {} {}", n, s + 1, m, plist(path), wmin, p.1), format!("cov_append {} {}", cur, p.2)); }
    let hi = parts.last().unwrap().1;
    let gd = e.data(1, format!("guardK {} {} (windowK 7 {}) {} {}", n, plist(path), m, s, hi));
    e.glue(sem, format!("sem_nodeK (hi := {}) rfl (by omega) (by decide) (by omega) {} {}", hi, gd, cur))
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (lo, hi): (Nn, Nn) = (a[1].parse().unwrap(), a[2].parse().unwrap());
    let (budget, permod): (u64, u64) = (a[3].parse().unwrap(), a[4].parse().unwrap());
    let dir = a[5].clone();
    let shift: Nn = a.get(6).map(|x| x.parse().unwrap()).unwrap_or(0);
    let tag = a.get(7).cloned().unwrap_or_else(|| "x".into());
    let mut e = Em { m: 0, budget, permod, dir: dir.clone(), tag: tag.clone(), ctr: 0, ix: 0, text: String::new(), mc: 0, deps_used: Vec::new(), pend: Vec::new(), pdeps: Default::default(), pcount: 0, part: 0, asmmax: std::env::var("ASMMAX").ok().and_then(|x| x.parse().ok()).unwrap_or(500), parts_written: Vec::new(), asmsrc: 0, mods: Vec::new(), asm: String::new(), maxchunk: 0 };
    let (mut total, mut nf) = (0u64, 0);
    let mut asm_mods: Vec<(Nn, String)> = Vec::new();
    let mut src = 0usize;
    for m in lo..=hi {
        let n = m + 8 - shift;
        let g = vec![Iv { an: 1, ad: n, bn: n - 1, bd: m * n }];
        let mut c = Cx { n, plo: m + 1, st: St::default() };
        if dir == "-" {
            let ok = c.run(7, m + 1, &g); let s = c.st; total += c.ops(); if !ok { nf += 1 }
            println!("m={} ok={} ops={} good={} search={} leafops={} ptest={} steps={} nodes={} leaves={} maxbits={}", m, ok, c.ops(), s.good, s.search, s.leaf, s.ptest, s.steps, s.nodes, s.leaves, s.bits);
            use std::io::Write; std::io::stdout().flush().unwrap();
            continue;
        }
        assert!(shift == 0);
        e.m = m; e.ctr = 0; e.asm.clear(); e.pend.clear(); e.pdeps.clear(); e.pcount = 0; e.part = 0;
        let mut path = Vec::new();
        let root = node(&mut c, &mut e, &mut path, 7, m + 1, &g);
        total += c.ops();
        e.flush(); // one m never shares a data module with the next
        let mut f = e.asm_header(); f.push_str(&e.asm);
        write!(f, "theorem jat7_{}_{} (w : Fin 7 \u{2192} \u{2115}) (hw : \u{2200} i, 0 < w i) : LRSpectrumFull.J9.JAt 7 {} w :=\n  jat7_of_root rfl (by omega) {} w hw\n\nend LRSpectrumFull.J7\n", tag, m, m, root).unwrap();
        let name = format!("M{}{:02}", tag, m);
        src += f.len();
        std::fs::write(format!("{}/{}.lean", dir, name), f).unwrap();
        asm_mods.push((m, name));
    }
    println!("TOTAL m={}..{} shift={} ops={} failed_m={}", lo, hi, shift, total, nf);
    if dir == "-" { return; }
    let mut sum = 0; for (nm, c) in &e.mods { println!("MOD {} {}", nm, c); sum += c; src += std::fs::metadata(format!("{}/{}.lean", dir, nm)).unwrap().len() as usize; }
    println!("asmparts={} asmpartbytes={}", e.parts_written.len(), e.asmsrc);
    println!("datamodules={} asmmodules={} ops_in_modules={} maxchunk={} sourcebytes={}", e.mods.len(), asm_mods.len(), sum, e.maxchunk, src);
    let mut all = String::from("/- Generated by code/j7/gen7.rs: all checked m. -/\n");
    for (_, nm) in &asm_mods { writeln!(all, "import LRSpectrumFull.J7.{}", nm).unwrap() }
    write!(all, "\nnamespace LRSpectrumFull.J7\n\ntheorem jat7_{tag}_range (m : \u{2115}) (h1 : {lo} \u{2264} m) (h2 : m \u{2264} {hi}) (w : Fin 7 \u{2192} \u{2115}) (hw : \u{2200} i, 0 < w i) :\n    LRSpectrumFull.J9.JAt 7 m w := by\n  interval_cases m\n").unwrap();
    for (m, _) in &asm_mods { writeln!(all, "  \u{b7} exact jat7_{}_{} w hw", tag, m).unwrap() }
    all.push_str("\nend LRSpectrumFull.J7\n");
    std::fs::write(format!("{}/All{}.lean", dir, tag), all).unwrap();
}
