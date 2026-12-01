// window_prune_b.rs: second implementation of the search of window_prune_a.rs, in integer arithmetic
// (u128, overflow checks on): closed intervals with unreduced natural endpoints; the measure rules use integers
// scaled by 2^S, lengths rounded down and capacities rounded up. It was written from the same written list of rules,
// by the same AI session as the first program; the later correction to one measure rule was made in both together.
// usage: window_prune_b K MLO MHI SHIFT BUG sharp   BUG in {none,bugW,bugD,bugM} (planted defects)
type Nn = u128;
#[derive(Clone, Copy, Debug)]
struct Iv { an: Nn, ad: Nn, bn: Nn, bd: Nn }
impl Iv {
    fn ln(&self) -> Nn { self.bn * self.ad - self.an * self.bd }
    fn ld(&self) -> Nn { self.ad * self.bd }
}
const S: u32 = 60;
fn gcd(a: Nn, b: Nn) -> Nn { if b == 0 { a } else { gcd(b, a % b) } }
fn lcm(a: Nn, b: Nn) -> Nn { a / gcd(a, b) * b }
fn cdiv(a: Nn, b: Nn) -> Nn { (a + b - 1) / b }

struct Cx { sh: Nn, k: usize, m: Nn, n: Nn, t: Nn, bug: u8, calls: u64, units: u64, fails: u64, shown: u64 }

fn piece(c: &Cx, w: Nn, i: &Iv, z: Nn) -> Option<Iv> {
    let nw = c.n * w;
    let lo = z * c.n + 1; let hi = (z + 1) * c.n - 1;
    let (pa, pd) = if lo * i.ad <= i.an * nw { (i.an, i.ad) } else { (lo, nw) };
    let (qa, qd) = if i.bn * nw <= hi * i.bd { (i.bn, i.bd) } else { (hi, nw) };
    if pa * qd <= qa * pd { Some(Iv { an: pa, ad: pd, bn: qa, bd: qd }) } else { None }
}
fn zrange(w: Nn, i: &Iv) -> (Nn, Nn) { ((w * i.an / i.ad).saturating_sub(1), w * i.bn / i.bd + 1) }
fn good_all(c: &mut Cx, w: Nn, g: &[Iv]) -> Vec<Iv> {
    let mut o = Vec::new();
    for i in g { let (a, b) = zrange(w, i); for z in a..=b { c.units += 1; if let Some(p) = piece(c, w, i, z) { o.push(p); } } }
    o
}
// bound for the smallest of r remaining speeds on a piece of length ln/ld (length bound and connectedness)
fn bnd(c: &Cx, r: usize, ln: Nn, ld: Nn) -> Option<Nn> {
    if ln == 0 { return None; }
    let r = r as Nn;
    if r == 1 { return Some(2 * ld / (c.n * ln) + 1); }
    if c.n <= 2 * r { return None; }
    Some(2 * r * (c.n + 2 - c.sh) * ld / (c.n * (c.n - 2 * r) * ln) + 1)
}
fn longest(g: &[Iv]) -> Option<Iv> {
    let mut b: Option<Iv> = None;
    for i in g { match b { None => b = Some(*i), Some(j) => if i.ln() * j.ld() > j.ln() * i.ld() { b = Some(*i) } } }
    b
}
fn has_pt(g: &[Iv], q: Nn) -> Option<Iv> { g.iter().copied().find(|i| i.an * q <= i.ad && i.bd <= q * i.bn) }

// leaf: one speed >= wmin must not cover all of g
fn leaf(c: &mut Cx, wmin: Nn, g: &[Iv], path: &mut Vec<Nn>) -> bool {
    c.calls += 1;
    let j = match longest(g) { Some(j) => j, None => return false };
    let top = match bnd(c, 1, j.ln(), j.ld()) { Some(b) => b, None => { c.fails += 1; return false; } };
    let mut l: Nn = 1;
    for q in (c.m + 1)..=c.n { c.units += 1; if has_pt(g, q).is_some() { l = lcm(l, q); if l >= top { break; } } }
    if c.bug == 2 { l *= 2; }
    let mut w = cdiv(wmin, l) * l;
    let mut ok = true;
    while w < top {
        // good point for w somewhere in g
        let mut found = false;
        'o: for i in g { let (a, b) = zrange(w, i); for z in a..=b { c.units += 1; if piece(c, w, i, z).is_some() { found = true; break 'o; } } }
        if !found { ok = false; c.fails += 1; if c.shown < 4 { c.shown += 1; println!("FAIL m={} speeds={:?}+{}", c.m, path, w); } }
        w += l;
    }
    ok
}

fn scaled(ln: Nn, ld: Nn, up: bool) -> Nn { let x = ln << S; if up { cdiv(x, ld) } else { x / ld } }
// sum of lengths (down) and of complex capacities min(|X|, Bnd(|X|,wc)) (up)
fn meas(c: &Cx, g: &[Iv], wc: Nn) -> (Nn, Nn) {
    let mut tot = 0; let mut cap = 0;
    let extra = cdiv(2 * (c.n + 2 - c.sh) << S, c.n * c.n * wc);
    for i in g { let (ln, ld) = (i.ln(), i.ld()); tot += scaled(ln, ld, false);
        let b = cdiv(2 * ln << S, c.n * ld) + extra; let u = scaled(ln, ld, true); cap += if b < u { b } else { u }; }
    (tot, cap)
}

// WIT bound for the pivot 1/q (q<N) lying strictly inside a piece of g
fn wit(c: &Cx, g: &[Iv], q: Nn) -> Option<Nn> {
    if c.n < 11 || q >= c.n { return None; }
    let i = has_pt(g, q)?;
    if !(i.ad > q * i.an && q * i.bn > i.bd) { return None; }
    let (m1, d1) = (i.ad - q * i.an, q * i.ad);   // left half-width
    let (m2, d2) = (q * i.bn - i.bd, q * i.bd);   // right half-width
    let ((mn, dn), (mx, dx)) = if m1 * d2 <= m2 * d1 { ((m1, d1), (m2, d2)) } else { ((m2, d2), (m1, d1)) };
    // lam = m1/d1 + m2/d2
    let (lnum, lden) = (m1 * d2 + m2 * d1, d1 * d2);
    // lam <= (N-2) dmin
    if !(lnum * dn <= (c.n - 2) * mn * lden) { return None; }
    // e = dmax - 2 lam/(N-2) > 0 ; e = ((N-2) mx lden - 2 lnum dx) / ((N-2) dx lden)
    let a = (c.n - 2) * mx * lden; let b = 2 * lnum * dx;
    if a <= b { return None; }
    let (enum_, eden) = (a - b, (c.n - 2) * dx * lden);
    let w1 = dn / (c.n * mn); let w2 = eden / (c.n * enum_);
    let mut wb = if w1 > w2 { w1 } else { w2 };
    if c.bug == 1 { wb /= 2; }
    Some(wb)
}

fn node(c: &mut Cx, r: usize, wmin: Nn, g: &[Iv], path: &mut Vec<Nn>) -> bool {
    if r == 0 { return !g.is_empty(); }
    if r == 1 { return leaf(c, wmin, g, path); }
    c.calls += 1;
    let j = match longest(g) { Some(j) => j, None => return false };
    let top = match bnd(c, r, j.ln(), j.ld()) { Some(b) => b, None => { c.fails += 1; println!("NOBOUND"); return false; } };
    // measure rules
    let rr = if c.bug == 3 { (r - 1) as Nn } else { r as Nn };
    let (tot, ctT) = meas(c, g, c.t + 1); c.units += 2 * g.len() as u64;
    let cs = if wmin <= c.t { cdiv(2 << S, c.n * wmin) } else { 0 };
    let ctw = if wmin > c.t { meas(c, g, wmin).1 } else { ctT };
    let cap = if cs > ctw { cs } else { ctw };
    if rr * cap < tot { return true; }
    // also allow w <= 2/(N(|G|-(r-1)C_T))
    let simple_hi = { let x = (2 * rr) << S; let y = c.n * tot; let a = if y == 0 { c.t } else { x / y };
        let others = (rr - 1) * ctT; let b = if tot > others { (2 << S) / (c.n * (tot - others)) } else { c.t };
        a.max(b).min(c.t) };
    let complex_ok = rr * ctT >= tot;
    let ok_all = true;
    // two speeds: witness options
    if r == 2 {
        let cnt = |mm: Nn, wb: Nn| -> Nn { if wb < wmin { 0 } else { (wb / mm + 1).saturating_sub(cdiv(wmin, mm)) } };
        let mut v: Vec<(Nn, Nn)> = Vec::new();
        for q in (c.m + 1)..c.n { if let Some(wb) = wit(c, g, q) { v.push((q, wb)); } }
        c.units += (c.k as u64 + 1) * (g.len() as u64 + c.k as u64 + 1);
        let endp = has_pt(g, c.n).is_some();
        let mut opts: Vec<Vec<(Nn, Nn)>> = v.iter().map(|&p| vec![p]).collect();
        for x in 0..v.len() { for y in (x + 1)..v.len() {
            let (a, wa) = v[x]; let (b, wb) = v[y]; let ab = (lcm(a, b), wa.min(wb));
            if endp { opts.push(vec![ab, (lcm(a, c.n), wa), (lcm(b, c.n), wb)]); }
            for zz in (y + 1)..v.len() { let (d, wd) = v[zz]; opts.push(vec![ab, (lcm(a, d), wa.min(wd)), (lcm(b, d), wb.min(wd))]); } } }
        let sorted_cnt = top.saturating_sub(wmin);
        let mut best: Option<(Nn, usize)> = None;
        for (ix, o) in opts.iter().enumerate() { let s: Nn = o.iter().map(|&(mm, wb)| cnt(mm, wb)).sum(); if best.map_or(true, |(bs, _)| s < bs) { best = Some((s, ix)); } }
        if let Some((s, ix)) = best { if s < sorted_cnt {
            let mut ok = true;
            for &(mm, wb) in &opts[ix].clone() {
                let mut w = cdiv(wmin, mm) * mm;
                while w <= wb {
                    path.push(w);
                    // lazy: a piece too long for one more speed >= wmin
                    let mut hit = false;
                    'o: for i in g { let (a, b) = zrange(w, i); for z in a..=b { c.units += 1; if let Some(p) = piece(c, w, i, z) {
                        if let Some(t) = bnd(c, 1, p.ln(), p.ld()) { if t <= wmin { hit = true; break 'o; } } } } }
                    if !hit { let g2 = good_all(c, w, g); if g2.is_empty() { ok = false; c.fails += 1; } else if !leaf(c, wmin, &g2, path) { ok = false; } }
                    path.pop(); w += mm;
                }
            }
            return ok && ok_all;
        } }
    }
    let mut ok = true;
    let mut w = wmin;
    while w < top {
        if w > simple_hi && w <= c.t { w = c.t + 1; continue; }
        if w > c.t && !complex_ok { break; }
        path.push(w);
        // lazy with range skip
        let mut skip_to: Option<Nn> = None;
        'o: for i in g { let (a, b) = zrange(w, i); for z in a..=b { c.units += 1; if let Some(p) = piece(c, w, i, z) {
            if let Some(t) = bnd(c, r - 1, p.ln(), p.ld()) { if t <= w {
                // p stays good for w' with w' * (bn/bd) <= ((z+1)N-1)/N
                let bmax = ((z + 1) * c.n - 1) * p.bd / (c.n * p.bn);
                skip_to = Some(if bmax >= w { bmax } else { w }); break 'o; } } } } }
        if let Some(b) = skip_to { path.pop(); w = (if b < top { b } else { top - 1 }) + 1; continue; }
        let g2 = good_all(c, w, g);
        if g2.is_empty() { ok = false; c.fails += 1; if c.shown < 4 { c.shown += 1; println!("FAIL(empty) m={} speeds={:?}", c.m, path); } }
        else if !node(c, r - 1, w, &g2, path) { ok = false; }
        path.pop(); w += 1;
    }
    ok
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let k: usize = a[1].parse().unwrap(); let lo: Nn = a[2].parse().unwrap(); let hi: Nn = a[3].parse().unwrap();
    let sh: Nn = a[4].parse().unwrap();
    let bug = match a.get(5).map(|s| s.as_str()) { Some("bugW") => 1, Some("bugD") => 2, Some("bugM") => 3, _ => 0 };
    let sharp: Nn = if a.iter().any(|x| x == "sharp") { 4 } else { 0 }; // (N+2) -> (N-2): Lemma 5 sharp form
    let (mut tu, mut tf) = (0u64, 0u64);
    for m in lo..=hi {
        let n = m + k as Nn + 1 - sh;
        let mut c = Cx { sh: sharp, k, m, n, t: m * (m + k as Nn - 1) / k as Nn, bug, calls: 0, units: 0, fails: 0, shown: 0 };
        let g = vec![Iv { an: 1, ad: n, bn: n - 1, bd: m * n }];
        let mut path = Vec::new();
        let ok = node(&mut c, k, m + 1, &g, &mut path);
        tu += c.units; tf += c.fails;
        println!("m={} k={} N={} calls={} units={} fails={} status={}", m, k, n, c.calls, c.units, c.fails, if ok { "RESOLVED-TRUE" } else { "RESOLVED-FALSE" });
    }
    println!("TOTAL k={} m={}..{} shift={} bug={} units={} fails={}", k, lo, hi, sh, bug, tu, tf);
}
