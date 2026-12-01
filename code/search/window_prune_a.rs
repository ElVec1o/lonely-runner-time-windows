// window_prune_a.rs: finite search for the window statement J(K,m) at fixed m (exact i128 rationals).
// Statement: for all positive integers w_1..w_K some t in I0=[1/N,(N-1)/(mN)] has ||w_i t||>=1/N, N=m+K+1-SHIFT
// (SHIFT=0 is the statement; SHIFT=1 is the wrong-level negative control).
// Rules used (mode wit2LSPBZ): sorted speeds >= m+1; sharp one-speed bound (N-2); skipping ranges; for the last
// speed only multiples of the q with 1/q still good; the two-speed witness lemma and pigeonhole for the last two;
// and pruning by total measure (a speed <= floor(m(m+K-1)/K) is bad on one interval of the window).
// The measure pruning has no Lean proof. Its decisions use f64 with a 1e-9 relative margin; everything else is exact.
// Other modes are unused development variants.
// usage: window_prune_a K MLO MHI SHIFT MODE
use std::env;
use std::cell::RefCell;
thread_local!(static WINDOW: RefCell<bool> = RefCell::new(false));
thread_local!(static SKIP: RefCell<bool> = RefCell::new(false));
thread_local!(static PAIR: RefCell<bool> = RefCell::new(false));
thread_local!(static MEASB: RefCell<bool> = RefCell::new(false));
thread_local!(static PLUS: RefCell<i128> = RefCell::new(2));
fn pl() -> i128 { PLUS.with(|x| *x.borrow()) }

#[derive(Clone, Copy, Debug, PartialEq)]
struct Q { n: i128, d: i128 }
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: i128, d: i128) -> Q { let g = gcd(n, d); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn lt(a: Q, b: Q) -> bool { a.n * b.d < b.n * a.d }
fn le(a: Q, b: Q) -> bool { a.n * b.d <= b.n * a.d }
fn sub(a: Q, b: Q) -> Q { q(a.n * b.d - b.n * a.d, a.d * b.d) }
fn add(a: Q, b: Q) -> Q { q(a.n * b.d + b.n * a.d, a.d * b.d) }
fn mulz(a: Q, z: i128) -> Q { q(a.n * z, a.d) }
fn floor_div(a: i128, b: i128) -> i128 { let d = a / b; if (a % b != 0) && ((a < 0) != (b < 0)) { d - 1 } else { d } }
fn ceil_div(a: i128, b: i128) -> i128 { -floor_div(-a, b) }
fn lcm(a: i128, b: i128) -> i128 { a / gcd(a, b) * b }

fn good(g: &[(Q, Q)], w: i128, nn: i128, zops: &mut u64) -> Vec<(Q, Q)> {
    let mut out = Vec::new();
    for &(a, b) in g {
        // Lean goodIv cost: z from floor(w a)-1 to floor(w b)+1
        let zl = floor_div(w * a.n, a.d); let zh = floor_div(w * b.n, b.d);
        *zops += (zh - zl + 3).max(1) as u64;
        let mut z = floor_div(nn * w * a.n - a.d, nn * a.d);
        let mut cur = a; let mut done = false;
        loop {
            let lo = q(z * nn - 1, nn * w); let hi = q(z * nn + 1, nn * w);
            if !lt(lo, b) { break; }
            if le(hi, cur) { z += 1; continue; }
            if le(cur, lo) { out.push((cur, lo)); }
            cur = hi;
            if lt(b, cur) { done = true; break; }
            z += 1;
        }
        if !done && le(cur, b) { out.push((cur, b)); }
    }
    out
}
// Lean goodIv: pieces [max(a,(zN+1)/(Nw)), min(b,((z+1)N-1)/(Nw))] for z in floor(wa)-1 .. floor(wb)+1
// scan stops at the first piece satisfying pred; returns (hit, zops)
fn scan<F: Fn((Q, Q)) -> bool>(g: &[(Q, Q)], w: i128, nn: i128, pred: F) -> (bool, u64) {
    let mut z_ops = 0u64;
    for &(a, b) in g {
        let zl = (floor_div(w * a.n, a.d) - 1).max(0); let zh = floor_div(w * b.n, b.d) + 1;
        let mut z = zl;
        while z <= zh {
            z_ops += 1;
            let lo = q(z * nn + 1, nn * w); let hi = q((z + 1) * nn - 1, nn * w);
            let p = if le(lo, a) { a } else { lo }; let qq = if le(b, hi) { b } else { hi };
            if le(p, qq) && pred((p, qq)) { return (true, z_ops); }
            z += 1;
        }
    }
    (false, z_ops)
}
fn scan2<F: Fn((Q, Q)) -> bool>(g: &[(Q, Q)], w: i128, nn: i128, pred: F) -> (Option<(Q, i128)>, u64) {
    let mut z_ops = 0u64;
    for &(a, b) in g {
        let zl = (floor_div(w * a.n, a.d) - 1).max(0); let zh = floor_div(w * b.n, b.d) + 1;
        let mut z = zl;
        while z <= zh {
            z_ops += 1;
            let lo = q(z * nn + 1, nn * w); let hi = q((z + 1) * nn - 1, nn * w);
            let p = if le(lo, a) { a } else { lo }; let qq = if le(b, hi) { b } else { hi };
            if le(p, qq) && pred((p, qq)) { return (Some((qq, z)), z_ops); }
            z += 1;
        }
    }
    (None, z_ops)
}
fn maxlen(g: &[(Q, Q)]) -> Q { let mut best = q(0, 1); for &(a, b) in g { let l = sub(b, a); if lt(best, l) { best = l; } } best }
fn covers(g: &[(Q, Q)], w: i128, nn: i128) -> bool {
    for &(a, b) in g {
        let z0 = floor_div(nn * w * b.n - b.d, nn * b.d) + 1;
        if !((z0 * nn - 1) * a.d < nn * w * a.n) { return false; }
    }
    true
}
fn inside(g: &[(Q, Q)], t: Q) -> Option<(Q, Q)> { for &(a, b) in g { if le(a, t) && le(t, b) { return Some((a, b)); } } None }

#[derive(Default)]
struct St { nodes: [u64; 9], ud: [u64; 9], simple: [u64; 9], leafc: u64, units: u64, fails: u64, pfails: u64, witn: u64, sortn: u64, measp: u64,
            maxw: i128, cs: Option<usize>, tt: i128, skipped: u64, items: u64, lazy: bool, lazyp: u64, nn: i128, k: usize, m: i128, mode: u8, failshow: u64 }

fn report_fail(st: &mut St, ws: &[i128], tag: &str) {
    st.fails += 1;
    if st.failshow < 5 { st.failshow += 1; println!("FAIL({}) m={} N={} speeds={:?}", tag, st.m, st.nn, ws); }
}

// r=1 leaf; G nonempty. lower bound wmin.
fn leaf(g: &[(Q, Q)], wmin: i128, ws: &mut Vec<i128>, st: &mut St) { leafc_(g, wmin, i128::MAX, ws, st) }
fn leafc_(g: &[(Q, Q)], wmin: i128, wcap: i128, ws: &mut Vec<i128>, st: &mut St) {
    st.items += 1;
    let nn = st.nn; let lam = maxlen(g);
    if lam.n == 0 { st.pfails += 1; if st.pfails <= 3 { println!("POINTFAIL m={} speeds={:?} G={:?}", st.m, ws, g); } return; }
    let wmax = (ceil_div(2 * lam.d, nn * lam.n) - 1).min(wcap); // w < 2/(N lam)
    if wmax > st.maxw { st.maxw = wmax; }
    let mut step = 1i128;
    if st.mode >= 1 {
        for qq in (st.m + 1)..=nn { if inside(g, q(1, qq)).is_some() { step = lcm(step, qq); if step > wmax { break; } } }
        st.units += 1 + (st.k as u64 + 1) * g.len() as u64; // longest + pivot membership tests
    }
    let mut w = ceil_div(wmin, step) * step;
    while w <= wmax {
        st.leafc += 1; st.items += 1;
        let (hit, z) = scan(g, w, nn, |_| true); st.units += 1 + z;
        if hit == covers(g, w, nn) { panic!("scan/covers disagree m={} w={}", st.m, w); }
        if !hit { ws.push(w); report_fail(st, ws, "leaf"); ws.pop(); }
        w += step;
    }
}

// lazy test: some piece of G2 is too long for the remaining r speeds, all >= wlo
fn thr_ok(p: (Q, Q), r: usize, wlo: i128, nn: i128) -> bool {
    let l = sub(p.1, p.0); if l.n == 0 { return false; }
    let rr = r as i128;
    if r == 1 { return wlo >= ceil_div(2 * l.d, nn * l.n); }
    if nn <= 2 * rr { return false; }
    wlo >= floor_div(2 * rr * (nn + pl()) * l.d, nn * (nn - 2 * rr) * l.n) + 1
}

// measure pruning: a speed w<=T has one bad interval meeting I0 (s|I0|<=1-2/N), so covers <= 2/(N w) of G; a speed w>T covers
// <= sum_X min(|X|, Bnd(|X|,T+1)). r speeds >= wmin cover <= r*max(2/(N wmin) [if wmin<=T], C_T). Prune if < |G|.
fn meas2_prune(g: &[(Q, Q)], r: usize, wmin: i128, nn: i128, tt: i128) -> bool {
    let nf = nn as f64; let mut tot = 0.0; let mut ct = 0.0; let wt = (tt + 1) as f64;
    for &(a, b) in g { let l = (b.n as f64) / (b.d as f64) - (a.n as f64) / (a.d as f64); tot += l;
        let bnd = 2.0 * l / nf + 2.0 * (nf + pl() as f64) / (nf * nf * wt); ct += if bnd < l { bnd } else { l }; }
    let mut cs = if wmin <= tt { 2.0 / (nf * wmin as f64) } else { 0.0 };
    if WINDOW.with(|x| *x.borrow()) && wmin <= tt {
        // window bound: one open interval of length ell covers at most max_window |G n window|
        let ell = cs; let mut best = 0.0f64; let v: Vec<(f64,f64)> = g.iter().map(|&(a,b)| ((a.n as f64)/(a.d as f64), (b.n as f64)/(b.d as f64))).collect();
        for i in 0..v.len() { let st0 = v[i].0; let en = st0 + ell; let mut c = 0.0;
            for j in i..v.len() { if v[j].0 >= en { break; } let hi = if v[j].1 < en { v[j].1 } else { en }; c += hi - v[j].0; }
            if c > best { best = c; } }
        // windows starting inside a component are dominated by windows starting at a component start or ending at a component end;
        // add end-anchored windows
        for i in 0..v.len() { let en = v[i].1; let st0 = en - ell; let mut c = 0.0;
            for j in (0..=i).rev() { if v[j].1 <= st0 { break; } let lo = if v[j].0 > st0 { v[j].0 } else { st0 }; c += v[j].1 - lo; }
            if c > best { best = c; } }
        cs = best * (1.0 + 1e-9);
    }
    let ct = if wmin > tt { let wm = wmin as f64; g.iter().map(|&(a,b)| { let l = (b.n as f64)/(b.d as f64)-(a.n as f64)/(a.d as f64); let bb = 2.0*l/nf + 2.0*(nf+pl() as f64)/(nf*nf*wm); if bb < l {bb} else {l} }).sum() } else { ct };
    let cap = if cs > ct { cs } else { ct };
    (r as f64) * cap < tot * (1.0 - 1e-9)
}
fn meas_prune(g: &[(Q, Q)], r: usize, wmin: i128, nn: i128) -> bool {
    let nf = nn as f64; let w = wmin as f64;
    let mut tot = 0.0; let mut cap = 0.0;
    for &(a, b) in g { let l = (b.n as f64) / (b.d as f64) - (a.n as f64) / (a.d as f64); tot += l;
        let bnd = 2.0 * l / nf + 2.0 * (nf + pl() as f64) / (nf * nf * w); cap += if bnd < l { bnd } else { l }; }
    (r as f64) * cap < tot * (1.0 - 1e-9)
}

// count of witness candidates for pivot 1/qq in G, and the bound; None if WIT not applicable
fn wit_bound(g: &[(Q, Q)], qq: i128, nn: i128) -> Option<i128> {
    if qq >= nn || nn < 11 { return None; }
    let t = q(1, qq);
    let (a, b) = inside(g, t)?;
    let dm = sub(t, a); let dp = sub(b, t);
    if dm.n == 0 || dp.n == 0 { return None; }
    let (dmin, dmax) = if le(dm, dp) { (dm, dp) } else { (dp, dm) };
    let lam = add(dm, dp);
    if !le(lam, mulz(dmin, nn - 2)) { return None; }
    let e = sub(dmax, q(2 * lam.n, lam.d * (nn - 2)));
    if e.n <= 0 { return None; }
    let w1 = floor_div(dmin.d, nn * dmin.n); let w2 = floor_div(e.d, nn * e.n);
    Some(w1.max(w2))
}

fn gmeas(g: &[(Q, Q)], nn: i128, wlo: i128) -> (f64, f64) {
    let nf = nn as f64; let wt = wlo as f64; let mut tot = 0.0; let mut ct = 0.0;
    for &(a, b) in g { let l = (b.n as f64)/(b.d as f64) - (a.n as f64)/(a.d as f64); tot += l;
        let bb = 2.0*l/nf + 2.0*(nf+pl() as f64)/(nf*nf*wt); ct += if bb < l { bb } else { l }; }
    (tot, ct)
}
fn rec(g: &[(Q, Q)], depth: usize, wmin: i128, ws: &mut Vec<i128>, st: &mut St) {
    let r = st.k - depth; let nn = st.nn; st.items += 1;
    if let Some(c) = st.cs {
        let ns = st.k - c;
        if depth < ns {
            // simple phase: srem simple speeds (each <= T, >= wmin, cover <= 2/(N w)), then c complex (each <= C_T)
            let srem = ns - depth;
            if r == 1 { leafc_(g, wmin, st.tt, ws, st); return; }
            let lam = maxlen(g);
            if lam.n == 0 { st.pfails += 1; return; }
            let rr = r as i128; if nn <= 2 * rr { st.fails += 1; println!("NOBOUND"); return; }
            let wbound = (floor_div(2 * rr * (nn + pl()) * lam.d, nn * (nn - 2 * rr) * lam.n) + 1);
            let (tot, ct) = gmeas(g, nn, st.tt + 1); st.units += 2 * g.len() as u64;
            let rest = tot - (c as f64) * ct;
            let scap = if rest > 0.0 { ((2.0 * srem as f64) / (nn as f64 * rest) * (1.0 + 1e-9)).floor() as i128 } else { st.tt };
            let hi = st.tt.min(scap).min(wbound - 1);
            let mut w = wmin;
            while w <= hi {
                st.nodes[depth] += 1; st.items += 1; ws.push(w); st.simple[depth] += 1;
                let (hit2, z1) = scan2(g, w, nn, |p| thr_ok(p, r - 1, w, nn)); st.units += 1 + z1; st.ud[depth] += 1 + z1;
                if let Some((qq, z)) = hit2 {
                    let bmax = floor_div((z + 1) * nn * qq.d - qq.d, nn * qq.n).min(hi);
                    st.lazyp += 1; st.skipped += (bmax - w).max(0) as u64; st.units += 2;
                    ws.pop(); w = bmax.max(w) + 1; continue;
                }
                let mut z = 0u64; let g2 = good(g, w, nn, &mut z); st.units += z; st.ud[depth] += z;
                if g2.is_empty() { report_fail(st, ws, "empty"); } else { rec(&g2, depth + 1, w, ws, st); }
                ws.pop(); w += 1;
            }
            return;
        }
        // complex phase: every remaining speed > T
        let wmin = wmin.max(st.tt + 1);
        if r >= 2 { let (tot, ct) = gmeas(g, nn, wmin); st.units += 2 * g.len() as u64;
            if (r as f64) * ct < tot * (1.0 - 1e-9) { st.measp += 1; return; } }
        return rec_body(g, depth, wmin, ws, st);
    }
    rec_body(g, depth, wmin, ws, st)
}
fn rec_body(g: &[(Q, Q)], depth: usize, wmin: i128, ws: &mut Vec<i128>, st: &mut St) {
    let r = st.k - depth; let nn = st.nn;
    if r == 1 { leaf(g, wmin, ws, st); return; }
    let lam = maxlen(g);
    if lam.n == 0 { st.pfails += 1; if st.pfails <= 3 { println!("POINTFAIL m={} speeds={:?}", st.m, ws); } return; }
    let rr = r as i128;
    if nn <= 2 * rr { println!("NOBOUND m={} r={}", st.m, r); st.fails += 1; return; }
    if st.mode == 3 && meas_prune(g, r, wmin, nn) { st.measp += 1; return; }
    if st.mode == 4 && meas2_prune(g, r, wmin, nn, st.tt) { st.measp += 1; st.units += 2 * g.len() as u64; return; }
    if st.mode == 4 { st.units += 2 * g.len() as u64; }
    let wbound = (floor_div(2 * rr * (nn + pl()) * lam.d, nn * (nn - 2 * rr) * lam.n) + 1); // smallest remaining < wbound
    // smallest remaining speed w: if w<=T it covers <=2/(Nw), later ones too; complex ones <= C_T each.
    // So either w <= 2r/(N|G|) (simple), or r*C_T >= |G| is needed for any w>T.
    let (simple_hi, complex_ok) = if st.mode == 4 && MEASB.with(|x| *x.borrow()) {
        let nf = nn as f64; let wt = (st.tt + 1) as f64; let mut tot = 0.0; let mut ct = 0.0;
        for &(a, b) in g { let l = (b.n as f64)/(b.d as f64) - (a.n as f64)/(a.d as f64); tot += l;
            let bb = 2.0*l/nf + 2.0*(nf+pl() as f64)/(nf*nf*wt); ct += if bb < l { bb } else { l }; }
        st.units += 2 * g.len() as u64;
        let cok = (r as f64) * ct >= tot * (1.0 - 1e-9);
        let sh = ((2.0 * r as f64) / (nf * tot) * (1.0 + 1e-9)).floor() as i128;
        // smallest w<=T has |G| <= 2/(Nw) + (r-1)max(2/(Nw),C_T), so w<=2r/(N|G|) OR w<=2/(N(|G|-(r-1)C_T))
        let rest = tot * (1.0 - 1e-9) - ((r - 1) as f64) * ct * (1.0 + 1e-9);
        let sh2 = if rest > 0.0 { (2.0 / (nf * rest) * (1.0 + 1e-9)).floor() as i128 } else { st.tt };
        (sh.max(sh2).min(st.tt), cok)
    } else { (i128::MAX, true) };
    if r == 2 && st.mode >= 2 {
        let cnt_s = (wbound - wmin).max(0);
        let cntm = |mm: i128, wb: i128| -> i128 { if wb < wmin { 0 } else { (floor_div(wb, mm) - ceil_div(wmin, mm) + 1).max(0) } };
        let mut v: Vec<(i128, i128)> = Vec::new(); // (q, W*)
        for qq in (st.m + 1)..nn { if let Some(wb) = wit_bound(g, qq, nn) { v.push((qq, wb)); } }
        let endp = inside(g, q(1, nn)).is_some();
        st.units += (st.k as u64 + 1) * g.len() as u64 + (st.k as u64 + 1) * (st.k as u64 + 1);
        let mut best: Option<(i128, Vec<(i128, i128)>)> = None;
        let mut consider = |grp: Vec<(i128, i128)>| { let c: i128 = grp.iter().map(|&(mm, wb)| cntm(mm, wb)).sum();
            if best.as_ref().map_or(true, |(bc, _)| c < *bc) { best = Some((c, grp)); } };
        for &(qq, wb) in &v { consider(vec![(qq, wb)]); }
        if st.mode >= 4 || PAIR.with(|x| *x.borrow()) {
            for x in 0..v.len() { for y in (x + 1)..v.len() {
                let (qi, wi) = v[x]; let (qj, wj) = v[y]; let pij = (lcm(qi, qj), wi.min(wj));
                if endp { consider(vec![pij, (lcm(qi, nn), wi), (lcm(qj, nn), wj)]); }
                for zz in (y + 1)..v.len() { let (ql, wl) = v[zz];
                    consider(vec![pij, (lcm(qi, ql), wi.min(wl)), (lcm(qj, ql), wj.min(wl))]); } } }
        }
        if let Some((c, grp)) = best { if c < cnt_s {
            st.witn += 1;
            for (mm, wb) in grp {
                let mut w = ceil_div(wmin, mm) * mm;
                while w <= wb {
                    st.nodes[depth] += 1; st.items += 1; ws.push(w);
                    let (hit, z1) = scan(g, w, nn, |p| thr_ok(p, 1, wmin, nn)); st.units += 1 + z1;
                    if hit { st.lazyp += 1; } else {
                        let mut z = 0u64; let g2 = good(g, w, nn, &mut z); st.units += z;
                        if g2.is_empty() { report_fail(st, ws, "witempty"); } else { leaf(&g2, wmin, ws, st); } }
                    ws.pop(); w += mm;
                }
            }
            return;
        } }
        st.sortn += 1;
    }
    let mut w = wmin;
    while w < wbound {
        if w > simple_hi && w <= st.tt { w = st.tt + 1; continue; }
        if w > st.tt && !complex_ok { break; }
        st.nodes[depth] += 1; st.items += 1; ws.push(w); if w <= st.tt { st.simple[depth] += 1; }
        let (hit2, z1) = scan2(g, w, nn, |p| thr_ok(p, r - 1, w, nn)); st.units += 1 + z1; st.ud[depth] += 1 + z1;
        let hit = hit2.is_some();
        if let (true, Some((qq, z))) = (SKIP.with(|x| *x.borrow()), hit2) {
            // every w' in [w, B] keeps the same piece good: B = floor(((z+1)N-1)/(N qq))
            let bmax = floor_div((z + 1) * nn * qq.d - qq.d, nn * qq.n);
            let bmax = bmax.min(wbound - 1);
            st.lazyp += 1; st.skipped += (bmax - w).max(0) as u64; st.units += 2;
            ws.pop(); w = bmax.max(w) + 1; continue;
        }
        if hit { st.lazyp += 1; } else {
            let mut z = 0u64; let g2 = good(g, w, nn, &mut z); st.units += z; st.ud[depth] += z;
            if g2.is_empty() { report_fail(st, ws, "empty"); } else { rec(&g2, depth + 1, w, ws, st); } }
        ws.pop(); w += 1;
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let k: usize = a[1].parse().unwrap(); let mlo: i128 = a[2].parse().unwrap(); let mhi: i128 = a[3].parse().unwrap();
    let shift: i128 = a[4].parse().unwrap();
    let mode: u8 = match a[5].trim_end_matches(|c| c == 'L' || c == 'S' || c == 'P' || c == 'B' || c == 'C' || c == 'Z') { "jd" => 0, "div" => 1, "wit" => 2, "witm" => 3, "wit2" => 4, "wit3" => 4, _ => panic!("mode") };
    let lz = a[5].ends_with('L');
    if a[5].contains('Z') { PLUS.with(|x| *x.borrow_mut() = -2); }
    if a[5].contains('B') { MEASB.with(|x| *x.borrow_mut() = true); }
    if a[5].contains('P') { PAIR.with(|x| *x.borrow_mut() = true); }
    if a[5].contains('S') { SKIP.with(|x| *x.borrow_mut() = true); }
    if a[5].starts_with("wit3") { WINDOW.with(|x| *x.borrow_mut() = true); }
    let (mut tu, mut tn, mut ti) = (0u64, 0u64, 0u64);
    for m in mlo..=mhi {
        let t0 = std::time::Instant::now();
        let nn = m + k as i128 + 1 - shift;
        let g0 = vec![(q(1, nn), q(nn - 1, m * nn))];
        let mut st = St { nn, k, m, mode, lazy: lz, tt: m * (m + k as i128 - 1) / k as i128, ..Default::default() };
        let mut ws = Vec::new();
        let only: Option<usize> = a.get(6).and_then(|x| x.parse().ok());
        if a[5].contains('C') { for c in 0..=k { if let Some(o) = only { if o != c { continue; } } st.cs = Some(c); let u0 = st.units; rec(&g0, 0, m + 1, &mut ws, &mut st); println!("  c={} units={}", c, st.units - u0); } }
        else { rec(&g0, 0, m + 1, &mut ws, &mut st); }
        let status = if st.fails + st.pfails > 0 { "RESOLVED-FALSE" } else { "RESOLVED-TRUE" };
        let nsum: u64 = st.nodes.iter().sum();
        tu += st.units; tn += nsum + st.leafc; ti += st.items;
        println!("ud={:?} simple={:?} skipped={}", &st.ud[..k], &st.simple[..k], st.skipped);
        println!("m={} k={} N={} mode={} items={} nodes={:?} leafc={} units={} witnodes={} sortnodes={} measprune={} lazyp={} maxlastw={} fails={} pfails={} status={} secs={:.2}",
            m, k, nn, a[5], st.items, &st.nodes[..k], st.leafc, st.units, st.witn, st.sortn, st.measp, st.lazyp, st.maxw, st.fails, st.pfails, status, t0.elapsed().as_secs_f64());
    }
    println!("TOTAL k={} m={}..{} shift={} mode={} units={} nodes+leaf={} items={}", k, mlo, mhi, shift, a[5], tu, tn, ti);
}
