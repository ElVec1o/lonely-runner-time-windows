// jdec: complete decision procedure for J(k) at fixed m (exact i128 rationals, no floats, no caps on speeds
// except the proved thresholds).
// Statement checked: for all positive integers w_1<=...<=w_k there is t in I with ||w_i t|| >= 1/N for all i.
// Speeds <= m are harmless on I (proved), and a failing set with fewer effective speeds gives a failing
// k-multiset by repeating a speed, so only m+1 <= w_1 <= ... <= w_k are enumerated.
// Termination uses the length lemma and the connectedness lemma of the paper:
//  (U) r speeds all >= W cannot cover a closed interval of length lam if W >= 2r(N+2)/(N(N-2r)lam)  (needs N>2r)
//  (C) one speed w cannot cover a closed interval of length lam if w >= 2/(N lam)  (connectedness)
// usage: jdec K MLO MHI IV SHIFT CAP      IV = I0 | narrow ; level N = m+K+1-SHIFT
use std::env;

#[derive(Clone, Copy, Debug)]
struct Q { n: i128, d: i128 }
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: i128, d: i128) -> Q { let g = gcd(n, d); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn lt(a: Q, b: Q) -> bool { a.n * b.d < b.n * a.d }
fn le(a: Q, b: Q) -> bool { a.n * b.d <= b.n * a.d }
fn sub(a: Q, b: Q) -> Q { q(a.n * b.d - b.n * a.d, a.d * b.d) }
fn floor_div(a: i128, b: i128) -> i128 { let d = a / b; if (a % b != 0) && ((a < 0) != (b < 0)) { d - 1 } else { d } }
fn ceil_div(a: i128, b: i128) -> i128 { -floor_div(-a, b) }

// good set of speed w inside the closed intervals G: remove open intervals ((zN-1)/(Nw),(zN+1)/(Nw))
fn good(g: &[(Q, Q)], w: i128, nn: i128) -> Vec<(Q, Q)> {
    let mut out = Vec::new();
    for &(a, b) in g {
        // smallest z whose bad interval can reach a: (zN+1)/(Nw) > a  <=>  z > (N w a - 1)/N
        let mut z = floor_div(nn * w * a.n - a.d, nn * a.d);
        let mut cur = a;
        let mut done = false;
        loop {
            let lo = q(z * nn - 1, nn * w);
            let hi = q(z * nn + 1, nn * w);
            if !lt(lo, b) { break; } // lo >= b: nothing more inside [cur,b]
            if le(hi, cur) { z += 1; continue; }
            if le(cur, lo) { out.push((cur, lo)); } // [cur,lo] good (lo not in open bad interval)
            cur = hi;
            if lt(b, cur) { done = true; break; }
            z += 1;
        }
        if !done && le(cur, b) { out.push((cur, b)); }
    }
    out
}

fn maxlen(g: &[(Q, Q)]) -> Q {
    let mut best = q(0, 1);
    for &(a, b) in g { let l = sub(b, a); if lt(best, l) { best = l; } }
    best
}

// is every component of G inside a single bad interval of w?  (then G has no good point for w)
fn covers(g: &[(Q, Q)], w: i128, nn: i128) -> bool {
    for &(a, b) in g {
        // need integer z with zN-1 < N w a  and  N w b < zN+1 ; z0 = smallest z with zN+1 > N w b
        let z0 = floor_div(nn * w * b.n - b.d, nn * b.d) + 1;
        // check z0 N - 1 < N w a  <=> (z0 N -1) a.d < N w a.n
        if !((z0 * nn - 1) * a.d < nn * w * a.n) { return false; }
    }
    true
}

struct St { nodes: [u64; 8], checks: u64, maxw: i128, fails: u64, pointfails: u64, cap: u64, capped: bool, nn: i128, k: usize, m: i128 }

fn rec(g: &[(Q, Q)], depth: usize, wmin: i128, ws: &mut Vec<i128>, st: &mut St) {
    let r = st.k - depth; // speeds still to choose
    let nn = st.nn;
    let lam = maxlen(g);
    if lam.n == 0 {
        st.pointfails += 1;
        if st.pointfails <= 5 { println!("POINTFAIL m={} speeds={:?} good set = points {:?}", st.m, ws, g.iter().map(|x| (x.0.n, x.0.d)).collect::<Vec<_>>()); }
        return;
    }
    if r == 1 {
        // (C): w >= 2/(N lam) cannot cover the longest component
        let wmax = ceil_div(2 * lam.d, nn * lam.n) - 1; // largest w with w < 2/(N lam)
        if wmax > st.maxw { st.maxw = wmax; }
        let mut w = wmin;
        while w <= wmax {
            st.checks += 1;
            if st.checks > st.cap { st.capped = true; return; }
            if covers(g, w, nn) {
                st.fails += 1;
                if st.fails <= 10 { let mut v = ws.clone(); v.push(w); println!("FAIL m={} N={} speeds={:?}", st.m, nn, v); }
            }
            w += 1;
        }
        return;
    }
    let rr = r as i128;
    if nn <= 2 * rr { println!("NOBOUND m={} r={} (N<=2r)", st.m, r); st.capped = true; return; }
    // (U): r speeds all >= W cannot cover the longest component
    let wbound = ceil_div(2 * rr * (nn + 2) * lam.d, nn * (nn - 2 * rr) * lam.n); // W
    let mut w = wmin;
    while w < wbound {
        st.nodes[depth] += 1;
        let g2 = good(g, w, nn);
        ws.push(w);
        if g2.is_empty() {
            st.fails += 1;
            if st.fails <= 10 { println!("FAIL(empty) m={} N={} speeds={:?} (+ any)", st.m, nn, ws); }
        } else {
            rec(&g2, depth + 1, w, ws, st);
        }
        ws.pop();
        if st.capped { return; }
        w += 1;
    }
}


// box mode: all sorted k-tuples in [m+1,B], same good/covers routines, thresholds NOT used for pruning;
// every failure is tested against the thresholds of (U)/(C) (a violation would refute a lemma or the code)
fn rec_box(g: &[(Q, Q)], depth: usize, wmin: i128, bmax: i128, st: &mut St, viol: &mut u64) {
    let r = st.k - depth; let nn = st.nn; let lam = maxlen(g);
    let thr: i128 = if lam.n == 0 { i128::MAX } else if r == 1 { ceil_div(2 * lam.d, nn * lam.n) }
        else { let rr = r as i128; ceil_div(2 * rr * (nn + 2) * lam.d, nn * (nn - 2 * rr) * lam.n) };
    for w in wmin..=bmax {
        if r == 1 {
            st.checks += 1;
            if g.is_empty() || covers(g, w, nn) { st.fails += 1; if w >= thr { *viol += 1; } }
        } else {
            let g2 = good(g, w, nn);
            let before = st.fails;
            rec_box(&g2, depth + 1, w, bmax, st, viol);
            if st.fails > before && w >= thr { *viol += (st.fails - before) as u64; }
        }
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let k: usize = a[1].parse().unwrap();
    let mlo: i128 = a[2].parse().unwrap();
    let mhi: i128 = a[3].parse().unwrap();
    let iv = a[4].clone();
    let shift: i128 = a[5].parse().unwrap();
    let cap: u64 = a[6].parse().unwrap();
    for m in mlo..=mhi {
        let t0 = std::time::Instant::now();
        let nn = m + k as i128 + 1 - shift;
        let lo = q(1, nn);
        let hi = if iv == "narrow" { q(1, m + 1) } else { q(nn - 1, m * nn) };
        // sanity: [m] good on the interval (endpoint check suffices: jt ranges over [j lo, j hi])
        for j in 1..=m { let x = q(j * hi.n, hi.d); assert!(le(q(j * lo.n, lo.d), x)); assert!(le(x, q(nn - 1, nn)), "interval not good for [m]"); assert!(le(q(1, nn), q(j*lo.n, lo.d))); }
        let g0 = vec![(lo, hi)];
        let mut st = St { nodes: [0; 8], checks: 0, maxw: 0, fails: 0, pointfails: 0, cap, capped: false, nn, k, m };
        let mut ws = Vec::new();
        let bmax: i128 = if a.len() > 7 { a[7].parse().unwrap() } else { 0 };
        if bmax > 0 { let mut viol = 0u64; rec_box(&g0, 0, m + 1, bmax, &mut st, &mut viol);
            println!("BOX m={} N={} B={} checks={} failing_tuples={} threshold_violations={}", m, nn, bmax, st.checks, st.fails, viol); continue; }
        rec(&g0, 0, m + 1, &mut ws, &mut st);
        let status = if st.capped { "UNRESOLVED" } else if st.fails + st.pointfails > 0 { "RESOLVED-FALSE" } else { "RESOLVED-TRUE" };
        println!("m={} k={} N={} iv={} nodes={:?} lastlevel_checks={} max_last_w={} fails={} pointfails={} status={} secs={:.2}",
            m, k, nn, iv, &st.nodes[..k], st.checks, st.maxw, st.fails, st.pointfails, status, t0.elapsed().as_secs_f64());
    }
}
