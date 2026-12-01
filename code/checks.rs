// Exact integer checks for the numerical statements of the paper. No floating point
// enters any verdict (floats are used only to print one ratio).
// Build: rustc -O -C overflow-checks=on checks.rs -o checks && ./checks
// Distance rule used everywhere: for t = c/d,  ||w t|| >= 1/N  iff  N * min(r, d-r) >= d,
// where r = w*c mod d.

fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
#[derive(Clone, Copy, Debug)]
struct Q { n: i128, d: i128 } // d > 0
fn q(n: i128, d: i128) -> Q { let g = gcd(n, d); Q { n: n / g, d: d / g } }
fn lt(a: Q, b: Q) -> bool { a.n.checked_mul(b.d).unwrap() < b.n.checked_mul(a.d).unwrap() }
fn le(a: Q, b: Q) -> bool { !lt(b, a) }

fn good(w: i128, t: Q, nn: i128) -> bool {
    let r = (w.checked_mul(t.n).unwrap()).rem_euclid(t.d);
    nn * r.min(t.d - r) >= t.d
}
fn all_good(ws: &[i128], t: Q, nn: i128) -> bool { ws.iter().all(|&w| good(w, t, nn)) }

/// Open bad intervals ((zN-1)/(Nw), (zN+1)/(Nw)) meeting [lo,hi].
fn bad_intervals(ws: &[i128], nn: i128, lo: Q, hi: Q) -> Vec<(Q, Q)> {
    let mut v = Vec::new();
    for &w in ws {
        let mut z = (w * lo.n).div_euclid(lo.d) - 1;
        loop {
            let a = q(z * nn - 1, nn * w);
            let b = q(z * nn + 1, nn * w);
            if lt(hi, a) { break; }
            if lt(lo, b) { v.push((a, b)); }
            z += 1;
        }
    }
    v
}

/// Method 1 (sweep): Ok(()) if [lo,hi] is covered, Err(t) with the leftmost uncovered point.
fn sweep(ws: &[i128], nn: i128, lo: Q, hi: Q) -> Result<usize, Q> {
    let v = bad_intervals(ws, nn, lo, hi);
    let mut reach = lo; // every point of [lo, reach) is covered
    let mut steps = 0;
    loop {
        let mut best: Option<Q> = None;
        for &(a, b) in &v {
            if lt(a, reach) && lt(reach, b) && best.map_or(true, |c| lt(c, b)) { best = Some(b); }
        }
        match best {
            None => return Err(reach),
            Some(b) => { reach = b; steps += 1; if lt(hi, reach) { return Ok(steps); } }
        }
    }
}

/// Method 2 (candidate points, from the definition). The good set is closed, so if it meets
/// [lo,hi] its least point there is lo or a right endpoint (zN+1)/(Nw).
fn candidates(ws: &[i128], nn: i128, lo: Q, hi: Q) -> (usize, usize) {
    let mut pts = vec![lo];
    for (_, b) in bad_intervals(ws, nn, lo, hi) { if le(lo, b) && le(b, hi) { pts.push(b); } }
    let g = pts.iter().filter(|&&t| all_good(ws, t, nn)).count();
    (pts.len(), g)
}

fn window(nn: i128, m: i128) -> (Q, Q) { (q(1, nn), q(nn - 1, m * nn)) }

fn report(tag: &str, nn: i128, m: i128, ws: &[i128]) -> bool {
    let (lo, hi) = window(nn, m);
    let s = sweep(ws, nn, lo, hi);
    let (np, ng) = candidates(ws, nn, lo, hi);
    let covered = s.is_ok();
    assert_eq!(covered, ng == 0, "the two methods disagree");
    match s {
        Ok(st) => println!("{tag} N={nn} m={m} k={} W={:?}: window COVERED (sweep steps {st}; {np} candidate points, 0 good)", ws.len(), ws),
        Err(t) => { assert!(all_good(ws, t, nn));
            println!("{tag} N={nn} m={m} k={} W={:?}: window NOT covered, good point {}/{} ({ng} of {np} candidates good)", ws.len(), ws, t.n, t.d) }
    }
    covered
}

fn family(nn: i128) -> Vec<i128> {
    assert_eq!(nn % 315, 269);
    assert_eq!(((nn - 4) * (nn - 9)) % 5, 0);
    assert_eq!(((nn - 2) * (nn - 10)) % 7, 0);
    assert_eq!((nn * (nn - 8)) % 9, 0);
    vec![nn - 8, nn - 7, nn - 6, nn - 5, nn - 3, nn - 1,
         (nn - 4) * (nn - 9) / 5, (nn - 2) * (nn - 10) / 7, nn * (nn - 8) / 9]
}

fn phi_sieve(l: usize) -> Vec<u32> {
    let mut f: Vec<u32> = (0..=l as u32).collect();
    for p in 2..=l { if f[p] == p as u32 { let mut x = p; while x <= l { f[x] -= f[x] / p as u32; x += p; } } }
    f
}

fn main() {
    // 1. The window fails at k = 9, m = 259.
    println!("== 1. window at m=259, k=9");
    let w9: [i128; 9] = [261, 262, 263, 264, 266, 268, 7801, 9879, 13780];
    let (nn, m) = (269i128, 259i128);
    assert!(w9.iter().all(|&w| w > m));
    for i in 0..9 { for j in 0..i { assert_ne!(w9[i], w9[j]); } }
    let mut fam = family(269); fam.sort(); let mut ex = w9.to_vec(); ex.sort();
    assert_eq!(fam, ex, "family formula at N=269 must give the stated set");
    assert!(report("main   ", nn, m, &w9));
    // the base speeds are good on the whole window (checked at both ends: j t stays in [1/N, 1-1/N])
    let (lo, hi) = window(nn, m);
    for j in 1..=m { assert!(le(q(1, nn), q(j * lo.n, lo.d)) && le(q(j * hi.n, hi.d), q(nn - 1, nn))); }
    println!("base speeds 1..{m} are good on the whole window");
    // controls
    let tight: Vec<i128> = (260..=268).collect();
    assert!(!report("control: W={m+1..m+k}  ", nn, m, &tight));
    for (i, delta) in [(8usize, 1i128), (8, -1), (7, 1), (7, -1), (6, 1), (6, -1)] {
        let mut w = w9; w[i] += delta; report("control: one large speed shifted", nn, m, &w);
    }
    let mut dropped = 0;
    for i in 0..9 { let mut w = w9.to_vec(); w.remove(i);
        let (lo, hi) = window(nn, m); if sweep(&w, nn, lo, hi).is_err() { dropped += 1; } }
    println!("control: deleting any one of the nine speeds uncovers the window in {dropped}/9 cases");

    // 2. Totients and the hypothesis of Theorem 2 for this set.
    println!("== 2. totients");
    let f = phi_sieve(20_000_000);
    for x in 260..=268usize { println!("phi({x}) = {}", f[x]); assert!(f[x] >= 80); }
    println!("min over 260..268 = {}  (needed 9*9-1 = 80)", (260..=268).map(|x| f[x]).min().unwrap());

    // 3. An explicit good time for all 268 speeds (outside the window).
    println!("== 3. explicit good time for [1..259] u W");
    let mut all: Vec<i128> = (1..=m).collect(); all.extend_from_slice(&w9);
    assert_eq!(all.len(), 268);
    let mut found = None;
    'o: for d in 2..=3000i128 { for c in 1..=d / 2 { if gcd(c, d) == 1 {
        let t = q(c, d); if all_good(&all, t, nn) { found = Some(t); break 'o; } } } }
    let t = found.expect("no witness with denominator <= 3000");
    println!("smallest-denominator good time found: t = {}/{} ; in window: {}", t.n, t.d, le(lo, t) && le(t, hi));
    assert!(all_good(&all, q(133, 534), nn));
    println!("t = 133/534 verified for all 268 speeds");

    // 4. Further members of the congruence class N = 269 mod 315.
    println!("== 4. members of N = 269 mod 315");
    for j in [0i128, 1, 2, 3, 10, 100, 1000] {
        let n = 269 + 315 * j;
        assert!(report("family ", n, n - 10, &family(n)));
    }

    // 5. Thresholds m0(k) = max{x : phi(x) <= 9k-2}, sieve to 2*10^7.
    println!("== 5. thresholds");
    for k in [1usize, 2, 3, 4, 5, 6, 8, 10, 20, 50, 100, 200, 500, 1000] {
        let t = (9 * k - 2) as u32;
        let m0 = (1..f.len()).rev().find(|&x| f[x] <= t).unwrap();
        println!("k={k} m0={m0} elementary={}", 2 * (9 * k - 2) * (9 * k - 2));
    }

    // 6. One instance showing the constant 2 in the one-speed bound is nearly attained.
    // m=76, k=14, N=91, q=89, w=150329, segments [a/q, a/q+2r], r=(N-q)/(qNm), all units a.
    println!("== 6. one-speed bound, near-extremal instance");
    {
        let (m, k, qq, w) = (76i128, 14i128, 89i128, 150329i128);
        let n = m + k + 1;
        assert!(w % qq != 0);
        let big_r = q(2 * (n - qq), qq * n * m);
        // common scale S = qq*n*m*n*w : times are integers after multiplication by S
        let s = qq * n * m * n * w;
        let seg = big_r.n * (s / big_r.d);
        let mut total: i128 = 0;
        for a in 1..qq {
            let lo = a * (s / qq);
            let hi = lo + seg;
            let unit = s / (n * w);
            let mut z = (lo / unit) / n - 1;
            loop {
                let x = (z * n - 1) * unit;
                let y = (z * n + 1) * unit;
                if x >= hi { break; }
                let l = x.max(lo); let h = y.min(hi);
                if h > l { total += h - l; }
                z += 1;
            }
        }
        // bound 2 q R / N, scaled by S
        let num = total * big_r.d * n;
        let den = 2 * qq * big_r.n * s;
        assert!(num <= den);
        println!("measure/bound = {:.6} (<= 1 verified in integers)", num as f64 / den as f64);
    }

    // 7. Worked examples.
    println!("== 7. worked examples");
    {
        // three speeds, m=5
        let ws: Vec<i128> = vec![1, 2, 3, 4, 5, 6, 7, 72];
        let t = q(41, 324);
        assert!(all_good(&ws, t, 9));
        let (lo, hi) = window(9, 5); assert!(le(lo, t) && le(t, hi));
        println!("m=5, W={{6,7,72}}: t=41/324 in window and good for all 8 speeds");
        // one speed, m=18, w=380
        let mut ws: Vec<i128> = (1..=18).collect(); ws.push(380);
        let t = q(18 * 360 + 1, 6840);
        assert_eq!((t.n * 19 * 6840), (18 * 6840 + 19) * t.d);
        assert!(all_good(&ws, t, 20));
        println!("m=18, W={{380}}: t=18/19+1/6840={}/{} good for all 19 speeds", t.n, t.d);
    }
    println!("ALL CHECKS PASSED");
}
