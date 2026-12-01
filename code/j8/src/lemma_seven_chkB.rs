// HP check of Lemma (seven-speed families) of J8.tex, exact i128 (build with -C overflow-checks=on).
// Case 1: N = 1 mod 12, speeds N-1,N-3,N-5,N-6,N-7,A,B,C1 (union of Sigma_B(a) and (b)).
// Case 3: N = 3 mod 12, speeds N-1,N-3,N-5,N-6,N-7,E,D (Sigma_B(c)).
// At t0=1/N, t8=1/(N-8), t*, g1, g2: every speed good (||wt||>=1/N), equal floors at g1,g2;
// 1/N<=g1<=g2<=(N-1)/(N(N-9)), t* in the window; 8*imax < N-9 (case 1) or N-7 (case 3), imax = largest i with N*v*(g2-g1) < 2, v = i*N*(N-8).
// Negative control: the same test must FAIL at N=13 (case 1) and N=15 (case 3).
type Q = (i128, i128);
fn good(n: i128, w: i128, t: Q) -> bool { let x = (w * t.0).rem_euclid(t.1); x * n >= t.1 && (t.1 - x) * n >= t.1 }
fn fl(w: i128, t: Q) -> i128 { (w * t.0).div_euclid(t.1) }
fn le(a: Q, b: Q) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn test(n: i128, case: u8) -> Result<(), String> {
    let mut sp = vec![n - 1, n - 3, n - 5, n - 6, n - 7];
    let (ts, g1, g2): (Q, Q, Q);
    if case == 1 {
        sp.push((n - 2) * (n - 7) / 6); sp.push((n - 4) * (n - 9) / 4); sp.push((n - 1) * (n - 6) / 6);
        assert!((n - 2) * (n - 7) % 6 == 0 && (n - 4) * (n - 9) % 4 == 0 && (n - 1) * (n - 6) % 6 == 0);
        ts = (n - 1, n * (n - 9)); g1 = (n * n - n + 6, n * (n - 2) * (n - 7)); g2 = (n * n - 5 * n - 4, n * (n - 4) * (n - 9));
    } else {
        sp.push((n - 2) * (n - 9) / 6); sp.push((n - 4) * (n - 7) / 4);
        assert!((n - 2) * (n - 9) % 6 == 0 && (n - 4) * (n - 7) % 4 == 0);
        ts = (n + 1, n * (n - 7)); g1 = (n * n - 3 * n + 4, n * (n - 4) * (n - 7)); g2 = (n * n - 3 * n - 6, n * (n - 2) * (n - 9));
    }
    let lo: Q = (1, n); let hi: Q = (n - 1, n * (n - 9)); let t8: Q = (1, n - 8);
    for t in [ts, g1, g2, t8] { if !(le(lo, t) && le(t, hi)) { return Err(format!("point outside window")); } }
    if !le(g1, g2) { return Err("g1>g2".into()); }
    for &w in &sp {
        for (nm, t) in [("t0", lo), ("t8", t8), ("t*", ts), ("g1", g1), ("g2", g2)] { if !good(n, w, t) { return Err(format!("w={} bad at {}", w, nm)); } }
        if fl(w, g1) != fl(w, g2) { return Err(format!("w={} floor changes on J", w)); }
    }
    // l = g2-g1 = num/den ; imax = max i with i*N*N*(N-8)*num < 2*den
    let num = g2.0 * g1.1 - g1.0 * g2.1; let den = g1.1 * g2.1; let a = n * n * (n - 8) * num;
    let imax = (2 * den - 1) / a; let lim = if case == 1 { n - 9 } else { n - 7 };
    if 8 * imax >= lim { return Err(format!("8*imax={} >= {}", 8 * imax, lim)); }
    if n <= 20000 { for i in 1..=imax { if !good(n, i * n * (n - 8), ts) { return Err(format!("v=i N(N-8), i={} bad at t*", i)); } } }
    Ok(())
}
fn main() {
    let top: i128 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(1_000_000);
    let mut cnt = [0u64; 2]; let mut fail = 0u64;
    for (ci, case, r, n0) in [(0usize, 1u8, 1i128, 25i128), (1, 3, 3, 27)] {
        let mut n = n0; while n % 12 != r { n += 1; }
        while n <= top { cnt[ci] += 1; if let Err(e) = test(n, case) { fail += 1; if fail < 10 { println!("FAIL case {} N={} {}", case, n, e); } } n += 12; }
    }
    let c13 = test(13, 1).is_err(); let c15 = test(15, 3).is_err();
    println!("SUMMARY top={} case1_N={} case3_N={} failures={} negctl_N13_fails={} negctl_N15_fails={}", top, cnt[0], cnt[1], fail, c13, c15);
}
