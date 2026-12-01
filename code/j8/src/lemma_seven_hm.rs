// Exact test of assembly 6.5 (lemmas (b),(c)) and 6.4 identities. i128 checked (compile with overflow checks).
#[derive(Clone, Copy)] struct Q(i128, i128); // positive denominator
fn good(nn: i128, w: i128, t: Q) -> bool { let x = (w * t.0).rem_euclid(t.1); x * nn >= t.1 && (t.1 - x) * nn >= t.1 }
fn fl(w: i128, t: Q) -> i128 { (w * t.0).div_euclid(t.1) }
// w*t == a/b
fn eqf(w: i128, t: Q, a: i128, b: i128) -> bool { (w * t.0) * b == a * t.1 }
fn le(a: Q, b: Q) -> bool { a.0 * b.1 <= b.0 * a.1 }
fn main() {
    let mut fails = 0u64; let mut first: Vec<String> = vec![]; let mut count = 0u64;
    macro_rules! ck { ($c:expr, $s:expr) => { if !$c { fails += 1; if first.len() < 12 { first.push($s); } } } }
    let mut ns: Vec<i128> = (1..=300000i128).collect(); ns.extend((1_000_000..1_000_100).chain(10_000_000..10_000_100));
    for &n in &ns {
        for case in 0..2 {
            let b = case == 0;
            if n % 12 != if b { 1 } else { 3 } || n < if b { 25 } else { 27 } { continue; }
            count += 1;
            let m = n - 9; let lo = Q(1, n); let hi = Q(n - 1, m * n);
            let (s1, s2) = if b { assert!((n - 2) * (n - 7) % 6 == 0 && (n - 4) * (n - 9) % 4 == 0); ((n - 2) * (n - 7) / 6, (n - 4) * (n - 9) / 4) } else { assert!((n - 2) * (n - 9) % 6 == 0 && (n - 4) * (n - 7) % 4 == 0); ((n - 2) * (n - 9) / 6, (n - 4) * (n - 7) / 4) };
            let g = [n - 1, n - 3, n - 5, n - 6, n - 7, s1, s2];
            let t0 = lo; let t8 = Q(1, n - 8);
            let ts = if b { Q(n - 1, n * (n - 9)) } else { Q(n + 1, n * (n - 7)) };
            let g1 = if b { Q(n * n - n + 6, n * (n - 2) * (n - 7)) } else { Q(n * n - 3 * n + 4, n * (n - 4) * (n - 7)) };
            let g2 = if b { Q(n * n - 5 * n - 4, n * (n - 4) * (n - 9)) } else { Q(n * n - 3 * n - 6, n * (n - 2) * (n - 9)) };
            for (nm, t) in [("t0", t0), ("t8", t8), ("t*", ts), ("g1", g1), ("g2", g2)] { ck!(le(lo, t) && le(t, hi), format!("window {} N={} case {}", nm, n, case)); for (i, &w) in g.iter().enumerate() { ck!(good(n, w, t), format!("G[{}] bad at {} N={} case {}", i, nm, n, case)); } }
            ck!(le(g1, t8) && le(t8, g2), format!("t8 in J N={}", n));
            for (i, &w) in g.iter().enumerate() { ck!(fl(w, g1) == fl(w, g2), format!("floor J G[{}] N={} case {}", i, n, case)); }
            // length
            let c = if b { 272 } else { 240 };
            let den = n * (n - 2) * (n - 4) * (n - 7) * (n - 9);
            if n < 2_000_000 {
                // (g2-g1)*den == 80N-c
                let num = g2.0 * g1.1 - g1.0 * g2.1; let d = g2.1 * g1.1;
                // reduce: den divides d * something
                let gg = { let (mut x, mut y) = (num.abs(), d); while y != 0 { let t = x % y; x = y; y = t; } x };
                let gh = { let (mut x, mut y) = ((80 * n - c).abs(), den); while y != 0 { let t = x % y; x = y; y = t; } x };
                ck!(num / gg == (80 * n - c) / gh && d / gg == den / gh, format!("length N={} case {}", n, case));
            }
            if b { ck!(eqf(s1, g1, (n - 1) / 6 * n + 1, n), format!("A g1 N={}", n)); ck!(eqf(s2, g2, (n - 5) / 4 * n - 1, n), format!("B g2 N={}", n)); ck!(eqf(s2, ts, (n - 5) / 4 * n + 1, n), format!("B t* N={}", n)); ck!((n - 1) % 6 == 0 && (n - 5) % 4 == 0, format!("int")); }
            else { ck!(eqf(s2, g1, (n - 3) / 4 * n + 1, n), format!("D g1 N={}", n)); ck!(eqf(s1, g2, (n - 3) / 6 * n - 1, n), format!("E g2 N={}", n)); ck!(eqf(s2, ts, (n - 3) / 4 * n - 1, n), format!("D t* N={}", n)); ck!((n - 3) % 6 == 0 && (n - 3) % 4 == 0, format!("int2")); }
            // free speed: v = i N(N-8) with i N(N-8) < 2/(N l), l = (80N-c)/den
            // i_max = largest i with i*N*N*(N-8)*(80N-c) < 2*den
            let lhs1 = n * n * (n - 8) * (80 * n - c); let imax = (2 * den - 1) / lhs1;
            let bound = if b { n - 9 } else { n - 7 };
            ck!(8 * imax < bound, format!("8i bound N={} case {} imax {}", n, case, imax));
            if n <= 20000 { for i in 1..=imax.max(1) { let v = i * n * (n - 8); ck!(good(n, v, ts), format!("v t* N={} i={}", n, i)); } }
            ck!((n % 2 == 1), format!("odd"));
        }
        // Theorem A points and identities
        if n % 12 == 1 && n >= 25 {
            let m = n - 9; let a = (n - 2) * (n - 7) / 6; let bb = (n - 4) * (n - 9) / 4; let c1 = (n - 1) * (n - 6) / 6;
            let s = [n - 1, n - 3, n - 5, n - 7, a, bb, c1];
            let t0 = Q(1, n); let tr = Q(n - 1, m * n); let t1 = Q(n + 1, n * (n - 5)); let t2 = Q(n - 1, n * (n - 7));
            let g = Q((n - 1) * (n - 1) * (n - 6) - 36, n * (n - 1) * (n - 6) * (n - 7));
            for t in [t0, tr, t1, t2, g] { ck!(le(t0, t) && le(t, tr), format!("thmA window N={}", n)); for &w in &s { ck!(good(n, w, t), format!("thmA good N={}", n)); } }
            for &w in &s { ck!(fl(w, g) == fl(w, t2), format!("thmA floor N={}", n)); }
            // free speed: w=jNm/8, 8|jm, bad on all of [g,t2] needs w<2/(N*len)
            let jmax = (4 * (n - 1) * (n - 6) * (n - 7) - 1) / (9 * n * (n - 9));
            if n <= 30000 { for j in 1..=jmax + 2 { if (j * m) % 8 != 0 { continue; } let w = j * n * m / 8; let b1 = !good(n, w, t1); let b2 = !good(n, w, t2); ck!(!(b1 && b2), format!("thmA survivor N={} j={}", n, j)); } }
        }
    }
    for f in &first { println!("{}", f); }
    println!("SUMMARY lem cases_bc={} failures={}", count, fails);
}
