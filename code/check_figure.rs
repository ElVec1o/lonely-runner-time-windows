// Exact check of the numbers drawn in the figure of the worked eight-speed family
// (short version, Section "Outline of the proof of Theorem A").
// Family: N = 14 mod 84; pivots N-1, N-3, N-5, N-6; half-pivot 2N-15;
// Q1 = (N-4)(N-10)/4, Q2 = (N-2)(N-8)/6, Q3 = N(N-7)/7.  Hole c = 7.
// Coordinate near the hole: t(u) = 1/(N - 7 - u/N).  A speed w is good at t iff ||w t|| >= 1/N.
// All arithmetic is exact (i128 rationals).  Output: endpoints and PASS/FAIL lines.

fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }

#[derive(Clone, Copy, Debug)]
struct Q { n: i128, d: i128 }
fn q(n: i128, d: i128) -> Q { let g = gcd(n, d); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn add(a: Q, b: Q) -> Q { q(a.n * b.d + b.n * a.d, a.d * b.d) }
fn sub(a: Q, b: Q) -> Q { q(a.n * b.d - b.n * a.d, a.d * b.d) }
fn mulk(a: Q, k: i128) -> Q { q(a.n * k, a.d) }
fn divk(a: Q, k: i128) -> Q { q(a.n, a.d * k) }

// is speed w good at t(u), u = p/qd ?  t = N qd / (N(N-7) qd - p)
fn good(nn: i128, w: i128, u: Q) -> bool {
    let a = w * nn * u.d;
    let b = nn * (nn - 7) * u.d - u.n;
    assert!(b > 0);
    let r = a.rem_euclid(b);
    let d = r.min(b - r);
    nn * d >= b
}

fn f(x: Q) -> f64 { x.n as f64 / x.d as f64 }

fn main() {
    let mut all_ok = true;
    // negative control: a speed bad at t_7 = 1/(N-7) must be reported bad at u = 0
    for &nn in &[98i128, 434, 4214] {
        assert!(nn % 84 == 14);
        let piv: Vec<i128> = vec![nn - 1, nn - 3, nn - 5, nn - 6];
        let half = 2 * nn - 15;
        let q1 = (nn - 4) * (nn - 10) / 4;
        let q2 = (nn - 2) * (nn - 8) / 6;
        let q3 = nn * (nn - 7) / 7;
        assert!((nn - 4) * (nn - 10) % 4 == 0 && (nn - 2) * (nn - 8) % 6 == 0 && nn * (nn - 7) % 7 == 0);
        let speeds: Vec<i128> = piv.iter().cloned().chain([half, q1, q2, q3]).collect();
        let gl = q(-7 * nn, nn + 1);          // left end of the gap G_7  (z_L = 1)
        let gr = q(7 * nn, 2 * nn - 1);       // right end of G_7 (z_R = 2, half-pivot index 7 present)
        let a = q(-7 * nn * (nn - 7), nn * nn - 7); // left end of the bad interval of Q3
        let b = q(7 * nn * (nn - 7), nn * nn + 7);  // right end
        let len = sub(a, gl);
        let len_formula = q(42 * nn * nn, (nn + 1) * (nn * nn - 7));
        let ok_len = len.n == len_formula.n && len.d == len_formula.d;
        println!("N={} G7=[{:.4},{:.4}] Q3bad=({:.4},{:.4}) uncovered=[{:.4},{:.4}] len={:.5} formula_ok={}",
            nn, f(gl), f(gr), f(a), f(b), f(gl), f(a), f(len), ok_len);
        all_ok &= ok_len;
        // control: Q3 is divisible by N-7, so bad at u=0; the pivot N-6 is bad just left of G_7
        let c1 = !good(nn, q3, q(0, 1));
        let c2 = !good(nn, nn - 6, sub(gl, q(1, 1_000_000)));
        let c3 = !good(nn, half, add(gr, q(1, 1_000_000)));
        println!("  controls: Q3 bad at u=0 {}; N-6 bad just left of G7 {}; 2N-15 bad just right of G7 {}", c1, c2, c3);
        all_ok &= c1 && c2 && c3;
        // Q3 is good exactly at the end a (distance exactly 1/N) and bad just inside
        let e1 = good(nn, q3, a) && !good(nn, q3, add(a, q(1, 1_000_000)));
        let e2 = good(nn, q3, b) && !good(nn, q3, sub(b, q(1, 1_000_000)));
        println!("  Q3 bad set is exactly (a,b) at its ends: {} {}", e1, e2);
        all_ok &= e1 && e2;
        // all eight speeds good on the closed piece [gl, a]: 400 equally spaced points incl. ends
        let k = 400i128;
        let mut piece_ok = true;
        for i in 0..=k {
            let u = add(gl, divk(mulk(len, i), k));
            for &w in &speeds { if !good(nn, w, u) { piece_ok = false; } }
        }
        println!("  all 8 speeds good at 401 points of [left end of G7, a]: {}", piece_ok);
        all_ok &= piece_ok;
        // pivots, half-pivot, Q1, Q2 good on all of G_7 (2000 points); Q3 bad on (a, gr] sample
        let span = sub(gr, gl);
        let mut rest_ok = true; let mut q3_cov = true;
        for i in 0..=2000i128 {
            let u = add(gl, divk(mulk(span, i), 2000));
            for &w in &speeds[..7] { if !good(nn, w, u) { rest_ok = false; } }
            if f(u) > f(a) + 1e-9 && !(!good(nn, q3, u)) { q3_cov = false; }
        }
        println!("  other seven speeds good on G7 (2001 pts): {}; Q3 bad on sampled points right of a: {}", rest_ok, q3_cov);
        all_ok &= rest_ok && q3_cov;
    }
    // limit picture at hole 7: R(7) = [-7, 7/2]; L_7(Q3) = [(r-1)s,(r+1)s] with r = -Q3(7) = 0, s = 7
    println!("limit: R(7)=[-7,3.5], L7(Q3)=[-7,7]; left ends coincide");
    println!("{}", if all_ok { "ALL PASS" } else { "FAIL" });
}
