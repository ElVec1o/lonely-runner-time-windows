// Exact search for a counterexample to the window statement, in x = tN.
// usage: jcover K M NOFF B HN HD ENDM
//   N = M+NOFF, speeds in (M, B], window x in [1, (N-1)/ENDM], speed v bad iff |v x - z N| < HN/HD.
// Exhaustive over all sets of <= K speeds <= B (branch on the leftmost uncovered point).
struct S { k: usize, m: i128, n: i128, b: i128, hn: i128, hd: i128, em: i128, nodes: u64, cap: u64 }
// right end (num,den) of the bad interval of v containing p/q, if any
fn bad(s: &S, v: i128, p: i128, q: i128) -> Option<(i128, i128)> {
    let nq = s.n * q;
    let a = v * p;
    let z0 = a.div_euclid(nq);
    for z in [z0, z0 + 1] {
        if (a - z * nq).abs() * s.hd < s.hn * q {
            return Some((z * s.n * s.hd + s.hn, v * s.hd));
        }
    }
    None
}
fn dfs(s: &mut S, ch: &mut Vec<i128>, mut p: i128, mut q: i128) -> bool {
    s.nodes += 1;
    if s.nodes > s.cap { return false; }
    loop {
        if p * s.em > (s.n - 1) * q { return true; }
        let mut moved = false;
        for &v in ch.iter() {
            if let Some((a, b)) = bad(s, v, p, q) { p = a; q = b; moved = true; break; }
        }
        if !moved { break; }
    }
    if ch.len() == s.k { return false; }
    for v in (s.m + 1)..=s.b {
        if let Some((a, b)) = bad(s, v, p, q) {
            ch.push(v);
            if dfs(s, ch, a, b) { return true; }
            ch.pop();
        }
    }
    false
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let g = |i: usize| a[i].parse::<i128>().unwrap();
    // batch: K Mlo Mhi NOFF B HN HD ENDSHIFT  (ENDM = m + ENDSHIFT)
    let (k, lo, hi, noff, b, hn, hd, es) = (g(1) as usize, g(2), g(3), g(4), g(5), g(6), g(7), g(8));
    for m in lo..=hi {
        let mut s = S { k, m, n: m + noff, b, hn, hd, em: m + es, nodes: 0, cap: 400_000_000 };
        let mut ch = Vec::new();
        let r = dfs(&mut s, &mut ch, 1, 1);
        let status = if r { "COVER-FOUND" } else if s.nodes > s.cap { "UNRESOLVED(node cap)" } else { "no-cover" };
        println!("k={} m={} N={} B={} level={}/{} end=(N-1)/{} {} nodes={} {:?}", k, m, s.n, b, hn, hd, s.em, status, s.nodes, if r { ch } else { vec![] });
        use std::io::Write; std::io::stdout().flush().unwrap();
    }
}
