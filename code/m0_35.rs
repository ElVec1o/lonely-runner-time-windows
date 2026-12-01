// m0(k) = max{x : phi(x) <= 9k-2} for k = 5 (control, Table value 150) and k = 35.
// Sieve to 2*10^7. Beyond the sieve: n <= 2*phi(n)^2 (so phi(n) <= 313 forces n <= 195938),
// and also the Rosser-Schoenfeld bound quoted in the paper (printed at the sieve end).
// Also lists every m in [695, m0(35)) for which phi(q) >= 314 for all q in (m, m+35].
// Computed, not Lean. Build: rustc -O -C overflow-checks=on code/m0_35.rs -o <bin>/m0_35
const L: usize = 20_000_000;

fn main() {
    let mut f: Vec<u32> = (0..=L as u32).collect();
    for p in 2..=L {
        if f[p] == p as u32 {
            let mut x = p;
            while x <= L { f[x] -= f[x] / p as u32; x += p; }
        }
    }
    // control of the sieve against a direct gcd count
    fn gcd(a: usize, b: usize) -> usize { if b == 0 { a } else { gcd(b, a % b) } }
    for n in 1..=2000usize {
        assert_eq!(f[n] as usize, (1..=n).filter(|&a| gcd(a, n) == 1).count());
    }
    // n <= 2 phi(n)^2 on the whole sieved range
    for n in 1..=L { assert!(n as u64 <= 2 * (f[n] as u64) * (f[n] as u64)); }

    let m0 = |k: u32| (1..=L).rev().find(|&x| f[x] <= 9 * k - 2).unwrap();
    assert_eq!(m0(5), 150, "control against the table");
    println!("m0(5) = {} (table: 150)", m0(5));
    let a = m0(35);
    println!("m0(35) = {} , phi = {} (threshold phi <= 313)", a, f[a]);
    println!("2*313^2 = {}", 2u64 * 313 * 313);
    let ll = (L as f64).ln().ln();
    let rs = L as f64 / (0.5772156649015329f64.exp() * ll + 2.51 / ll);
    println!("quoted lower bound at n = 2*10^7: {:.0} (> 313)", rs);

    let holds = |m: usize| (m + 1..=m + 35).all(|q| f[q] >= 314);
    let good: Vec<usize> = (695..a).filter(|&m| holds(m)).collect();
    println!("m in [695,{}) satisfying the hypothesis for k=35: {} {:?}", a, good.len(), good);
    assert!(!holds(a - 1), "hypothesis fails at m0-1");
    assert!((a..195_938).all(holds), "hypothesis holds from m0 up to the Lean threshold");
    println!("hypothesis holds for all m in [{}, 195938); fails at m = {}", a, a - 1);
}
