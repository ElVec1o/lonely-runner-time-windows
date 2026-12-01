// UNTRUSTED generator of J8/CertData/*.lean, J8/CertAll.lean, J8/SevenData.lean.
// usage: gencert SigmaLean SigmaA.txt certA.txt OUT_J8_DIR PER_MODULE LISTDIR
// Everything it writes is checked again by the Lean kernel.
use std::fmt::Write as _;
use std::fs;

#[derive(Clone)]
struct Fm { p: u64, h: u64, codes: Vec<u64> }
type D5 = [i128; 5];

fn dec(i: u64) -> D5 {
    [(i % 16) as i128, (i / 16 % 16) as i128, (i / 256 % 4096) as i128,
     (i / 1048576 % 4096) as i128 - 2048, (i / 4294967296) as i128 - 2048]
}
fn qd(d: &D5, n: i128) -> (i128, i128) {
    let dd = d[1] - d[0];
    ((d[2] * (n - d[1]) + d[3] - d[4]) * (n - d[0]) - d[3] * dd, dd)
}
fn bits(m: u64) -> Vec<i128> { (0..9).filter(|a| m >> a & 1 == 1).map(|a| a as i128).collect() }
// speeds in the order used by the Lean checker; None if not integral
fn speeds(p: &[i128], h: &[i128], big: &[D5], n: i128) -> Option<Vec<i128>> {
    let mut v = vec![];
    for &a in p { v.push(n - a); }
    for &a in h { v.push(2 * n - (2 * a + 1)); }
    for d in big {
        let dd = d[1] - d[0];
        let num = d[2] * (n - d[1]) + d[3] - d[4];
        if num % dd != 0 { return None; }
        v.push(num / dd * (n - d[0]) - d[3]);
    }
    Some(v)
}
fn key(p: &[i128], h: &[i128], big: &[D5]) -> (Vec<i128>, Vec<i128>, Vec<Vec<i128>>) {
    let mut q: Vec<Vec<i128>> = big.iter().map(|d| (0..3).map(|k| {
        let (a, dd) = qd(d, 1000 + k); assert!(2520 % dd == 0); a * (2520 / dd) }).collect()).collect();
    q.sort();
    let mut p = p.to_vec(); p.sort();
    let mut h = h.to_vec(); h.sort();
    (p, h, q)
}
fn ev(p: &[i128], y: i128) -> i128 { p.iter().rev().fold(0i128, |a, &c| a.checked_mul(y).unwrap().checked_add(c).unwrap()) }
fn interp(y0: i128, v: &[i128]) -> Vec<i128> {
    let d1 = v[1] - v[0]; let d2 = v[2] - 2 * v[1] + v[0];
    assert!(v[3] == v[0] + 3 * d1 + 3 * d2 && d2 % 2 == 0, "floor not an integer quadratic");
    let a = d2 / 2; let b = d1 - a * (2 * y0 + 1); let c = v[0] - b * y0 - a * y0 * y0;
    let mut q = vec![c, b, a];
    while q.len() > 1 && *q.last().unwrap() == 0 { q.pop(); }
    q
}
fn floors(w: &dyn Fn(i128) -> Vec<i128>, tn: &[i128], td: &[i128]) -> Vec<Vec<i128>> {
    let y0 = 40;
    let s: Vec<(Vec<i128>, i128, i128)> = (0..4).map(|i| { let y = y0 + i; (w(y), ev(tn, y), ev(td, y)) }).collect();
    (0..s[0].0.len()).map(|j| {
        let v: Vec<i128> = s.iter().map(|(w, a, b)| { assert!(*b > 0); (w[j] * a).div_euclid(*b) }).collect();
        interp(y0, &v)
    }).collect()
}
fn int(x: i128) -> String { if x < 0 { format!("({})", x) } else { x.to_string() } }
fn lst(p: &[i128]) -> String { format!("[{}]", p.iter().map(|&x| int(x)).collect::<Vec<_>>().join(",")) }
fn lpoly(z: &[Vec<i128>]) -> String { format!("[{}]", z.iter().map(|p| lst(p)).collect::<Vec<_>>().join(",")) }

fn parse_lean(src: &str, name: &str) -> Vec<Fm> {
    let tag = format!("noncomputable def {} : List Fm := [", name);
    let at = src.find(&tag).expect("def") + tag.len();
    let line = src[at..].lines().next().unwrap();
    line.split('⟨').skip(1).map(|s| {
        let s = &s[..s.find('⟩').unwrap()];
        let mut it = s.splitn(3, ',');
        let p = it.next().unwrap().parse().unwrap();
        let h = it.next().unwrap().parse().unwrap();
        let c = it.next().unwrap().trim_matches(|c| c == '[' || c == ']');
        Fm { p, h, codes: c.split(',').map(|x| x.trim().parse().unwrap()).collect() }
    }).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let sig = fs::read_to_string(&a[1]).unwrap();
    let sa = parse_lean(&sig, "SA");
    assert_eq!(sa.len(), 455);
    // SigmaA.txt keys
    let nums = |s: &str| -> Vec<i128> { s.split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect() };
    let mut tab = std::collections::HashMap::new();
    for (i, l) in fs::read_to_string(&a[2]).unwrap().lines().enumerate() {
        let f: Vec<&str> = l.split('|').collect();
        let p = nums(&f[1][2..]); let h = nums(&f[2][2..]);
        let big: Vec<D5> = f[3][2..].split(';').filter(|x| !x.is_empty()).map(|m| { let v = nums(m); [v[0], v[1], v[2], v[3], v[4]] }).collect();
        assert!(tab.insert(key(&p, &h, &big), i).is_none(), "duplicate family");
    }
    assert_eq!(tab.len(), 455);
    // certificates by family index
    let mut certs: Vec<Vec<(i128, i128, Vec<i128>, Vec<i128>, Vec<Vec<i128>>)>> = vec![vec![]; 455];
    let mut total = 0;
    for l in fs::read_to_string(&a[3]).unwrap().lines() {
        let f: Vec<&str> = l.split_whitespace().collect();
        assert_eq!(f[2], "2520");
        let z = f[6].split(';').map(|x| nums(x)).collect();
        certs[f[0].parse::<usize>().unwrap()].push((f[1].parse().unwrap(), f[3].parse().unwrap(), nums(f[4]), nums(f[5]), z));
        total += 1;
    }
    let out = &a[4];
    let per: usize = a[5].parse().unwrap();
    fs::create_dir_all(format!("{}/CertData", out)).unwrap();
    let mut used = vec![false; 455];
    let mut mods: Vec<Vec<(usize, String, usize)>> = vec![vec![]];
    let mut cur = 0; let mut maxfam = 0; let mut y1hist = [0usize; 3];
    for (k, f) in sa.iter().enumerate() {
        let p = bits(f.p); let h = bits(f.h);
        let big: Vec<D5> = f.codes.iter().map(|&c| dec(c)).collect();
        let idx = *tab.get(&key(&p, &h, &big)).expect("Lean family not in SigmaA.txt");
        assert!(!used[idx]); used[idx] = true;
        let mut cs = certs[idx].clone();
        cs.sort_by_key(|c| c.0);
        let mask: Vec<i128> = (0..2520).filter(|&r| (0..3).all(|i| speeds(&p, &h, &big, r + 2520 * (40 + i)).is_some())).collect();
        assert_eq!(mask, cs.iter().map(|c| c.0).collect::<Vec<_>>(), "residue mismatch family {}", k);
        maxfam = maxfam.max(cs.len());
        const SEG: usize = 150;
        let mut s = String::new();
        writeln!(s, "noncomputable def f{} : Fm := ⟨{},{},[{}]⟩", k, f.p, f.h, f.codes.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")).unwrap();
        let mut lines = vec![];
        for (r, y1, tn, td, zold) in cs.iter() {
            let w = |y: i128| speeds(&p, &h, &big, r + 2520 * y).unwrap();
            let z = floors(&w, tn, td);
            let mut x = z.clone(); x.sort();
            let mut o: Vec<Vec<i128>> = zold.iter().map(|q| { let mut q = q.clone(); while q.len() > 1 && *q.last().unwrap() == 0 { q.pop(); } q }).collect(); o.sort();
            assert_eq!(x, o, "floors differ from certA family {} r {}", k, r);
            y1hist[(*y1 as usize).min(2)] += 1;
            lines.push(format!("⟨{},{},{},{},{}⟩", r, y1, lst(tn), lst(td), lpoly(&z)));
        }
        let nseg = (cs.len() + SEG - 1) / SEG;
        let size = (cs.len() + nseg - 1) / nseg;
        let starts: Vec<usize> = (0..nseg).map(|i| i * size).collect();
        let los: Vec<i128> = starts.iter().map(|&j| if j == 0 { 0 } else { cs[j].0 }).collect();
        let mut glue = String::new();
        for i in 0..nseg {
            let a0 = starts[i]; let a1 = if i + 1 < nseg { starts[i + 1] } else { cs.len() };
            let lo = los[i]; let hi = if i + 1 < nseg { los[i + 1] } else { 2520 };
            writeln!(s, "noncomputable def c{}_{} : List Ct := [\n{}]", k, i, lines[a0..a1].join(",\n")).unwrap();
            writeln!(s, "theorem s{}_{} : walk (spOf f{}) {} {} c{}_{} = true := by decide +kernel", k, i, k, hi - 1, hi - lo, k, i).unwrap();
            let t = format!("(covR_of_walk _ {} {} _ s{}_{})", lo, hi - lo, k, i);
            glue = if i == 0 { t } else { format!("(CovR.glue {} {})", glue, t) };
        }
        writeln!(s, "theorem ok{} : FamCert f{} := ⟨by decide +kernel, {}⟩", k, k, glue).unwrap();
        if cur > 0 && cur + cs.len() > per { mods.push(vec![]); cur = 0; }
        cur += cs.len();
        mods.last_mut().unwrap().push((k, s, cs.len()));
    }
    assert!(used.iter().all(|&u| u));
    let mut list = String::new();
    for (m, fams) in mods.iter().enumerate() {
        let name = format!("C{:03}", m);
        let mut s = String::new();
        s += "/- generated by code/j8_lean/gencert.rs; checked by the kernel -/\nimport LRSpectrumFull.J8.Cert\nset_option autoImplicit false\nset_option maxRecDepth 100000\n";
        writeln!(s, "namespace J8.CertData.{}\nopen J8 J8.C", name).unwrap();
        for (_, t, _) in fams { s += t; }
        writeln!(s, "noncomputable def S : List Fm := [{}]", fams.iter().map(|x| format!("f{}", x.0)).collect::<Vec<_>>().join(",")).unwrap();
        writeln!(s, "theorem cert : AllCert S := ⟨{}, trivial⟩", fams.iter().map(|x| format!("ok{}", x.0)).collect::<Vec<_>>().join(", ")).unwrap();
        writeln!(s, "end J8.CertData.{}", name).unwrap();
        fs::write(format!("{}/CertData/{}.lean", out, name), s).unwrap();
        writeln!(list, "{} fams={} certs={}", name, fams.len(), fams.iter().map(|x| x.2).sum::<usize>()).unwrap();
    }
    let names: Vec<String> = (0..mods.len()).map(|m| format!("C{:03}", m)).collect();
    let mut s = String::new();
    s += "/- generated by code/j8_lean/gencert.rs.  Coverage: the chunks concatenate to exactly `SA`\n(checked by `rfl` against `J8/Run/Sigma`), and each chunk is certified. -/\nimport LRSpectrumFull.J8.CertLink\n";
    for n in &names { writeln!(s, "import LRSpectrumFull.J8.CertData.{}", n).unwrap(); }
    s += "set_option autoImplicit false\nset_option maxRecDepth 100000\nnamespace J8\nopen J8.C J8.CertData\n";
    writeln!(s, "noncomputable def chunks : List (List Fm) := [{}]", names.iter().map(|n| format!("{}.S", n)).collect::<Vec<_>>().join(", ")).unwrap();
    s += "theorem SA_eq_chunks : SA = chunks.flatten := by exact rfl\n";
    writeln!(s, "theorem chunks_cert : ∀ S ∈ chunks, AllCert S := by\n  intro S hS\n  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hS\n  rcases hS with {}", names.iter().map(|_| "rfl").collect::<Vec<_>>().join(" | ")).unwrap();
    for n in &names { writeln!(s, "  · exact {}.cert", n).unwrap(); }
    s += "/-- **Module 9.** -/\ntheorem certSA : CertSA :=\n  certSA_of (SA_eq_chunks ▸ allCert_flatten chunks chunks_cert)\nend J8\n";
    fs::write(format!("{}/CertAll.lean", out), s).unwrap();
    fs::write(format!("{}/certbuildlist.txt", a[6]), list).ok();
    println!("families 455 certs_in {} certs_written {} modules {} maxfam {} y1hist {:?}", total, mods.iter().flatten().map(|x| x.2).sum::<usize>(), mods.len(), maxfam, y1hist);
}
