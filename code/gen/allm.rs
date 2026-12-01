// Generator: parse the certificate file, minimal per-leaf b (first class member with all conditions), splitting tree.
const K: i128 = 35;
#[derive(Clone, Debug)]
struct Leaf { nu: i128, m: i128, n0: i128, h: Vec<i128>, s: Vec<[i128;5]>, c: Vec<(usize,i128,i128)>, b: i128 }
fn parse(line: &str) -> Leaf {
    let t: Vec<&str> = line.split_whitespace().collect();
    assert!(t.len()==15 && t[0]=="CERT" && t[2]=="35");
    let num = |x: &str| -> i128 { x.parse().unwrap() };
    Leaf { nu: num(t[4]), m: num(t[6]), n0: num(t[8]), h: t[10].split(',').map(num).collect(),
      s: t[12].split(';').map(|r| { let v: Vec<i128> = r.split(',').map(num).collect(); [v[0],v[1],v[2],v[3],v[4]] }).collect(),
      c: t[14].split(';').map(|r| { let v: Vec<i128> = r.split(',').map(num).collect(); (v[0] as usize, v[1], v[2]) }).collect(), b: 0 }
}
type Q = (i128,i128,i128,i128); // c0,c1,c2,D
fn speeds(l: &Leaf, b: i128) -> Vec<Q> {
    let mm = l.m; let mut v = Vec::new();
    for a in 0..=K { if !l.h.contains(&a) { v.push((b-a, mm, 0, 1)); } }
    for r in &l.s { let (d,a,n,q,rr) = (r[0],r[1],r[2],r[3],r[4]);
        v.push(((b-a)*(n*b-q)+rr*d, (b-a)*n*mm + mm*(n*b-q), mm*n*mm, d)); }
    v
}
fn mul3(a: (i128,i128,i128), p: Q) -> [i128;5] { [a.0*p.0, a.0*p.1+a.1*p.0, a.0*p.2+a.1*p.1+a.2*p.0, a.1*p.2+a.2*p.1, a.2*p.2] }
fn pos(c: &[i128]) -> bool { c[0] > 0 && c.iter().all(|&x| x >= 0) }
fn check(l: &Leaf, b: i128) -> bool {
    let mm = l.m; if b < 2*K+2 { return false; }
    let s0 = (b - l.nu).div_euclid(mm);
    let w = speeds(l, b);
    if w.len() as i128 > K { return false; }
    let m0 = b - K - 1;
    for p in &w { let d = p.3; if !pos(&[p.0 - d*m0, p.1 - d*mm, p.2]) { return false; }
        for u in 0..3 { if (p.0 + p.1*u + p.2*u*u) % d != 0 { return false; } } }
    let z = |c: &(usize,i128,i128)| (c.1 + c.2*s0, c.2);
    let zn = |zz: (i128,i128), e: i128| (zz.0*b + e, zz.0*mm + zz.1*b, zz.1*mm);
    for c in &l.c { let zz = z(c); if zz.0 < 0 || zz.1 < 0 { return false; } }
    { let c = &l.c[0]; let p = w[c.0]; let q = zn(z(c), -1);
      if !pos(&[p.0 - p.3*q.0, p.1 - p.3*q.1, p.2 - p.3*q.2]) { return false; } }
    for j in 0..l.c.len()-1 {
        let (c, c2) = (&l.c[j], &l.c[j+1]); let p = w[c.0]; let p2 = w[c2.0];
        let x = mul3(zn(z(c),1), p2); let y = mul3(zn(z(c2),-1), p);
        let e: Vec<i128> = (0..5).map(|i| p.3*x[i] - p2.3*y[i]).collect();
        if !pos(&e) { return false; }
    }
    { let c = l.c.last().unwrap(); let p = w[c.0];
      let x = mul3(zn(z(c),1), (m0, mm, 0, 1)); let y = mul3((b-1, mm, 0), p);
      let e: Vec<i128> = (0..5).map(|i| p.3*x[i] - y[i]).collect();
      if !pos(&e) { return false; } }
    true
}
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a } else { gcd(b, a % b) } }
const NSTAR: i128 = 731;
#[derive(Debug)]
enum T { Leaf(usize), Thr(i128, usize, Box<T>), Split(i128, Vec<T>), Empty }
struct St { nodes: usize, lv: usize, thr: usize, sp: usize, empty: usize, used: std::collections::BTreeSet<usize>, maxm: i128, fail: usize, allowed: Vec<usize>, nstar: i128 }
fn first_ge(r: i128, m: i128, lo: i128) -> i128 { lo + (r - lo).rem_euclid(m) }
fn build(ls: &[Leaf], comp: &[usize], r: i128, m: i128, hi: i128, st: &mut St) -> T {
    st.nodes += 1; if m > st.maxm { st.maxm = m; }
    assert!(st.nodes < 3_000_000, "tree too large");
    let lo = first_ge(r, m, st.nstar);
    if lo >= hi { st.empty += 1; return T::Empty; }
    // direct leaf
    let mut best: Option<usize> = None;
    for &i in comp { let l = &ls[i]; if m % l.m == 0 && r % l.m == l.nu && (best.is_none() || l.b < ls[best.unwrap()].b) { best = Some(i); } }
    if let Some(i) = best {
        let t = ls[i].b;
        if t <= lo { st.lv += 1; st.used.insert(i); return T::Leaf(i); }
        if t < hi { st.thr += 1; st.used.insert(i); let sub = build(ls, comp, r, m, t, st); return T::Thr(t, i, Box::new(sub)); }
    }
    // split: among compatible leaves with b below hi, take the one with the smallest extra factor
    let mut bl: Option<(i128, i128, usize)> = None;
    for &i in comp { let l = &ls[i]; if l.b >= hi { continue; } let f = l.m / gcd(l.m, m); if f == 1 { continue; }
        let key = (f, l.b, i); if bl.is_none() || key < bl.unwrap() { bl = Some(key); } }
    let p = match bl { Some((f,_,_)) => { let mut p = 2; while f % p != 0 { p += 1; } p } None => { let mut p = 2; while m % p == 0 { p += 1; while (2..p).any(|d| p % d == 0) { p += 1; } } if hi == i128::MAX { st.fail += 1; if st.fail < 5 { println!("OPEN r={r} m={m}"); } return T::Empty; } p } };
    st.sp += 1;
    let mut ch = Vec::new();
    for j in 0..p { let r2 = r + j*m; let m2 = m*p;
        let sub: Vec<usize> = comp.iter().cloned().filter(|&i| { let l = &ls[i]; let g = gcd(l.m, m2); r2 % g == l.nu % g }).collect();
        ch.push(build(ls, &sub, r2, m2, hi, st)); }
    T::Split(p, ch)
}

fn iz(x: i128) -> String { if x < 0 { format!("({})", x) } else { x.to_string() } }
fn leaf_lean(l: &Leaf) -> String {
    let s0 = (l.b - l.nu) / l.m;
    let h: Vec<String> = l.h.iter().map(|x| x.to_string()).collect();
    let s: Vec<String> = l.s.iter().map(|r| format!("({},{},{},{},{})", iz(r[0]), iz(r[1]), iz(r[2]), iz(r[3]), iz(r[4]))).collect();
    let c: Vec<String> = l.c.iter().map(|c| format!("({},{},{})", c.0, iz(c.1 + c.2*s0), iz(c.2))).collect();
    format!("  {{ nu := {}, M := {}, b := {},\n    H := [{}],\n    S := [{}],\n    C := [{}] }}", l.nu, l.m, l.b, h.join(","), s.join(", "), c.join(","))
}
fn chunk_lean(name: &str, ls: &[Leaf], ids: &[usize]) -> String {
    let body: Vec<String> = ids.iter().map(|&i| leaf_lean(&ls[i])).collect();
    format!("/- Generated by code/gen/allm.rs from code/gen/cert_k35.txt (leaves {:?}). -/\nimport LRSpectrumFull.AllM.Core\n\nnamespace LRSpectrumFull.AllM\n\ndef {} : List LeafD := [\n{}]\n\ntheorem {}_ok : {}.all leafOK = true := by decide +kernel\n\nend LRSpectrumFull.AllM\n", ids, name, body.join(",\n"), name, name)
}
fn tree_lean(t: &T, pos: &std::collections::HashMap<usize,usize>, ind: usize, out: &mut String) {
    match t {
        T::Empty => out.push_str(".empty"),
        T::Leaf(i) => out.push_str(&format!(".leaf {}", pos[i])),
        T::Thr(th, i, sub) => { out.push_str(&format!(".thr {} {} (", th, pos[i])); tree_lean(sub, pos, ind+1, out); out.push(')'); }
        T::Split(p, ch) => { out.push_str(&format!(".split {} [", p)); for (j, c) in ch.iter().enumerate() { if j > 0 { out.push(','); } out.push('\n'); for _ in 0..ind+1 { out.push(' '); } tree_lean(c, pos, ind+1, out); } out.push(']'); }
    }
}
const CHUNK: usize = 10;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let txt = std::fs::read_to_string(&a[1]).unwrap();
    let dir = a[2].clone();
    let mut ls: Vec<Leaf> = txt.lines().filter(|l| l.starts_with("CERT")).map(parse).collect();
    for l in ls.iter_mut() {
        let mut b = l.nu; while b < 2*K+2 { b += l.m; }
        while !check(l, b) { b += l.m; assert!(b <= l.n0 + l.m, "no b <= N0"); }
        assert!(check(l, b + l.m) && check(l, b + 7*l.m));
        l.b = b;
    }
    let mut st = St { nodes:0, lv:0, thr:0, sp:0, empty:0, used: Default::default(), maxm: 0, fail: 0, allowed: vec![], nstar: 731 };
    let comp: Vec<usize> = (0..ls.len()).collect();
    let tree = build(&ls, &comp, 0, 1, i128::MAX, &mut st);
    assert!(st.fail == 0);
    let used: Vec<usize> = st.used.iter().cloned().collect();
    let big = *used.iter().max_by_key(|&&i| (ls[i].c.len(), ls[i].s.len())).unwrap();
    let bigb = *used.iter().max_by_key(|&&i| ls[i].b).unwrap();
    let mxd = used.iter().map(|&i| ls[i].c.len()).sum::<usize>();
    println!("nodes {} used {} links {} biggest leaf {} (links {} S {}) largest-b leaf {} b {}", st.nodes, used.len(), mxd, big, ls[big].c.len(), ls[big].s.len(), bigb, ls[bigb].b);
    std::fs::write(format!("{dir}/ProbeBig.lean"), chunk_lean("probeBig", &ls, &[big])).unwrap();
    let mut pos = std::collections::HashMap::new();
    for (k, &i) in used.iter().enumerate() { pos.insert(i, k); }
    let n = used.chunks(CHUNK).count();
    for (k, ids) in used.chunks(CHUNK).enumerate() {
        std::fs::write(format!("{dir}/Cert{k:03}.lean"), chunk_lean(&format!("cert{k:03}"), &ls, ids)).unwrap();
    }
    // All
    let mut s = String::from("/- Generated: header table and splitting tree. -/\n");
    for k in 0..n { s.push_str(&format!("import LRSpectrumFull.AllM.Cert{k:03}\n")); }
    s.push_str("\nnamespace LRSpectrumFull.AllM\n\ndef hdrs : List Hdr := [\n");
    let hd: Vec<String> = used.iter().map(|&i| format!("({},{},{})", ls[i].m, ls[i].nu, ls[i].b)).collect();
    s.push_str(&hd.chunks(6).map(|c| format!("  {}", c.join(", "))).collect::<Vec<_>>().join(",\n"));
    s.push_str("]\n\ndef chunks : List (List LeafD) := [\n");
    s.push_str(&(0..n).map(|k| format!("  cert{k:03}")).collect::<Vec<_>>().join(",\n"));
    s.push_str("]\n\ntheorem chunks_ok : ∀ c ∈ chunks, c.all leafOK = true := by\n  unfold chunks\n  simp only [List.forall_mem_cons]\n  exact ⟨");
    s.push_str(&(0..n).map(|k| format!("cert{k:03}_ok")).collect::<Vec<_>>().join(",\n    "));
    s.push_str(",\n    List.forall_mem_nil _⟩\n\ntheorem hdrs_eq : hdrs = chunks.flatMap (fun c => c.map LeafD.hdr) := by decide +kernel\n\ntheorem hdrs_valid : ∀ x ∈ hdrs, Valid x := by\n  intro x hx\n  rw [hdrs_eq] at hx\n  obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx\n  exact valid_of_all c (chunks_ok c hc) x hxc\n\ndef tree : Tree :=\n ");
    tree_lean(&tree, &pos, 1, &mut s);
    s.push_str("\n\ntheorem tree_ok : check hdrs tree 0 1 none = true := by decide +kernel\n\n/-- Every `N ≥ 731` has at most 35 speeds above `N - 36` covering the window. -/\ntheorem good35 : ∀ N, 731 ≤ N → Good35 N := tree_sound hdrs hdrs_valid tree tree_ok\n\nend LRSpectrumFull.AllM\n");
    std::fs::write(format!("{dir}/All.lean"), s).unwrap();
    println!("chunks {}", n);
}
