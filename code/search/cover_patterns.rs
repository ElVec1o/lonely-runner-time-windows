// gm: GENERALIZED first-order (large N) model for coverings of the J(k) window, plus exact instantiation.
// Window x = N - 1/t in [0, kN/(N-1)].  First-order speeds w = zN - beta (1<=z<=ZMAX) cover x in ((beta-1)/z,(beta+1)/z).
// Holes = touching points of an irredundant first-order chain (any rational position), with u-range [-x0/zL, x0/zR]
// (u = N(x-x0); right end of window: [-k/zL, k]; x0=0: the point u=0).
// Big speeds w(N) = (N^2 + lam N + kap)/s : at each position x of the class x0 + sZ the bad interval in u is
// ((rho-1)s,(rho+1)s), rho(x) = -(x^2+lam x+kap)/s, with rho(x)*den(x) integral at EVERY class position (checked exactly).
// Plugs: one speed covering one hole entirely.  b = k - |F| big speeds/plugs.  strict: open intervals cover closed ranges.
// usage: gm K ZMAX NMAX strict|weak [inst N0 NSPAN] [maxsol]
use std::cmp::Ordering;
use std::env;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Q { n: i128, d: i128 }
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: i128, d: i128) -> Q { assert!(d != 0); let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn qi(n: i128) -> Q { Q { n, d: 1 } }
impl Q {
    fn add(self, o: Q) -> Q { q(self.n * o.d + o.n * self.d, self.d * o.d) }
    fn sub(self, o: Q) -> Q { q(self.n * o.d - o.n * self.d, self.d * o.d) }
    fn mul(self, o: Q) -> Q { q(self.n * o.n, self.d * o.d) }
    fn div(self, o: Q) -> Q { q(self.n * o.d, self.d * o.n) }
    fn neg(self) -> Q { Q { n: -self.n, d: self.d } }
    fn c(self, o: Q) -> Ordering { (self.n * o.d).cmp(&(o.n * self.d)) }
    fn lt(self, o: Q) -> bool { self.c(o) == Ordering::Less }
    fn le(self, o: Q) -> bool { self.c(o) != Ordering::Greater }
    fn floor(self) -> i128 { let d = self.n / self.d; if self.n % self.d != 0 && self.n < 0 { d - 1 } else { d } }
    fn f(self) -> f64 { self.n as f64 / self.d as f64 }
}
#[derive(Clone, Debug)]
struct Hole { x: Q, el: Q, er: Q, zl: i128, zr: i128 } // zr = 0 marks window right end, x=0 point
#[derive(Clone, Debug)]
struct Cand { s: Q, lam: Q, kap: Q, plug: Option<usize>, cov: Vec<(usize, Q, Q)> } // cov: (hole, lo, hi) open u-intervals
const BIG: i128 = 1 << 40;

fn configs(k: i128, zmax: i128, ch: &mut Vec<(i128, i128)>, holes: &mut Vec<Hole>, fprev: Q, f: Q, lastz: i128, out: &mut Vec<(Vec<(i128, i128)>, Vec<Hole>)>) {
    let kq = qi(k);
    if kq.lt(f) { out.push((ch.clone(), holes.clone())); return; }
    if f == kq { let mut h = holes.clone(); h.push(Hole { x: kq, el: kq.div(qi(lastz)), er: kq, zl: lastz, zr: 0 }); out.push((ch.clone(), h)); return; }
    if ch.len() as i128 >= k - 1 { return; }
    for z in 1..=zmax {
        // lo = (beta-1)/z <= f, lo > fprev, hi=(beta+1)/z > f
        let bmax = (f.mul(qi(z))).floor() + 1; // beta-1 <= f z
        for beta in (bmax - 3).max(0)..=bmax {
            if z == 1 && beta > k { continue; }
            let lo = q(beta - 1, z); let hi = q(beta + 1, z);
            if !(lo.le(f) && fprev.lt(lo) && f.lt(hi)) { continue; }
            if ch.contains(&(z, beta)) { continue; }
            ch.push((z, beta));
            let touched = lo == f;
            if touched { holes.push(Hole { x: f, el: f.div(qi(lastz)), er: f.div(qi(z)), zl: lastz, zr: z }); }
            configs(k, zmax, ch, holes, f, hi, z, out);
            if touched { holes.pop(); }
            ch.pop();
        }
    }
}
fn all_configs(k: i128, zmax: i128) -> Vec<(Vec<(i128, i128)>, Vec<Hole>)> {
    let mut out = Vec::new();
    for z in 1..=zmax { for beta in 0..=1 {
        let mut ch = vec![(z, beta)]; let mut holes = vec![];
        if beta == 1 { holes.push(Hole { x: qi(0), el: qi(0), er: qi(0), zl: 0, zr: z }); }
        configs(k, zmax, &mut ch, &mut holes, qi(0), q(beta + 1, z), z, &mut out);
    } }
    out
}
fn rho_at(x: Q, s: Q, lam: Q, kap: Q) -> Q { x.mul(x).add(lam.mul(x)).add(kap).div(s).neg() }
fn integral_all(x0: Q, s: Q, lam: Q, kap: Q, span: i128) -> bool {
    // positions x0 + n s; den period P divides den(x0)*den(s); check n in [-3P-span, 3P+span]
    let p = x0.d * s.d; let r = 3 * p + span;
    for n in -r..=r { let x = x0.add(s.mul(qi(n))); let rh = rho_at(x, s, lam, kap); if rh.mul(qi(x.d)).d != 1 { return false; } }
    true
}
fn useful(h: &Hole, lo: Q, hi: Q, weak: bool) -> bool {
    // open (lo,hi) meets closed [-el, er] (strict: need positive overlap or contain the point)
    let a = h.el.neg(); let b = h.er;
    if a == b { return if weak { lo.le(a) && a.le(hi) } else { lo.lt(a) && a.lt(hi) }; }
    if weak { lo.le(b) && a.le(hi) } else { lo.lt(b) && a.lt(hi) }
}
fn delta() -> Q { let v: Vec<i128> = std::env::var("DELTA").unwrap_or("0/1".into()).split('/').map(|x| x.parse().unwrap()).collect(); q(v[0], v[1]) }
fn candidates(holes: &[Hole], nmax: i128, smin: Q, weak: bool) -> Vec<Cand> {
    let dl = delta();
    let h = holes.len(); let mut cands: Vec<Cand> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for i in 0..h { cands.push(Cand { s: qi(BIG), lam: qi(0), kap: qi(0), plug: Some(i), cov: vec![(i, qi(-BIG), qi(BIG))] }); }
    let mut classes: Vec<(Q, Vec<usize>)> = Vec::new();
    let mut cseen = std::collections::HashSet::new();
    for i in 0..h { for j in i + 1..h { for n in 1..=nmax {
        let s = holes[j].x.sub(holes[i].x).div(qi(n)); if s.lt(smin) { continue; }
        let cl: Vec<usize> = (0..h).filter(|&l| holes[l].x.sub(holes[i].x).div(s).d == 1).collect();
        let key = (s, cl.clone()); if cseen.insert(key) { classes.push((s, cl)); }
    } } }
    let span = { let mut mx = 0i128; for (s, cl) in &classes { let w = holes[*cl.last().unwrap()].x.sub(holes[cl[0]].x).div(*s).floor(); if w > mx { mx = w; } } mx + 2 };
    for (s, cl) in &classes {
        let s = *s;
        for ai in 0..cl.len() { for bi in ai + 1..cl.len() {
            let (ha, hb) = (&holes[cl[ai]], &holes[cl[bi]]);
            let rng = |hh: &Hole| -> Vec<Q> { // rho in (1/den x)Z with ((rho-1)s,(rho+1)s) useful
                let qd = hh.x.d; let mut v = vec![];
                let lo = hh.el.neg().sub(dl).div(s).sub(qi(1)); let hi = hh.er.add(dl).div(s).add(qi(1));
                let a = lo.mul(qi(qd)).floor() - 1; let b = hi.mul(qi(qd)).floor() + 1;
                for t in a..=b { let rh = q(t, qd); if useful(hh, rh.sub(qi(1)).mul(s).sub(dl), rh.add(qi(1)).mul(s).add(dl), weak) { v.push(rh); } }
                v };
            let ra = rng(ha); let rb = rng(hb);
            for &pa in &ra { for &pb in &rb {
                let (ya, yb) = (ha.x, hb.x);
                let lam = pb.sub(pa).mul(s).neg().sub(yb.mul(yb).sub(ya.mul(ya))).div(yb.sub(ya));
                let kap = pa.mul(s).neg().sub(ya.mul(ya)).sub(lam.mul(ya));
                if !seen.insert((s, cl[0], lam, kap)) { continue; }
                if !integral_all(holes[cl[0]].x, s, lam, kap, span) { continue; }
                let mut cov = vec![];
                for &l in cl.iter() { let rh = rho_at(holes[l].x, s, lam, kap); let lo = rh.sub(qi(1)).mul(s).sub(dl); let hi = rh.add(qi(1)).mul(s).add(dl);
                    if useful(&holes[l], lo, hi, weak) { cov.push((l, lo, hi)); } }
                if cov.len() >= 2 { cands.push(Cand { s, lam, kap, plug: None, cov }); }
            } }
        } }
    }
    cands
}
fn reduce(holes: &[Hole], cands: Vec<Cand>) -> Vec<Cand> {
    // dedupe by coverage signature, then remove dominated non-plug candidates
    let mut sig = std::collections::HashSet::new();
    let cands: Vec<Cand> = cands.into_iter().filter(|c| { let key: Vec<(usize, Q, Q)> = c.cov.iter().map(|t| { let h = &holes[t.0]; (t.0, if t.1.lt(h.el.neg()) { h.el.neg().sub(qi(1)) } else { t.1 }, if h.er.lt(t.2) { h.er.add(qi(1)) } else { t.2 }) }).collect(); sig.insert(key) }).collect();
    let clip = |h: &Hole, lo: Q, hi: Q| -> (Q, Q) { (if lo.lt(h.el.neg()) { h.el.neg().sub(qi(1)) } else { lo }, if h.er.lt(hi) { h.er.add(qi(1)) } else { hi }) };
    let n = cands.len(); let mut dead = vec![false; n]; if n > 3000 { return cands; }
    let masks: Vec<usize> = cands.iter().map(|c| c.cov.iter().fold(0usize, |m, t| m | (1 << t.0))).collect();
    let mut groups: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
    for i in 0..n { if cands[i].plug.is_none() { groups.entry(masks[i]).or_default().push(i); } }
    let mut supers: Vec<(usize, Vec<usize>)> = groups.iter().map(|(m, v)| (*m, v.clone())).collect(); supers.sort();
    for i in 0..n { if cands[i].plug.is_some() { continue; }
        for (mk, v) in &supers { if mk & masks[i] != masks[i] || v.len() > 4000 { continue; }
            let mut done = false;
            for &j in v { if i == j || dead[j] { continue; }
                let dom = cands[i].cov.iter().all(|ti| cands[j].cov.iter().any(|tj| tj.0 == ti.0 && { let a = clip(&holes[ti.0], ti.1, ti.2); let b = clip(&holes[tj.0], tj.1, tj.2); b.0.le(a.0) && a.1.le(b.1) }));
                if dom { dead[i] = true; done = true; break; } }
            if done { break; } } }
    cands.into_iter().enumerate().filter(|(i, _)| !dead[*i]).map(|(_, c)| c).collect()
}
// first uncovered point of hole hidx under chosen intervals; None if covered
fn first_unc(h: &Hole, ivs: &[(Q, Q)], weak: bool) -> Option<Q> {
    let mut cur = h.el.neg(); let end = h.er;
    loop {
        let mut best: Option<Q> = None;
        for &(lo, hi) in ivs { let ok = if weak { lo.le(cur) && cur.le(hi) } else { lo.lt(cur) && cur.lt(hi) };
            if ok { if best.map_or(true, |b| b.lt(hi)) { best = Some(hi); } } }
        match best {
            None => return Some(cur),
            Some(b) => { if weak { if end.le(b) { return None; } if b == cur { return Some(cur); } } else { if end.lt(b) { return None; } } cur = b; }
        }
    }
}
fn covers_pt(lo: Q, hi: Q, p: Q, weak: bool) -> bool { if weak { lo.le(p) && p.lt(hi) } else { lo.lt(p) && p.lt(hi) } }
fn dfs(holes: &[Hole], cands: &[Cand], byhole: &[Vec<usize>], need: &[u8], masks: &[usize], left: usize, chosen: &mut Vec<usize>, weak: bool, sols: &mut Vec<Vec<usize>>, cap: usize, nodes: &mut u64) {
    *nodes += 1; if sols.len() >= cap { return; }
    // find uncovered point with fewest covering candidates
    let mut bestp: Option<(usize, Q, usize)> = None; let mut nunc = 0; let mut rmask = 0usize;
    for (hi_, h) in holes.iter().enumerate() {
        let ivs: Vec<(Q, Q)> = chosen.iter().flat_map(|&c| cands[c].cov.iter().filter(|t| t.0 == hi_).map(|t| (t.1, t.2))).collect();
        if let Some(p) = first_unc(h, &ivs, weak) {
            nunc += 1; rmask |= 1 << hi_;
            let cnt = byhole[hi_].iter().filter(|&&c| !chosen.contains(&c) && cands[c].cov.iter().any(|t| t.0 == hi_ && covers_pt(t.1, t.2, p, weak))).count();
            if bestp.map_or(true, |b| cnt < b.2) { bestp = Some((hi_, p, cnt)); }
        }
    }
    let (hb, p, cnt) = match bestp { None => { sols.push(chosen.clone()); return; } Some(b) => b };
    if left == 0 || cnt == 0 { return; }
    if nunc > left * holes.len() || need[rmask] as usize > left { return; }
    let list: Vec<usize> = byhole[hb].iter().cloned().filter(|&c| !chosen.contains(&c) && (need[rmask & !masks[c]] as usize) < left && cands[c].cov.iter().any(|t| t.0 == hb && covers_pt(t.1, t.2, p, weak))).collect();
    for c in list { chosen.push(c); dfs(holes, cands, byhole, need, masks, left - 1, chosen, weak, sols, cap, nodes); chosen.pop(); if sols.len() >= cap { return; } }
}
// ---------- exact instantiation check (i128 rationals; independent of the model) ----------
fn good_set(nn: i128, m: i128, ws: &[i128]) -> Vec<(Q, Q)> {
    let lo = q(1, nn); let hi = q(nn - 1, m * nn); let mut g = vec![(lo, hi)];
    for &w in ws {
        let mut out = Vec::new();
        for &(a, b) in &g {
            let mut z = (q(nn * w * a.n - a.d, nn * a.d)).floor(); let mut cur = a; let mut done = false;
            loop {
                let l = q(z * nn - 1, nn * w); let h = q(z * nn + 1, nn * w);
                if !l.lt(b) { break; }
                if h.le(cur) { z += 1; continue; }
                if cur.le(l) { out.push((cur, l)); }
                cur = h; if b.lt(cur) { done = true; break; } z += 1;
            }
            if !done && cur.le(b) { out.push((cur, b)); }
        }
        g = out; if g.is_empty() { break; }
    }
    g
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let k: i128 = a[1].parse().unwrap(); let zmax: i128 = a[2].parse().unwrap(); let nmax: i128 = a[3].parse().unwrap();
    let weak = a[4] == "weak"; let smin = { let v: Vec<i128> = std::env::var("SMIN").unwrap_or("0/1".into()).split('/').map(|x| x.parse().unwrap()).collect(); q(v[0], v[1]) };
    let dens = a.len() > 7 && a[5] == "dens";
    let mut allsol: Vec<(Vec<(i128, i128)>, Vec<(Option<Q>, Q, Q, Q)>)> = Vec::new(); // F speeds; per big speed: plug hole x | (s,lam,kap)
    let (inst, n0, nspan) = if a.len() > 7 && (a[5] == "inst" || a[5] == "dens") { (true, a[6].parse::<i128>().unwrap(), a[7].parse::<i128>().unwrap()) } else { (false, 0, 0) };
    let cap: usize = if a.len() > 8 { a[8].parse().unwrap() } else { 20 };
    let cfgs = all_configs(k, zmax);
    eprintln!("k={} zmax={} nmax={} weak={} configs={}", k, zmax, nmax, weak, cfgs.len());
    let (mut nsolcfg, mut totsol, mut hits, mut totnodes) = (0u64, 0u64, 0u64, 0u64);
    let mut slack_hist = std::collections::BTreeMap::new(); let mut maskdead = 0u64; let mut classdead = 0u64;
    for (ci, (fch, holes)) in cfgs.iter().enumerate() {
        if let Ok(c) = std::env::var("CFGONLY") { if c.split(',').all(|x| x.parse::<usize>().unwrap() != ci) { continue; } }
        let b = (k as usize) - fch.len();
        assert!(holes.len() >= b + 1, "junction lemma violated: cfg {:?} holes {}", fch, holes.len());
        *slack_hist.entry(holes.len() - b - 1).or_insert(0u64) += 1;
        let t0 = std::time::Instant::now(); if std::env::var("DBG").is_ok() { eprintln!("start cfg {} holes {:?} b {}", ci, holes.iter().map(|h| (h.x.f(), h.zl, h.zr)).collect::<Vec<_>>(), b); }
        { // class-level prefilter: masks possible from AP classes alone
          let hn = holes.len(); let mut can = vec![false; 1 << hn]; for i in 0..hn { can[1 << i] = true; }
          for i in 0..hn { for j in i + 1..hn { for n in 1..=nmax { let st = holes[j].x.sub(holes[i].x).div(qi(n)); if st.lt(smin) { continue; }
              let mk = (0..hn).filter(|&l| holes[l].x.sub(holes[i].x).div(st).d == 1).fold(0usize, |m, l| m | (1 << l)); can[mk] = true; } } }
          for mk in (0..(1usize << hn)).rev() { if can[mk] { let mut sub = mk; while sub > 0 { sub = (sub - 1) & mk; can[sub] = true; } } }
          let mut need = vec![99u8; 1 << hn]; need[0] = 0;
          for mk in 1..(1usize << hn) { if can[mk] { need[mk] = 1; continue; } let mut sub = (mk - 1) & mk; let mut best = 99u8; while sub > 0 { if can[sub] { let v = 1 + need[mk & !sub]; if v < best { best = v; } } sub = (sub - 1) & mk; } need[mk] = best; }
          if (need[(1 << hn) - 1] as usize) > b { classdead += 1; continue; } }
        let cands0 = candidates(holes, nmax, smin, weak);
        { let hn = holes.len(); let masks: Vec<usize> = cands0.iter().map(|c| c.cov.iter().fold(0usize, |m, t| m | (1 << t.0))).collect();
          let mut can = vec![false; 1 << hn]; for &mk in &masks { can[mk] = true; }
          for mk in (0..(1usize << hn)).rev() { if can[mk] { let mut sub = mk; while sub > 0 { sub = (sub - 1) & mk; can[sub] = true; } } }
          let mut need = vec![99u8; 1 << hn]; need[0] = 0;
          for mk in 1..(1usize << hn) { if can[mk] { need[mk] = 1; continue; } let mut sub = (mk - 1) & mk; let mut best = 99u8; while sub > 0 { if can[sub] { let v = 1 + need[mk & !sub]; if v < best { best = v; } } sub = (sub - 1) & mk; } need[mk] = best; }
          if (need[(1 << hn) - 1] as usize) > b { maskdead += 1; continue; } }
        let t1 = t0.elapsed().as_secs_f64(); let nc0 = cands0.len();
        let cands = reduce(holes, cands0); let t2 = t0.elapsed().as_secs_f64();
        if t2 > 2.0 { eprintln!("slow cfg {} holes {:?} cands {}->{} gen {:.1}s reduce {:.1}s", ci, holes.iter().map(|h| (h.x.f(), h.zl, h.zr)).collect::<Vec<_>>(), nc0, cands.len(), t1, t2 - t1); }
        let mut byhole = vec![vec![]; holes.len()];
        for (i, c) in cands.iter().enumerate() { for t in &c.cov { byhole[t.0].push(i); } }
        let hn = holes.len(); let masks: Vec<usize> = cands.iter().map(|c| c.cov.iter().fold(0usize, |m, t| m | (1 << t.0))).collect();
        let mut can = vec![false; 1 << hn]; for &mk in &masks { can[mk] = true; }
        for mk in (0..(1usize << hn)).rev() { if can[mk] { let mut sub = mk; while sub > 0 { sub = (sub - 1) & mk; can[sub] = true; } } }
        let mut need = vec![99u8; 1 << hn]; need[0] = 0;
        for mk in 1..(1usize << hn) { if can[mk] { need[mk] = 1; continue; } let mut sub = (mk - 1) & mk; let mut best = 99u8; while sub > 0 { if can[sub] { let v = 1 + need[mk & !sub]; if v < best { best = v; } } sub = (sub - 1) & mk; } need[mk] = best; }
        let mut sols = vec![]; let mut nodes = 0u64; let mut ch = vec![];
        if (need[(1 << hn) - 1] as usize) <= b { dfs(holes, &cands, &byhole, &need, &masks, b, &mut ch, weak, &mut sols, cap, &mut nodes); }
        if ci % 50 == 0 || nodes > 100000 { eprintln!("cfg {} holes {} cands {} nodes {}", ci, hn, cands.len(), nodes); }
        totnodes += nodes;
        if sols.is_empty() { continue; }
        nsolcfg += 1; totsol += sols.len() as u64;
        let hs: Vec<String> = holes.iter().map(|h| format!("{}/{}[{},{}]", h.x.n, h.x.d, h.zl, h.zr)).collect();
        println!("CFG {} F={:?} holes={:?} b={} sols={}{}", ci, fch, hs, b, sols.len(), if sols.len() >= cap { " (capped)" } else { "" });
        for (si, sol) in sols.iter().enumerate() {
            if si < 3 { for &c in sol { let cd = &cands[c];
                if let Some(p) = cd.plug { println!("   plug hole {}", p); } else {
                    let cv: Vec<String> = cd.cov.iter().map(|t| format!("h{}:({:.3},{:.3})", t.0, t.1.f(), t.2.f())).collect();
                    println!("   s={}/{} lam={}/{} kap={}/{} {:?}", cd.s.n, cd.s.d, cd.lam.n, cd.lam.d, cd.kap.n, cd.kap.d, cv); } } println!("   --"); }
            if dens { let v: Vec<(Option<Q>, Q, Q, Q)> = sol.iter().map(|&c| { let cd = &cands[c]; match cd.plug { Some(p) => (Some(holes[p].x), qi(0), qi(0), qi(0)), None => (None, cd.s, cd.lam, cd.kap) } }).collect();
                if si >= 3 { let d: Vec<String> = v.iter().map(|t| match t.0 { Some(x) => format!("plug{}/{}", x.n, x.d), None => format!("({}/{};{}/{};{}/{})", t.1.n, t.1.d, t.2.n, t.2.d, t.3.n, t.3.d) }).collect(); println!("   SOL {} {:?}", si, d); }
                allsol.push((fch.clone(), v)); }
            if inst && !dens {
                // instantiate: F speeds zN-beta, big (N^2+lam N+kap)/s, plugs c*(qN-p)
                let mut found = 0;
                for nn in n0..n0 + nspan {
                    let m = nn - k - 1; let mut ws: Vec<i128> = fch.iter().map(|&(z, be)| z * nn - be).collect(); let mut ok = true;
                    for &c in sol { let cd = &cands[c];
                        if let Some(p) = cd.plug { let hx = holes[p].x; let mut cc = 1; loop { let w = cc * (hx.d * nn - hx.n); if !ws.contains(&w) && w > m { ws.push(w); break; } cc += 1; } }
                        else { let num = qi(nn * nn).add(cd.lam.mul(qi(nn))).add(cd.kap); let w = num.div(cd.s); if w.d != 1 || w.n <= m || ws.contains(&w.n) { ok = false; break; } ws.push(w.n); } }
                    if !ok { continue; }
                    let g = good_set(nn, m, &ws);
                    if g.is_empty() { hits += 1; found += 1; if found <= 3 { println!("   HIT N={} m={} W={:?}", nn, m, ws); } }
                }
                if found > 0 { println!("   sol {}: {} exact hits in N=[{},{})", si, found, n0, n0 + nspan); }
            }
        }
        if ci % 1000 == 0 { eprintln!("cfg {} / {}", ci, cfgs.len()); }
    }
    if dens {
        let mut fails = 0u64; let mut per = vec![0u64; allsol.len()]; let mut lst = vec![];
        for nn in n0..n0 + nspan { let m = nn - k - 1; let mut any = false;
            for (si, (fch, v)) in allsol.iter().enumerate() {
                let mut ws: Vec<i128> = fch.iter().map(|&(z, be)| z * nn - be).collect(); let mut ok = true;
                for t in v { match t.0 { Some(hx) => { let mut cc = 1; loop { let w = cc * (hx.d * nn - hx.n); if !ws.contains(&w) && w > m { ws.push(w); break; } cc += 1; } }
                    None => { let w = qi(nn * nn).add(t.2.mul(qi(nn))).add(t.3).div(t.1); if w.d != 1 || w.n <= m || ws.contains(&w.n) { ok = false; break; } ws.push(w.n); } } }
                if !ok { continue; }
                if good_set(nn, m, &ws).is_empty() { per[si] += 1; any = true; }
            }
            if any { fails += 1; lst.push(nn); } }
        println!("DENS k={} N=[{},{}) failing N: {} ({:.4}); solutions {}; per-solution hits {:?}", k, n0, n0 + nspan, fails, fails as f64 / nspan as f64, allsol.len(), per);
        let l: Vec<String> = lst.iter().take(400).map(|x| x.to_string()).collect(); println!("DENSLIST {}", l.join(" "));
    }
    println!("SUMMARY classdead={} maskdead={} k={} zmax={} nmax={} weak={} configs={} cfgs_with_model_solutions={} model_solutions={} exact_hits={} nodes={} slack_hist(h-b-1)={:?}", classdead, maskdead, k, zmax, nmax, weak, cfgs.len(), nsolcfg, totsol, hits, totnodes, slack_hist);
}
