/- The finite checker for J(k), general k, and its soundness. -/
import LRSpectrumFull.J56.Wit

namespace LRSpectrumFull.J56

open LRSpectrumFull.J3 MeasureTheory Set

/-! ### Witness bound in natural numbers -/

/-- Witness bound for the pivot `1/q` strictly inside `I` with half widths `m1/d1`, `m2/d2`. -/
def witC (N m1 d1 m2 d2 : ℕ) : Option ℕ :=
  let lnum := m1 * d2 + m2 * d1
  let lden := d1 * d2
  let s : ℕ × ℕ × ℕ × ℕ :=
    bif Nat.ble (m1 * d2) (m2 * d1) then (m1, d1, m2, d2) else (m2, d2, m1, d1)
  let a := (N - 2) * s.2.2.1 * lden
  let b := 2 * lnum * s.2.2.2
  bif Nat.ble (lnum * s.2.1) ((N - 2) * s.1 * lden) && Nat.ble (b + 1) a then
    some (max (s.2.1 / (N * s.1)) ((N - 2) * s.2.2.2 * lden / (N * (a - b))))
  else none

def witB (N q : ℕ) (I : Iv) : Option ℕ :=
  bif Nat.ble 11 N && Nat.ble (q + 1) N && Nat.ble 1 q && Nat.ble (I.an * q + 1) I.ad
      && Nat.ble (I.bd + 1) (q * I.bn) then
    witC N (I.ad - I.an * q) (q * I.ad) (q * I.bn - I.bd) (q * I.bd)
  else none

theorem le_floor_of_real {s a b : ℕ} (hb : 0 < b) (h : (s : ℝ) * b ≤ a) : s ≤ a / b := by
  rw [Nat.le_div_iff_mul_le hb]; exact_mod_cast h

theorem witB_sound {N q x y Wb : ℕ} {I : Iv} (hI : I.valid) (h : witB N q I = some Wb)
    (hx : 0 < x) (hy : 0 < y)
    (cov : ∀ t, I.Mem t → ¬ (Good N (x * t) ∧ Good N (y * t))) :
    (q ∣ x ∧ x ≤ Wb) ∨ (q ∣ y ∧ y ≤ Wb) := by
  unfold witB at h
  cases hc : (Nat.ble 11 N && Nat.ble (q + 1) N && Nat.ble 1 q && Nat.ble (I.an * q + 1) I.ad
      && Nat.ble (I.bd + 1) (q * I.bn))
  · rw [hc] at h; simp at h
  rw [hc] at h
  simp only [cond_true] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨hN, hqN⟩, hq⟩, hl⟩, hr⟩ := hc
  have had : 0 < I.ad := hI.1
  have hbd : 0 < I.bd := hI.2.1
  set m1 := I.ad - I.an * q with hm1
  set d1 := q * I.ad with hd1
  set m2 := q * I.bn - I.bd with hm2
  set d2 := q * I.bd with hd2
  have m1p : 0 < m1 := by omega
  have m2p : 0 < m2 := by omega
  have d1p : 0 < d1 := Nat.mul_pos (by omega) had
  have d2p : 0 < d2 := Nat.mul_pos (by omega) hbd
  have hqr : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hadr : (0 : ℝ) < I.ad := by exact_mod_cast had
  have hbdr : (0 : ℝ) < I.bd := by exact_mod_cast hbd
  set dm : ℝ := (m1 : ℝ) / d1 with hdm
  set dp : ℝ := (m2 : ℝ) / d2 with hdp
  have d1r : (0 : ℝ) < d1 := by exact_mod_cast d1p
  have d2r : (0 : ℝ) < d2 := by exact_mod_cast d2p
  have m1r : (0 : ℝ) < m1 := by exact_mod_cast m1p
  have m2r : (0 : ℝ) < m2 := by exact_mod_cast m2p
  have dm0 : 0 < dm := div_pos m1r d1r
  have dp0 : 0 < dp := div_pos m2r d2r
  have lo_eq : (1 : ℝ) / q - dm = I.lo := by
    have e : (m1 : ℝ) = I.ad - I.an * q := by
      rw [hm1, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hdm, e, hd1, Iv.lo]; push_cast; field_simp; ring
  have hi_eq : (1 : ℝ) / q + dp = I.hi := by
    have e : (m2 : ℝ) = q * I.bn - I.bd := by
      rw [hm2, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hdp, e, hd2, Iv.hi]; push_cast; field_simp; ring
  have c : Cover N x y (1 / q) dm dp :=
    ⟨hN, hx, hy, dm0, dp0, fun t a b => cov t ⟨lo_eq ▸ a, hi_eq ▸ b⟩⟩
  have piv : Pivot N q (1 / q) := ⟨by omega, by omega, rfl⟩
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2r : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have cN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- the ordered pair (small side, large side)
  unfold witC at h
  simp only at h
  set s : ℕ × ℕ × ℕ × ℕ :=
    bif Nat.ble (m1 * d2) (m2 * d1) then (m1, d1, m2, d2) else (m2, d2, m1, d1) with hs
  have S : 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2.2 ∧ min dm dp = (s.1 : ℝ) / s.2.1 ∧
      max dm dp = (s.2.2.1 : ℝ) / s.2.2.2 := by
    rw [hs]
    cases hc : Nat.ble (m1 * d2) (m2 * d1)
    · have h' : ¬ m1 * d2 ≤ m2 * d1 := by
        intro k; rw [← Nat.ble_eq] at k; rw [k] at hc; exact Bool.noConfusion hc
      have : dp ≤ dm := ratio_le d2p d1p (by omega)
      exact ⟨m2p, d2p, d1p, by simp only [cond_false]; exact min_eq_right this,
        by simp only [cond_false]; exact max_eq_left this⟩
    · rw [Nat.ble_eq] at hc
      have : dm ≤ dp := ratio_le d1p d2p hc
      exact ⟨m1p, d1p, d2p, by simp only [cond_true]; exact min_eq_left this,
        by simp only [cond_true]; exact max_eq_right this⟩
  obtain ⟨s1p, s2p, s4p, hmin, hmax⟩ := S
  set lnum := m1 * d2 + m2 * d1 with hlnum
  set lden := d1 * d2 with hlden
  have ldp : 0 < lden := Nat.mul_pos d1p d2p
  have ldr : (0 : ℝ) < lden := by exact_mod_cast ldp
  have hlam : dm + dp = (lnum : ℝ) / lden := by
    rw [hdm, hdp, hlnum, hlden]; push_cast; field_simp
  cases hg : (Nat.ble (lnum * s.2.1) ((N - 2) * s.1 * lden)
      && Nat.ble (2 * lnum * s.2.2.2 + 1) ((N - 2) * s.2.2.1 * lden))
  · rw [hg] at h; simp at h
  rw [hg] at h
  simp only [cond_true, Option.some.injEq] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg
  obtain ⟨g1, g2⟩ := hg
  have s1r : (0 : ℝ) < s.1 := by exact_mod_cast s1p
  have s2r : (0 : ℝ) < s.2.1 := by exact_mod_cast s2p
  have s4r : (0 : ℝ) < s.2.2.2 := by exact_mod_cast s4p
  have key : dm + dp ≤ ((N : ℝ) - 2) * min dm dp := by
    rw [hlam, hmin, ← mul_div_assoc, div_le_div_iff₀ ldr s2r, ← cN2]
    exact_mod_cast g1
  have h1 : dm + dp ≤ ((N : ℝ) - 2) * dm :=
    le_trans key (mul_le_mul_of_nonneg_left (min_le_left _ _) hN2r.le)
  have h2 : dm + dp ≤ ((N : ℝ) - 2) * dp :=
    le_trans key (mul_le_mul_of_nonneg_left (min_le_right _ _) hN2r.le)
  have fin : ∀ v : ℕ, IsWit N q v dm dp → q ∣ v ∧ v ≤ Wb := by
    rintro v ⟨qv, hv⟩
    refine ⟨qv, ?_⟩
    rw [← h]
    rcases hv with hv | hv
    · refine le_trans ?_ (le_max_left _ _)
      refine le_floor_of_real (Nat.mul_pos (by omega) s1p) ?_
      rw [hmin] at hv
      have e : (v : ℝ) * (N * ((s.1 : ℝ) / s.2.1)) = v * (N * s.1) / s.2.1 := by ring
      rw [e, div_le_one s2r] at hv
      push_cast; exact hv
    · refine le_trans ?_ (le_max_right _ _)
      set a := (N - 2) * s.2.2.1 * lden with ha
      set b := 2 * lnum * s.2.2.2 with hb
      have hab : b < a := by omega
      refine le_floor_of_real (Nat.mul_pos (by omega) (by omega)) ?_
      have eden : (0 : ℝ) < ((N : ℝ) - 2) * s.2.2.2 * lden := by positivity
      have e : max dm dp - 2 * (dm + dp) / ((N : ℝ) - 2)
          = ((a : ℝ) - b) / (((N : ℝ) - 2) * s.2.2.2 * lden) := by
        have ea : (a : ℝ) = ((N : ℝ) - 2) * s.2.2.1 * lden := by
          rw [ha]; push_cast [cN2]; ring
        have eb : (b : ℝ) = 2 * lnum * s.2.2.2 := by rw [hb]; push_cast; ring
        rw [hmax, hlam, ea, eb]; field_simp
      rw [e] at hv
      have e2 : (v : ℝ) * (N * (((a : ℝ) - b) / (((N : ℝ) - 2) * s.2.2.2 * lden)))
          = v * (N * ((a : ℝ) - b)) / (((N : ℝ) - 2) * s.2.2.2 * lden) := by ring
      rw [e2, div_le_one eden] at hv
      have ec : (((N - 2) * s.2.2.2 * lden : ℕ) : ℝ) = ((N : ℝ) - 2) * s.2.2.2 * lden := by
        rw [Nat.cast_mul, Nat.cast_mul, cN2]
      have ev : ((N * (a - b) : ℕ) : ℝ) = N * ((a : ℝ) - b) := by
        rw [Nat.cast_mul, Nat.cast_sub hab.le]
      rw [ev, ec]
      exact hv
  rcases witness piv c h1 h2 with w | w
  · exact Or.inl (fin x w)
  · exact Or.inr (fin y w)

/-! ### Demands on two speeds -/

structure Dem where
  M : ℕ
  B : ℕ

def Has (x y : ℕ) (d : Dem) : Prop := (d.M ∣ x ∧ x ≤ d.B) ∨ (d.M ∣ y ∧ y ≤ d.B)

def Dem.join (a b : Dem) : Dem := ⟨Nat.lcm a.M b.M, min a.B b.B⟩

theorem join_dvd {a b : Dem} {x : ℕ} (h1 : a.M ∣ x ∧ x ≤ a.B) (h2 : b.M ∣ x ∧ x ≤ b.B) :
    (a.join b).M ∣ x ∧ x ≤ (a.join b).B :=
  ⟨Nat.lcm_dvd h1.1 h2.1, le_min h1.2 h2.2⟩

theorem triple_has {x y : ℕ} {a b c : Dem} (ha : Has x y a) (hb : Has x y b) (hc : Has x y c) :
    ∃ d ∈ [a.join b, a.join c, b.join c], Has x y d := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  all_goals first
    | exact ⟨a.join b, by simp, Or.inl (join_dvd ha hb)⟩
    | exact ⟨a.join b, by simp, Or.inr (join_dvd ha hb)⟩
    | exact ⟨a.join c, by simp, Or.inl (join_dvd ha hc)⟩
    | exact ⟨a.join c, by simp, Or.inr (join_dvd ha hc)⟩
    | exact ⟨b.join c, by simp, Or.inl (join_dvd hb hc)⟩
    | exact ⟨b.join c, by simp, Or.inr (join_dvd hb hc)⟩

/-- The demand list when the end point `1/N` is in the good set. -/
def endOpt (N : ℕ) (a b : Dem) : List Dem :=
  [a.join b, ⟨Nat.lcm a.M N, a.B⟩, ⟨Nat.lcm b.M N, b.B⟩]

theorem end_has {N x y : ℕ} {a b : Dem} (ha : Has x y a) (hb : Has x y b)
    (hn : N ∣ x ∨ N ∣ y) : ∃ d ∈ endOpt N a b, Has x y d := by
  unfold endOpt
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨a.join b, by simp, Or.inl (join_dvd ha hb)⟩
  · rcases hn with hn | hn
    · exact ⟨⟨Nat.lcm a.M N, a.B⟩, by simp, Or.inl ⟨Nat.lcm_dvd ha.1 hn, ha.2⟩⟩
    · exact ⟨⟨Nat.lcm b.M N, b.B⟩, by simp, Or.inr ⟨Nat.lcm_dvd hb.1 hn, hb.2⟩⟩
  · rcases hn with hn | hn
    · exact ⟨⟨Nat.lcm b.M N, b.B⟩, by simp, Or.inl ⟨Nat.lcm_dvd hb.1 hn, hb.2⟩⟩
    · exact ⟨⟨Nat.lcm a.M N, a.B⟩, by simp, Or.inr ⟨Nat.lcm_dvd ha.1 hn, ha.2⟩⟩
  · exact ⟨a.join b, by simp, Or.inr (join_dvd ha hb)⟩

def prs : List Dem → List (Dem × Dem)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ prs l

def trs : List Dem → List (Dem × Dem × Dem)
  | [] => []
  | a :: l => (prs l).map (fun p => (a, p.1, p.2)) ++ trs l

theorem mem_prs : ∀ {l : List Dem} {p}, p ∈ prs l → p.1 ∈ l ∧ p.2 ∈ l := by
  intro l
  induction l with
  | nil => intro p h; simp [prs] at h
  | cons a l ih =>
    intro p h
    rw [prs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem mem_trs : ∀ {l : List Dem} {p}, p ∈ trs l → p.1 ∈ l ∧ p.2.1 ∈ l ∧ p.2.2 ∈ l := by
  intro l
  induction l with
  | nil => intro p h; simp [trs] at h
  | cons a l ih =>
    intro p h
    rw [trs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (mem_prs hb).1,
        List.mem_cons_of_mem _ (mem_prs hb).2⟩
    · obtain ⟨u, v, w⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ u, List.mem_cons_of_mem _ v, List.mem_cons_of_mem _ w⟩

/-- Witness demands of all pivots `q ∈ [plo, N)` lying inside a piece of `G`. -/
def dems (N plo : ℕ) (G : List Iv) : List Dem :=
  (List.range' plo (N - plo)).filterMap
    (fun q => (G.findSome? (witB N q)).map (fun W => ⟨q, W⟩))

def opts (N plo : ℕ) (G : List Iv) : List (List Dem) :=
  let v := dems N plo G
  v.map (fun a => [a])
    ++ (bif hasPt G N then (prs v).map (fun p => endOpt N p.1 p.2) else [])
    ++ (trs v).map (fun p => [p.1.join p.2.1, p.1.join p.2.2, p.2.1.join p.2.2])

theorem opts_sound {N plo x y : ℕ} {G : List Iv} (hN : 0 < N) (hG : AllValid G)
    (hx : 0 < x) (hy : 0 < y)
    (cov : ∀ t, MemL G t → ¬ (Good N (x * t) ∧ Good N (y * t)))
    {o : List Dem} (ho : o ∈ opts N plo G) : ∃ d ∈ o, Has x y d := by
  have hd : ∀ d ∈ dems N plo G, Has x y d := by
    intro d hd
    unfold dems at hd
    obtain ⟨q, _, h⟩ := List.mem_filterMap.1 hd
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨I, hI, hW⟩ := List.exists_of_findSome?_eq_some hW
    exact witB_sound (hG I hI) hW hx hy (fun t ht => cov t ⟨I, hI, ht⟩)
  unfold opts at ho
  simp only [List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
    exact ⟨a, by simp, hd a ha⟩
  · cases hp : hasPt G N with
    | false => rw [hp] at ho; simp at ho
    | true =>
      rw [hp] at ho
      simp only [cond_true] at ho
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 ho
      refine end_has (hd _ (mem_prs hpm).1) (hd _ (mem_prs hpm).2) ?_
      by_contra h
      push Not at h
      exact cov _ (hasPt_mem hN hG hp)
        ⟨pivot_good hN le_rfl h.1, pivot_good hN le_rfl h.2⟩
  · obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 ho
    obtain ⟨u, v, w⟩ := mem_trs hpm
    exact triple_has (hd _ u) (hd _ v) (hd _ w)

/-- Number of candidates of a demand above `wmin`. -/
def dcount (wmin : ℕ) (d : Dem) : ℕ :=
  bif Nat.ble wmin d.B then d.B / d.M + 1 - (wmin + d.M - 1) / d.M else 0

def ocount (wmin : ℕ) (o : List Dem) : ℕ := o.foldl (fun s d => s + dcount wmin d) 0

def best (wmin : ℕ) (l : List (List Dem)) : Option (ℕ × List Dem) :=
  l.foldl (fun acc o =>
    let c := ocount wmin o
    match acc with
    | none => some (c, o)
    | some b => bif Nat.ble b.1 c then some b else some (c, o)) none

theorem best_mem (wmin : ℕ) (l : List (List Dem)) {c o} (h : best wmin l = some (c, o)) :
    o ∈ l := by
  suffices H : ∀ (l' : List (List Dem)) (acc : Option (ℕ × List Dem)),
      (∀ x ∈ l', x ∈ l) → (∀ b, acc = some b → b.2 ∈ l) →
      ∀ b, l'.foldl (fun acc o =>
        let c := ocount wmin o
        match acc with
        | none => some (c, o)
        | some b => bif Nat.ble b.1 c then some b else some (c, o)) acc = some b → b.2 ∈ l by
    exact H l none (fun _ h => h) (by simp) (c, o) h
  intro l'
  induction l' with
  | nil => intro acc _ ha b hb; exact ha b hb
  | cons x xs ih =>
    intro acc hsub ha b hb
    rw [List.foldl_cons] at hb
    refine ih _ (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) ?_ b hb
    intro b' hb'
    cases acc with
    | none =>
      simp only [Option.some.injEq] at hb'
      rw [← hb']; exact hsub x List.mem_cons_self
    | some a =>
      simp only at hb'
      cases hc : Nat.ble a.1 (ocount wmin x)
      · rw [hc] at hb'
        simp only [cond_false, Option.some.injEq] at hb'
        rw [← hb']; exact hsub x List.mem_cons_self
      · rw [hc] at hb'
        simp only [cond_true, Option.some.injEq] at hb'
        rw [← hb']; exact ha a rfl

/-- Some good piece of `w` is long enough for `s+1` speeds `≥ b`. -/
def lazyAt (N s w b : ℕ) (G : List Iv) : Bool :=
  G.any (fun I => (List.range' (zlo w I) (zlen w I)).any (fun z =>
    match piece1 N w I z with
    | none => false
    | some P => bigP N s b P))

theorem lazyAt_sound {N s w b : ℕ} (hN : 2 * (s + 1) < N) (hw : 0 < w) {G : List Iv}
    (hG : AllValid G) (h : lazyAt N s w b G = true) (ws : List ℕ) (hlen : ws.length = s + 1)
    (hge : ∀ x ∈ ws, b ≤ x) :
    ∃ t : ℝ, MemL G t ∧ Good N (w * t) ∧ ∀ x ∈ ws, Good N (x * t) := by
  have hN0 : 0 < N := by omega
  obtain ⟨I, hI, h⟩ := List.any_eq_true.1 h
  obtain ⟨z, _, h⟩ := List.any_eq_true.1 h
  cases hP : piece1 N w I z with
  | none => rw [hP] at h; simp at h
  | some P =>
    rw [hP] at h
    simp only at h
    obtain ⟨hln, hthr⟩ := bigP_iff h
    obtain ⟨hPv, hPs⟩ := piece1_sound hN0 hw (hG I hI) hP
    obtain ⟨t, ht, hg⟩ := bigS hN hPv hln ws hlen (fun x hx => le_trans hthr (hge x hx))
    exact ⟨t, ⟨I, hI, (hPs t ht).1⟩, (hPs t ht).2, hg⟩

/-- All candidates of one demand. -/
def wbranch (N plo wmin : ℕ) (G : List Iv) (d : Dem) : Bool :=
  !(d.M == 0) && mults d.M wmin (d.B + 1)
    (fun w => lazyAt N 0 w wmin G || leafB N plo wmin (goodL N w G))

theorem pair_sem {N plo wmin : ℕ} (hN : 4 < N) (hp : 0 < plo) (hm : 0 < wmin) {G : List Iv}
    (hG : AllValid G) {o : List Dem} (ho : o ∈ opts N plo G)
    (h : o.all (wbranch N plo wmin G) = true) : Sem N 2 wmin G := by
  have hN0 : 0 < N := by omega
  intro ws hlen hge
  match ws, hlen with
  | [x, y], _ =>
    have hx : wmin ≤ x := hge x (by simp)
    have hy : wmin ≤ y := hge y (by simp)
    by_contra hno
    have cov : ∀ t, MemL G t → ¬ (Good N (x * t) ∧ Good N (y * t)) := by
      intro t ht g
      refine hno ⟨t, ht, fun v hv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      exacts [g.1, g.2]
    obtain ⟨d, hd, has⟩ := opts_sound hN0 hG (by omega) (by omega) cov ho
    have hb := List.all_eq_true.1 h d hd
    unfold wbranch at hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hb
    have key : ∀ a b : ℕ, wmin ≤ a → wmin ≤ b → d.M ∣ a → a ≤ d.B →
        ∃ t : ℝ, MemL G t ∧ Good N (a * t) ∧ Good N (b * t) := by
      intro a b ha hb' hda haB
      have ha0 : 0 < a := lt_of_lt_of_le hm ha
      have hf := mults_sound (Nat.pos_of_ne_zero hb.1) hb.2 hda ha (by omega)
      rw [Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · obtain ⟨t, a1, a2, a3⟩ := lazyAt_sound (s := 0) (by omega) ha0 hG hf [b] rfl
          (fun v hv => by
            have : v = b := by simpa using hv
            omega)
        exact ⟨t, a1, a2, a3 b (by simp)⟩
      · have sem := leafB_sound (by omega) hp hm (goodL_valid hN0 ha0 hG) hf
        obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := sem [b] rfl (fun v hv => by
          have : v = b := by simpa using hv
          omega)
        obtain ⟨a1, a2⟩ := (goodL_sound hN0 ha0 hG hI).2 t ht
        exact ⟨t, a1, a2, hg b (by simp)⟩
    rcases has with ⟨u, v⟩ | ⟨u, v⟩
    · obtain ⟨t, a, b, c⟩ := key x y hx hy u v
      exact cov t a ⟨b, c⟩
    · obtain ⟨t, a, b, c⟩ := key y x hy hx u v
      exact cov t a ⟨c, b⟩

/-! ### The recursive checker -/

/-- Sorted enumeration of the smallest of `s+2` speeds. -/
def sorted (N s wmin : ℕ) (G : List Iv) (child : ℕ → Bool) : Bool :=
  match longest G with
  | none => false
  | some J =>
    !(J.ln == 0) && loop N s (thrS N (s + 1) J.ln J.ld) G child
      (thrS N (s + 1) J.ln J.ld - wmin) wmin

def cand (N wmin : ℕ) (G : List Iv) : ℕ :=
  match longest G with
  | none => 0
  | some J => thrS N 1 J.ln J.ld - wmin

/-- `run N plo r wmin G`: any `r` speeds `≥ wmin` leave a good point in `G`. -/
def run (N plo : ℕ) : ℕ → ℕ → List Iv → Bool
  | 0, _, _ => false
  | 1, wmin, G => leafB N plo wmin G
  | 2, wmin, G =>
    match best wmin (opts N plo G) with
    | some b =>
      bif Nat.ble (cand N wmin G) b.1 then
        sorted N 0 wmin G (fun w => leafB N plo w (goodL N w G))
      else b.2.all (wbranch N plo wmin G)
    | none => sorted N 0 wmin G (fun w => leafB N plo w (goodL N w G))
  | r + 3, wmin, G =>
    sorted N (r + 1) wmin G (fun w => run N plo (r + 2) w (goodL N w G))

theorem sorted_sound {N s wmin : ℕ} (hN : 2 * (s + 2) < N) (hm : 0 < wmin) {G : List Iv}
    (hG : AllValid G) {child : ℕ → Bool}
    (hc : ∀ w, 0 < w → child w = true → Sem N (s + 1) w (goodL N w G))
    (h : sorted N s wmin G child = true) : Sem N (s + 2) wmin G := by
  unfold sorted at h
  cases hJ : longest G with
  | none => rw [hJ] at h; simp at h
  | some J =>
    rw [hJ] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    refine sem_of_cov (r := s + 1) hN hG (longest_mem hJ) h.1 le_rfl ?_
    exact loop_sound (by omega) hG
      (fun w hw hcw => step_of_sem (by omega) hw hG (hc w hw hcw)) _ _ hm h.2

theorem run_sound {N plo : ℕ} (hp : 0 < plo) : ∀ (r wmin : ℕ) (G : List Iv), 2 * r < N →
    4 < N → 0 < wmin → AllValid G → run N plo r wmin G = true → Sem N r wmin G := by
  intro r
  induction r with
  | zero => intro wmin G _ _ _ _ h; simp [run] at h
  | succ r ih =>
    intro wmin G hr h4 hm hG h
    have hN0 : 0 < N := by omega
    match r with
    | 0 =>
      rw [run] at h
      exact leafB_sound (by omega) hp hm hG h
    | 1 =>
      have srt : sorted N 0 wmin G (fun w => leafB N plo w (goodL N w G)) = true →
          Sem N 2 wmin G := fun h =>
        sorted_sound (s := 0) (by omega) hm hG
          (fun w hw hc => leafB_sound (by omega) hp hw (goodL_valid hN0 hw hG) hc) h
      rw [run] at h
      cases hb : best wmin (opts N plo G) with
      | none => rw [hb] at h; exact srt h
      | some b =>
        rw [hb] at h
        simp only at h
        cases hc : Nat.ble (cand N wmin G) b.1
        · rw [hc] at h
          simp only [cond_false] at h
          exact pair_sem h4 hp hm hG (best_mem wmin _ hb) h
        · rw [hc] at h
          exact srt h
    | s + 2 =>
      rw [run] at h
      exact sorted_sound (s := s + 1) (by omega) hm hG
        (fun w hw hc => ih w _ (by omega) h4 hw (goodL_valid hN0 hw hG) hc) h

/-! ### Chunking -/

theorem cov_of_loop {N s lo hi : ℕ} {G : List Iv} {child : ℕ → Bool} (hN : 2 * (s + 1) < N)
    (hG : AllValid G) (hc : ∀ w, 0 < w → child w = true → Step N (s + 1) G w) (hlo : 0 < lo)
    (h : loop N s hi G child (hi - lo) lo = true) : Cov N (s + 1) G lo hi :=
  loop_sound hN hG hc _ _ hlo h

/-- The child of a node with `s+2` speeds. -/
def childOf (N plo s : ℕ) (G : List Iv) (w : ℕ) : Bool := run N plo (s + 1) w (goodL N w G)

theorem cov_chunk {N plo s lo hi : ℕ} {G : List Iv} (hp : 0 < plo) (hN : 2 * (s + 2) < N)
    (hG : AllValid G) (hlo : 0 < lo)
    (h : loop N s hi G (childOf N plo s G) (hi - lo) lo = true) : Cov N (s + 1) G lo hi :=
  cov_of_loop (by omega) hG (fun w hw hc =>
    step_of_sem (by omega) hw hG (run_sound hp _ _ _ (by omega) (by omega) hw
      (goodL_valid (by omega) hw hG) hc)) hlo h

/-- A single smallest speed whose subtree was proved separately. -/
theorem cov_single {N s w : ℕ} {G : List Iv} (hN : 0 < N) (hw : 0 < w) (hG : AllValid G)
    (h : Sem N s w (goodL N w G)) : Cov N s G w (w + 1) :=
  cov_one (step_of_sem hN hw hG h)

def guardB (N s hi : ℕ) (G : List Iv) : Bool :=
  match longest G with
  | none => false
  | some J => !(J.ln == 0) && Nat.ble (thrS N (s + 1) J.ln J.ld) hi

theorem sem_node {N s wmin hi : ℕ} {G : List Iv} (hN : 2 * (s + 2) < N) (hG : AllValid G)
    (hg : guardB N s hi G = true) (hc : Cov N (s + 1) G wmin hi) : Sem N (s + 2) wmin G := by
  unfold guardB at hg
  cases hJ : longest G with
  | none => rw [hJ] at hg; simp at hg
  | some J =>
    rw [hJ] at hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] at hg
    exact sem_of_cov (r := s + 1) hN hG (longest_mem hJ) hg.1 hg.2 hc

/-- The window `[1/N, (N-1)/(mN)]` as a one-piece list. -/
def window (k m : ℕ) : List Iv := [⟨1, m + k + 1, m + k, m * (m + k + 1)⟩]

theorem window_valid {k m : ℕ} (hk : 0 < k) (hm : 0 < m) : AllValid (window k m) := by
  intro I hI
  rw [window, List.mem_singleton] at hI
  subst hI
  refine ⟨by show 0 < m + k + 1; omega,
    by show 0 < m * (m + k + 1); exact Nat.mul_pos hm (by omega), ?_⟩
  show 1 * (m * (m + k + 1)) ≤ (m + k) * (m + k + 1)
  rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ (by omega)

/-- The finite statement for one `m`: all speeds `≥ m+1`. -/
def FinOK (k m : ℕ) : Prop := Sem (m + k + 1) k (m + 1) (window k m)

theorem finOK_of_run {k m : ℕ} (hk : 4 ≤ k) (hm : k ≤ m)
    (h : run (m + k + 1) (m + 1) k (m + 1) (window k m) = true) : FinOK k m :=
  run_sound (by omega) _ _ _ (by omega) (by omega) (by omega)
    (window_valid (by omega) (by omega)) h

end LRSpectrumFull.J56
