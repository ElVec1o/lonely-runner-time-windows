/- J(6), hand part for large `m`, first block: the measure bound, no big speed, at least four
big speeds, and the conditional form of J(6) that isolates what is still open.
Notation: `N = m+7`, window `[1/N, (m+6)/(mN)]`, pivots `1/(m+j)`, `j = 1..7`.
A speed `s` is simple if `6 s ≤ m (m+5)`, big otherwise. -/
import LRSpectrumFull.J56.Reduce

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

def InW (m : ℕ) (t : ℝ) : Prop :=
  1 / ((m : ℝ) + 7) ≤ t ∧ t ≤ ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7))

def Wit6 (m : ℕ) (l : List ℕ) : Prop :=
  ∃ t : ℝ, InW m t ∧ ∀ w ∈ l, Good (m + 7) ((w : ℝ) * t)

theorem Wit6.perm {m : ℕ} {l l' : List ℕ} (h : Wit6 m l) (p : l.Perm l') : Wit6 m l' := by
  obtain ⟨t, hI, hg⟩ := h
  exact ⟨t, hI, fun w hw => hg w (p.mem_iff.2 hw)⟩

theorem cast7 (m : ℕ) : ((m + 7 : ℕ) : ℝ) = (m : ℝ) + 7 := by push_cast; ring

theorem pivot_inW {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hj7 : j ≤ 7) :
    InW m (1 / ((m : ℝ) + j)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj7r : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hmr.le (sub_nonneg.2 hjr)]

theorem pivot7_good {m j w : ℕ} (hm : 0 < m) (hj7 : j ≤ 7) (h : ¬ (m + j) ∣ w) :
    Good (m + 7) ((w : ℝ) * (1 / ((m : ℝ) + j))) := by
  have e : (1 : ℝ) / ((m : ℝ) + j) = 1 / ((m + j : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact pivot_good (by omega) (by omega) h

/-- A simple speed is divisible by at most one of `m+1 .. m+7`. -/
theorem simple_one6 {m s i j : ℕ} (hs : 0 < s) (hT : 6 * s ≤ m * (m + 5)) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ 7) (h1 : (m + i) ∣ s) (h2 : (m + j) ∣ s) : False := by
  have h := pair_lcm (show m + i < m + j by omega) hs h1 h2
  have h7 : (m + j - (m + i)) = j - i := by omega
  rw [h7] at h
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [show i + d - i = d by omega] at h
  have h8 : 6 * ((m + i) * (m + (i + d))) ≤ d * (m * (m + 5)) := by
    calc 6 * ((m + i) * (m + (i + d))) ≤ 6 * (d * s) := Nat.mul_le_mul_left _ h
      _ = d * (6 * s) := by ring
      _ ≤ d * (m * (m + 5)) := Nat.mul_le_mul_left _ hT
  have h9 : (m + 1) * (m + (1 + d)) ≤ (m + i) * (m + (i + d)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hd : d ≤ 6 := by omega
  have h10 : d * (m * (m + 5)) < 6 * ((m + 1) * (m + (1 + d))) := by
    have a : d * (m * m) ≤ 6 * (m * m) := Nat.mul_le_mul_right _ hd
    have e1 : d * (m * (m + 5)) = d * (m * m) + 5 * (d * m) := by ring
    have e2 : 6 * ((m + 1) * (m + (1 + d)))
        = 6 * (m * m) + 6 * (d * m) + 12 * m + 6 * d + 6 := by ring
    omega
  omega

/-- A simple speed has at most one bad zone on the window. -/
theorem zone6 {m s : ℕ} (hm : 0 < m) (hT : 6 * s ≤ m * (m + 5)) :
    ∃ z : ℤ, ∀ t : ℝ, InW m t →
      ((s : ℝ) * t ≤ z - 1 / ((m : ℝ) + 7) ∨ (z : ℝ) + 1 / ((m : ℝ) + 7) ≤ s * t) →
      Good (m + 7) (s * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hNr : (0 : ℝ) < (m : ℝ) + 7 := by positivity
  set e : ℝ := 1 / ((m : ℝ) + 7) with he
  set xlo : ℝ := (s : ℝ) * e with hx
  refine ⟨⌊xlo - e⌋ + 1, fun t ht h => ?_⟩
  obtain ⟨hlo, hhi⟩ := ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hxt : xlo ≤ (s : ℝ) * t := mul_le_mul_of_nonneg_left hlo hs0
  have hTr : (6 : ℝ) * s ≤ m * (m + 5) := by exact_mod_cast hT
  have hlen : (s : ℝ) * t ≤ xlo + (1 - 2 * e) := by
    have h1 : (s : ℝ) * t ≤ s * (((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7))) :=
      mul_le_mul_of_nonneg_left hhi hs0
    have h2 : s * (((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7))) - xlo
        = 6 * s / (m * ((m : ℝ) + 7)) := by
      rw [hx, he]; field_simp; ring
    have h3 : 6 * (s : ℝ) / (m * ((m : ℝ) + 7)) ≤ 1 - 2 * e := by
      have h4 : 1 - 2 * e = m * ((m : ℝ) + 5) / (m * ((m : ℝ) + 7)) := by
        rw [he]; field_simp; ring
      rw [h4]
      exact div_le_div_of_nonneg_right hTr (by positivity)
    linarith
  have f1 := Int.floor_le (xlo - e)
  have f2 := Int.lt_floor_add_one (xlo - e)
  rcases h with h | h
  · refine ⟨⌊xlo - e⌋, ?_, ?_⟩
    · rw [cast7, ← he]; linarith
    · rw [cast7, ← he]; push_cast at h; linarith
  · refine ⟨⌊xlo - e⌋ + 1, ?_, ?_⟩
    · rw [cast7, ← he]; exact h
    · rw [cast7, ← he]; push_cast; linarith

/-! ### Measure -/

theorem zone_set6 {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (hT : 6 * s ≤ m * (m + 5)) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (2 / (((m : ℝ) + 7) * s)) ∧
      ∀ t, InW m t → ¬ Good (m + 7) (s * t) → t ∈ E := by
  obtain ⟨z, hz⟩ := zone6 hm hT
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨Ioo (((z : ℝ) - 1 / ((m : ℝ) + 7)) / s) (((z : ℝ) + 1 / ((m : ℝ) + 7)) / s), ?_, ?_⟩
  · rw [Real.volume_Ioo]
    apply le_of_eq
    congr 1
    field_simp; ring
  · intro t ht hb
    constructor
    · rw [div_lt_iff₀ hsr, mul_comm]
      by_contra h
      exact hb (hz t ht (Or.inl (not_lt.1 h)))
    · rw [lt_div_iff₀ hsr, mul_comm]
      by_contra h
      exact hb (hz t ht (Or.inr (not_lt.1 h)))

theorem zones6 {m : ℕ} (hm : 0 < m) : ∀ S : List ℕ,
    (∀ s ∈ S, 0 < s ∧ 6 * s ≤ m * (m + 5)) →
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal ((S.map (fun s : ℕ => 2 / (((m : ℝ) + 7) * s))).sum)
      ∧ 0 ≤ (S.map (fun s : ℕ => 2 / (((m : ℝ) + 7) * s))).sum
      ∧ ∀ t, InW m t → (∃ s ∈ S, ¬ Good (m + 7) (s * t)) → t ∈ E := by
  intro S
  induction S with
  | nil => intro _; exact ⟨∅, by simp, by simp, by simp⟩
  | cons v vs ih =>
    intro h
    obtain ⟨E, e1, e0, e2⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    obtain ⟨F, f1, f2⟩ := zone_set6 hm (h v List.mem_cons_self).1 (h v List.mem_cons_self).2
    have v0 : (0 : ℝ) ≤ 2 / (((m : ℝ) + 7) * v) := by positivity
    refine ⟨F ∪ E, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ENNReal.ofReal_add v0 e0]
      exact le_trans (measure_union_le _ _) (add_le_add f1 e1)
    · rw [List.map_cons, List.sum_cons]; exact add_nonneg v0 e0
    · rintro t ht ⟨s, hs, hb⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact Or.inl (f2 t ht hb)
      · exact Or.inr (e2 t ht ⟨s, hs, hb⟩)

theorem bnd_win6 {m w : ℕ} (hm : 0 < m) (hw : m * (m + 5) < 6 * w) :
    BndS (m + 7) w (6 / ((m : ℝ) * ((m : ℝ) + 7))) ≤ 24 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hwr : (m : ℝ) * ((m : ℝ) + 5) ≤ 6 * w := by exact_mod_cast hw.le
  have w0 : (0 : ℝ) < w := by
    have : (0 : ℝ) < m * ((m : ℝ) + 5) := by positivity
    linarith
  unfold BndS
  rw [cast7]
  have e : 2 * ((m : ℝ) + 7 - 2) / (((m : ℝ) + 7) ^ 2 * w)
      = 12 * ((m : ℝ) + 5) / (((m : ℝ) + 7) ^ 2 * (6 * w)) := by field_simp; ring
  have e2 : 12 * ((m : ℝ) + 5) / (((m : ℝ) + 7) ^ 2 * (m * ((m : ℝ) + 5)))
      = 12 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2) := by field_simp
  have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 12 * ((m : ℝ) + 5) by positivity)
    (show (0:ℝ) < ((m : ℝ) + 7) ^ 2 * (m * ((m : ℝ) + 5)) by positivity)
    (mul_le_mul_of_nonneg_left hwr (sq_nonneg ((m : ℝ) + 7)))
  rw [e]
  rw [e2] at h
  have e3 : 2 * (6 / ((m : ℝ) * ((m : ℝ) + 7))) / ((m : ℝ) + 7)
      = 12 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2) := by field_simp; ring
  rw [e3]
  have e4 : 24 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2) = 12 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2)
      + 12 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2) := by ring
  rw [e4]; linarith

/-- **Measure bound**: simple speeds `S`, big speeds `C`, no common good point. -/
theorem measure6 {m : ℕ} (hm : 0 < m) (S C : List ℕ)
    (hS : ∀ s ∈ S, 0 < s ∧ 6 * s ≤ m * (m + 5)) (hC : ∀ w ∈ C, m * (m + 5) < 6 * w)
    (hno : ¬ Wit6 m (S ++ C)) :
    6 - 24 * (C.length : ℝ) / ((m : ℝ) + 7) ≤ (S.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hN2 : 2 ≤ m + 7 := by omega
  set lo : ℝ := 1 / ((m : ℝ) + 7) with hlo
  set L : ℝ := 6 / ((m : ℝ) * ((m : ℝ) + 7)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hhi : lo + L = ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by
    rw [hlo, hL]; field_simp
  obtain ⟨E, e1, e0, e2⟩ := zones6 hm S hS
  have hCpos : ∀ w ∈ C, 0 < w := by
    intro w hw
    have := hC w hw
    omega
  obtain ⟨F, f1, f0, f2⟩ := union_badS hN2 lo L hL0 C hCpos
  have hsub : Icc lo (lo + L) ⊆ E ∪ F := by
    intro t ht
    have hI : InW m t := ⟨ht.1, hhi ▸ ht.2⟩
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hno ⟨t, hI, fun w hw => ?_⟩
    by_contra hb
    rcases List.mem_append.1 hw with hw | hw
    · exact h.1 (e2 t hI ⟨w, hw, hb⟩)
    · exact h.2 (f2 t ht ⟨w, hw, hb⟩)
  have hv := le_trans (measure_mono (μ := volume) hsub)
    (le_trans (measure_union_le E F) (add_le_add e1 f1))
  rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_add e0 f0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg e0 f0)] at hv
  have hCs : (C.map (fun w => BndS (m + 7) w L)).sum
      ≤ (C.length : ℝ) * (24 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2)) := by
    have h := List.sum_le_card_nsmul (C.map (fun w => BndS (m + 7) w L))
      (24 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2)) (by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
        exact bnd_win6 hm (hC x hx))
    rwa [List.length_map, nsmul_eq_mul] at h
  have hSs : ∀ S : List ℕ, (S.map (fun s : ℕ => 2 / (((m : ℝ) + 7) * s))).sum
      * ((m : ℝ) * ((m : ℝ) + 7)) = (S.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum := by
    intro S
    induction S with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_mul, ih]
      congr 1
      have h6 : (m : ℝ) + 7 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div]
      rcases eq_or_ne (v : ℝ) 0 with h | h
      · rw [h]; simp
      · field_simp
  have hmN : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 7) := by positivity
  have h := mul_le_mul_of_nonneg_right (le_trans hv (add_le_add (le_refl _) hCs)) hmN.le
  have eL : L * ((m : ℝ) * ((m : ℝ) + 7)) = 6 := by rw [hL]; field_simp
  have eC : (C.length : ℝ) * (24 / ((m : ℝ) * ((m : ℝ) + 7) ^ 2))
      * ((m : ℝ) * ((m : ℝ) + 7)) = 24 * (C.length : ℝ) / ((m : ℝ) + 7) := by
    field_simp
  rw [add_mul, hSs S, eL, eC] at h
  linarith

/-! ### No big speed -/

/-- Six simple speeds miss one of the seven pivots. -/
theorem no_big6 {m : ℕ} (hm : 0 < m) (S : List ℕ) (hlen : S.length ≤ 6)
    (hS : ∀ s ∈ S, 0 < s ∧ 6 * s ≤ m * (m + 5)) : Wit6 m S := by
  set f : ℕ → Option (Fin 7) := fun s =>
    if h : ∃ a : Fin 7, (m + (a.val + 1)) ∣ s then some h.choose else none with hf
  have free : ∃ i : Fin 7, some i ∉ S.map f := by
    by_contra hc
    push Not at hc
    have hsub : (Finset.univ.image (fun i : Fin 7 => some i)) ⊆ (S.map f).toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact List.mem_toFinset.2 (hc i)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
      Fintype.card_fin] at h1
    have h2 := List.toFinset_card_le (S.map f)
    rw [List.length_map] at h2
    omega
  obtain ⟨i, hi⟩ := free
  have h7 := i.isLt
  refine ⟨_, pivot_inW (j := i.val + 1) hm (by omega) (by omega), fun s hs => ?_⟩
  refine pivot7_good hm (by omega) (fun hd => hi ?_)
  refine List.mem_map.2 ⟨s, hs, ?_⟩
  have ex : ∃ a : Fin 7, (m + (a.val + 1)) ∣ s := ⟨i, hd⟩
  simp only [hf, dif_pos ex, Option.some.injEq]
  have hc := ex.choose_spec
  have h1 := ex.choose.isLt
  have s0 := (hS s hs)
  rcases lt_trichotomy ex.choose.val i.val with g | g | g
  · exact (simple_one6 s0.1 s0.2 (i := ex.choose.val + 1) (j := i.val + 1) (by omega)
      (by omega) (by omega) hc hd).elim
  · exact Fin.ext g
  · exact (simple_one6 s0.1 s0.2 (i := i.val + 1) (j := ex.choose.val + 1) (by omega)
      (by omega) (by omega) hd hc).elim

/-! ### At least four big speeds -/

theorem ratio_le_two {m s : ℕ} (h : m + 1 ≤ s) : 2 * (m : ℝ) / s ≤ 2 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have : (m : ℝ) ≤ s := by exact_mod_cast (show m ≤ s by omega)
  rw [div_le_iff₀ hs]; linarith

theorem sum_ratio_le {m : ℕ} (S : List ℕ) (h : ∀ s ∈ S, m + 1 ≤ s) :
    (S.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum ≤ (S.length : ℝ) * 2 := by
  have h' := List.sum_le_card_nsmul (S.map (fun s : ℕ => 2 * (m : ℝ) / s)) 2 (by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
    exact ratio_le_two (h s hs))
  rwa [List.length_map, nsmul_eq_mul] at h'

theorem many_big6 {m : ℕ} (hm : 42 ≤ m) (S C : List ℕ) (hlen : S.length + C.length = 6)
    (hS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5)) (hC : ∀ w ∈ C, m * (m + 5) < 6 * w)
    (h4 : 4 ≤ C.length) : Wit6 m (S ++ C) := by
  by_contra hno
  have hm0 : 0 < m := by omega
  have meas := measure6 hm0 S C (fun s hs => ⟨by have := (hS s hs).1; omega, (hS s hs).2⟩)
    hC hno
  have sum := sum_ratio_le (m := m) S (fun s hs => (hS s hs).1)
  have hmr : (42 : ℝ) ≤ m := by exact_mod_cast hm
  have eS : (S.length : ℝ) = 6 - (C.length : ℝ) := by
    have : (S.length : ℝ) + C.length = 6 := by exact_mod_cast hlen
    linarith
  have c4 : (4 : ℝ) ≤ C.length := by exact_mod_cast h4
  have c6 : (C.length : ℝ) ≤ 6 := by exact_mod_cast (show C.length ≤ 6 by omega)
  have frac : 24 * (C.length : ℝ) / ((m : ℝ) + 7) < 2 * (C.length : ℝ) - 6 := by
    rw [div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (49 : ℝ) ≤ m + 7 by linarith)
      (show (0:ℝ) ≤ 2 * (C.length : ℝ) - 6 by linarith)
    linarith
  rw [eS] at sum
  linarith

/-! ### Exactly three big speeds: the simple speeds have multiplier one -/

/-- For `m ≥ 66`, with three big speeds every one of the three simple speeds is below `2m`. -/
theorem three_big_short {m : ℕ} (hm : 66 ≤ m) (S C : List ℕ) (hS3 : S.length = 3)
    (hC3 : C.length = 3) (hS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5))
    (hC : ∀ w ∈ C, m * (m + 5) < 6 * w) (hno : ¬ Wit6 m (S ++ C)) :
    ∀ s ∈ S, s < 2 * m := by
  intro x hx
  by_contra h2
  have hm0 : 0 < m := by omega
  have meas := measure6 hm0 S C (fun s hs => ⟨by have := (hS s hs).1; omega, (hS s hs).2⟩)
    hC hno
  have perm := List.perm_cons_erase hx
  have e := (perm.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum_eq
  rw [List.map_cons, List.sum_cons] at e
  have sum := sum_ratio_le (m := m) (S.erase x)
    (fun s hs => (hS s (List.mem_of_mem_erase hs)).1)
  have l2 : (S.erase x).length = 2 := by rw [List.length_erase_of_mem hx, hS3]
  have hx1 : 2 * (m : ℝ) / x ≤ 1 := by
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have : 2 * (m : ℝ) ≤ x := by exact_mod_cast (show 2 * m ≤ x by omega)
    rw [div_le_one hx0]; exact this
  have hmr : (66 : ℝ) ≤ m := by exact_mod_cast hm
  have frac : 24 * (C.length : ℝ) / ((m : ℝ) + 7) < 1 := by
    rw [hC3, div_lt_one (by positivity)]
    push_cast; linarith
  rw [l2] at sum
  push_cast at sum
  linarith

/-! ### The conditional theorem -/

/-- What is still open for large `m`: between one and three big speeds. -/
def Residual (m : ℕ) : Prop :=
  ∀ S C : List ℕ, S.length + C.length = 6 → 1 ≤ C.length → C.length ≤ 3 →
    (∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5)) → (∀ w ∈ C, m * (m + 5) < 6 * w) →
    Wit6 m (S ++ C)

theorem wit6_of_residual {m : ℕ} (hm : 42 ≤ m) (R : Residual m) (ws : List ℕ)
    (hlen : ws.length = 6) (hge : ∀ w ∈ ws, m + 1 ≤ w) : Wit6 m ws := by
  have hm0 : 0 < m := by omega
  set p : ℕ → Bool := fun s => decide (6 * s ≤ m * (m + 5)) with hp
  set S := ws.filter p with hS
  set C := ws.filter (fun s => !p s) with hC
  have perm : (S ++ C).Perm ws := List.filter_append_perm p ws
  have hl : S.length + C.length = 6 := by
    have := perm.length_eq
    rw [List.length_append] at this; omega
  have sS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5) := by
    intro s hs
    rw [hS, List.mem_filter] at hs
    exact ⟨hge s hs.1, of_decide_eq_true hs.2⟩
  have sC : ∀ s ∈ C, m * (m + 5) < 6 * s := by
    intro s hs
    rw [hC, List.mem_filter] at hs
    have h := hs.2
    simp only [hp, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  refine Wit6.perm ?_ perm
  by_cases c0 : C.length = 0
  · have hCn : C = [] := List.length_eq_zero_iff.1 c0
    rw [hCn, List.append_nil]
    exact no_big6 hm0 S (by omega) (fun s hs =>
      ⟨by have := (sS s hs).1; omega, (sS s hs).2⟩)
  by_cases c4 : 4 ≤ C.length
  · exact many_big6 hm S C hl sS sC c4
  exact R S C hl (by omega) (by omega) sS sC

theorem finOK6_of_residual {m : ℕ} (hm : 42 ≤ m) (R : Residual m) : FinOK 6 m := by
  intro ws hlen hge
  obtain ⟨t, hI, hg⟩ := wit6_of_residual hm R ws hlen hge
  refine ⟨t, ⟨⟨1, m + 6 + 1, m + 6, m * (m + 6 + 1)⟩, by simp [window], ?_, ?_⟩, hg⟩
  · have e : (((1 : ℕ)) : ℝ) / (((m + 6 + 1 : ℕ)) : ℝ) = 1 / ((m : ℝ) + 7) := by
      push_cast; ring
    show (((1 : ℕ)) : ℝ) / (((m + 6 + 1 : ℕ)) : ℝ) ≤ t
    rw [e]; exact hI.1
  · have e : (((m + 6 : ℕ)) : ℝ) / (((m * (m + 6 + 1) : ℕ)) : ℝ)
        = ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by
      push_cast; ring
    show t ≤ (((m + 6 : ℕ)) : ℝ) / (((m * (m + 6 + 1) : ℕ)) : ℝ)
    rw [e]; exact hI.2

/-- **J(6), conditional**: from the finite checks for `6 ≤ m ≤ M` and the residual case for
every `m > M` (any `M ≥ 41`). -/
theorem J6_of (M : ℕ) (hM : 41 ≤ M) (fin : ∀ m, 6 ≤ m → m ≤ M → FinOK 6 m)
    (res : ∀ m, M < m → Residual m) : J9.JStatement 6 := by
  intro m hm w hw
  refine jat_of_finOK (by omega) ?_ w hw
  by_cases h : m ≤ M
  · exact fin m hm h
  · exact finOK6_of_residual (by omega) (res m (by omega))

end LRSpectrumFull.J6
