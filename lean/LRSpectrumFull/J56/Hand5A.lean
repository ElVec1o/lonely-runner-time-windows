/- J(5), hand part (large `m`): at most one big speed, and the measure bound.
Notation: `N = m+6`, window `[1/N, (m+5)/(mN)]`, pivots `1/(m+j)`, `j = 1..6`.
A speed `s` is simple if `5 s ≤ m (m+4)`, big otherwise. -/
import LRSpectrumFull.J56.Wit

namespace LRSpectrumFull.J56

open LRSpectrumFull.J3 MeasureTheory Set

def InW (m : ℕ) (t : ℝ) : Prop :=
  1 / ((m : ℝ) + 6) ≤ t ∧ t ≤ ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6))

def Wit5 (m : ℕ) (l : List ℕ) : Prop :=
  ∃ t : ℝ, InW m t ∧ ∀ w ∈ l, Good (m + 6) ((w : ℝ) * t)

theorem Wit5.perm {m : ℕ} {l l' : List ℕ} (h : Wit5 m l) (p : l.Perm l') : Wit5 m l' := by
  obtain ⟨t, hI, hg⟩ := h
  exact ⟨t, hI, fun w hw => hg w (p.mem_iff.2 hw)⟩

theorem cast6 (m : ℕ) : ((m + 6 : ℕ) : ℝ) = (m : ℝ) + 6 := by push_cast; ring

theorem pivot_inW {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hj6 : j ≤ 6) :
    InW m (1 / ((m : ℝ) + j)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hmr.le (sub_nonneg.2 hjr)]

theorem pivot6_good {m j w : ℕ} (hm : 0 < m) (hj6 : j ≤ 6) (h : ¬ (m + j) ∣ w) :
    Good (m + 6) ((w : ℝ) * (1 / ((m : ℝ) + j))) := by
  have e : (1 : ℝ) / ((m : ℝ) + j) = 1 / ((m + j : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact pivot_good (by omega) (by omega) h

/-- A simple speed is divisible by at most one of `m+1 .. m+6`. -/
theorem simple_one5 {m s i j : ℕ} (hs : 0 < s) (hT : 5 * s ≤ m * (m + 4)) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ 6) (h1 : (m + i) ∣ s) (h2 : (m + j) ∣ s) : False := by
  have h := pair_lcm (show m + i < m + j by omega) hs h1 h2
  have h7 : (m + j - (m + i)) = j - i := by omega
  rw [h7] at h
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [show i + d - i = d by omega] at h
  have h8 : 5 * ((m + i) * (m + (i + d))) ≤ d * (m * (m + 4)) := by
    calc 5 * ((m + i) * (m + (i + d))) ≤ 5 * (d * s) := Nat.mul_le_mul_left _ h
      _ = d * (5 * s) := by ring
      _ ≤ d * (m * (m + 4)) := Nat.mul_le_mul_left _ hT
  have h9 : (m + 1) * (m + (1 + d)) ≤ (m + i) * (m + (i + d)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hd : d ≤ 5 := by omega
  have h10 : d * (m * (m + 4)) < 5 * ((m + 1) * (m + (1 + d))) := by
    have a : d * (m * m) ≤ 5 * (m * m) := Nat.mul_le_mul_right _ hd
    have e1 : d * (m * (m + 4)) = d * (m * m) + 4 * (d * m) := by ring
    have e2 : 5 * ((m + 1) * (m + (1 + d)))
        = 5 * (m * m) + 5 * (d * m) + 10 * m + 5 * d + 5 := by ring
    omega
  omega

/-- A simple speed has at most one bad zone on the window. -/
theorem zone5 {m s : ℕ} (hm : 0 < m) (hT : 5 * s ≤ m * (m + 4)) :
    ∃ z : ℤ, ∀ t : ℝ, InW m t →
      ((s : ℝ) * t ≤ z - 1 / ((m : ℝ) + 6) ∨ (z : ℝ) + 1 / ((m : ℝ) + 6) ≤ s * t) →
      Good (m + 6) (s * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hNr : (0 : ℝ) < (m : ℝ) + 6 := by positivity
  set e : ℝ := 1 / ((m : ℝ) + 6) with he
  set xlo : ℝ := (s : ℝ) * e with hx
  refine ⟨⌊xlo - e⌋ + 1, fun t ht h => ?_⟩
  obtain ⟨hlo, hhi⟩ := ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hxt : xlo ≤ (s : ℝ) * t := mul_le_mul_of_nonneg_left hlo hs0
  have hTr : (5 : ℝ) * s ≤ m * (m + 4) := by exact_mod_cast hT
  have hlen : (s : ℝ) * t ≤ xlo + (1 - 2 * e) := by
    have h1 : (s : ℝ) * t ≤ s * (((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6))) :=
      mul_le_mul_of_nonneg_left hhi hs0
    have h2 : s * (((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6))) - xlo
        = 5 * s / (m * ((m : ℝ) + 6)) := by
      rw [hx, he]; field_simp; ring
    have h3 : 5 * (s : ℝ) / (m * ((m : ℝ) + 6)) ≤ 1 - 2 * e := by
      have h4 : 1 - 2 * e = m * ((m : ℝ) + 4) / (m * ((m : ℝ) + 6)) := by
        rw [he]; field_simp; ring
      rw [h4]
      exact div_le_div_of_nonneg_right hTr (by positivity)
    linarith
  have f1 := Int.floor_le (xlo - e)
  have f2 := Int.lt_floor_add_one (xlo - e)
  rcases h with h | h
  · refine ⟨⌊xlo - e⌋, ?_, ?_⟩
    · rw [cast6, ← he]; linarith
    · rw [cast6, ← he]; push_cast at h; linarith
  · refine ⟨⌊xlo - e⌋ + 1, ?_, ?_⟩
    · rw [cast6, ← he]; exact h
    · rw [cast6, ← he]; push_cast; linarith

/-! ### Measure -/

theorem zone_set5 {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (hT : 5 * s ≤ m * (m + 4)) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (2 / (((m : ℝ) + 6) * s)) ∧
      ∀ t, InW m t → ¬ Good (m + 6) (s * t) → t ∈ E := by
  obtain ⟨z, hz⟩ := zone5 hm hT
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨Ioo (((z : ℝ) - 1 / ((m : ℝ) + 6)) / s) (((z : ℝ) + 1 / ((m : ℝ) + 6)) / s), ?_, ?_⟩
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

theorem zones5 {m : ℕ} (hm : 0 < m) : ∀ S : List ℕ,
    (∀ s ∈ S, 0 < s ∧ 5 * s ≤ m * (m + 4)) →
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal ((S.map (fun s : ℕ => 2 / (((m : ℝ) + 6) * s))).sum)
      ∧ 0 ≤ (S.map (fun s : ℕ => 2 / (((m : ℝ) + 6) * s))).sum
      ∧ ∀ t, InW m t → (∃ s ∈ S, ¬ Good (m + 6) (s * t)) → t ∈ E := by
  intro S
  induction S with
  | nil => intro _; exact ⟨∅, by simp, by simp, by simp⟩
  | cons v vs ih =>
    intro h
    obtain ⟨E, e1, e0, e2⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    obtain ⟨F, f1, f2⟩ := zone_set5 hm (h v List.mem_cons_self).1 (h v List.mem_cons_self).2
    have v0 : (0 : ℝ) ≤ 2 / (((m : ℝ) + 6) * v) := by positivity
    refine ⟨F ∪ E, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ENNReal.ofReal_add v0 e0]
      exact le_trans (measure_union_le _ _) (add_le_add f1 e1)
    · rw [List.map_cons, List.sum_cons]; exact add_nonneg v0 e0
    · rintro t ht ⟨s, hs, hb⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact Or.inl (f2 t ht hb)
      · exact Or.inr (e2 t ht ⟨s, hs, hb⟩)

theorem bnd_win {m w : ℕ} (hm : 0 < m) (hw : m * (m + 4) < 5 * w) :
    BndS (m + 6) w (5 / ((m : ℝ) * ((m : ℝ) + 6))) ≤ 20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hwr : (m : ℝ) * ((m : ℝ) + 4) ≤ 5 * w := by exact_mod_cast hw.le
  have w0 : (0 : ℝ) < w := by
    have : (0 : ℝ) < m * ((m : ℝ) + 4) := by positivity
    linarith
  unfold BndS
  rw [cast6]
  have e : 2 * ((m : ℝ) + 6 - 2) / (((m : ℝ) + 6) ^ 2 * w)
      = 10 * ((m : ℝ) + 4) / (((m : ℝ) + 6) ^ 2 * (5 * w)) := by field_simp; ring
  have e2 : 10 * ((m : ℝ) + 4) / (((m : ℝ) + 6) ^ 2 * (m * ((m : ℝ) + 4)))
      = 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by field_simp
  have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 10 * ((m : ℝ) + 4) by positivity)
    (show (0:ℝ) < ((m : ℝ) + 6) ^ 2 * (m * ((m : ℝ) + 4)) by positivity)
    (mul_le_mul_of_nonneg_left hwr (sq_nonneg ((m : ℝ) + 6)))
  rw [e]
  rw [e2] at h
  have e3 : 2 * (5 / ((m : ℝ) * ((m : ℝ) + 6))) / ((m : ℝ) + 6)
      = 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by field_simp; ring
  rw [e3]
  have e4 : 20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) = 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2)
      + 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by ring
  rw [e4]; linarith

/-- **Measure bound**: simple speeds `S`, big speeds `C`, no common good point. -/
theorem measure5 {m : ℕ} (hm : 0 < m) (S C : List ℕ)
    (hS : ∀ s ∈ S, 0 < s ∧ 5 * s ≤ m * (m + 4)) (hC : ∀ w ∈ C, m * (m + 4) < 5 * w)
    (hno : ¬ Wit5 m (S ++ C)) :
    5 - 20 * (C.length : ℝ) / ((m : ℝ) + 6) ≤ (S.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hN2 : 2 ≤ m + 6 := by omega
  set lo : ℝ := 1 / ((m : ℝ) + 6) with hlo
  set L : ℝ := 5 / ((m : ℝ) * ((m : ℝ) + 6)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hhi : lo + L = ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) := by
    rw [hlo, hL]; field_simp
  obtain ⟨E, e1, e0, e2⟩ := zones5 hm S hS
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
  have hCs : (C.map (fun w => BndS (m + 6) w L)).sum
      ≤ (C.length : ℝ) * (20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2)) := by
    have h := List.sum_le_card_nsmul (C.map (fun w => BndS (m + 6) w L))
      (20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2)) (by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
        exact bnd_win hm (hC x hx))
    rwa [List.length_map, nsmul_eq_mul] at h
  have hSs : ∀ S : List ℕ, (S.map (fun s : ℕ => 2 / (((m : ℝ) + 6) * s))).sum
      * ((m : ℝ) * ((m : ℝ) + 6)) = (S.map (fun s : ℕ => 2 * (m : ℝ) / s)).sum := by
    intro S
    induction S with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_mul, ih]
      congr 1
      have h6 : (m : ℝ) + 6 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div]
      rcases eq_or_ne (v : ℝ) 0 with h | h
      · rw [h]; simp
      · field_simp
  have hmN : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 6) := by positivity
  have h := mul_le_mul_of_nonneg_right (le_trans hv (add_le_add (le_refl _) hCs)) hmN.le
  have eL : L * ((m : ℝ) * ((m : ℝ) + 6)) = 5 := by rw [hL]; field_simp
  have eC : (C.length : ℝ) * (20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2))
      * ((m : ℝ) * ((m : ℝ) + 6)) = 20 * (C.length : ℝ) / ((m : ℝ) + 6) := by
    field_simp
  rw [add_mul, hSs S, eL, eC] at h
  linarith

/-! ### At most one big speed -/

/-- Margin at `1/(m+j) + σ/(N w)`, `σ = ±1`: it fails only if `s ≡ -σ` and `s` is large. -/
theorem side_spoil {m j s w : ℕ} (hm : 7 ≤ m) (hj : 1 ≤ j) (hj5 : j ≤ 5) (hs : 0 < s)
    (hT : 5 * s ≤ m * (m + 4)) (hw : m * (m + 4) < 5 * w) (hnd : ¬ (m + j) ∣ s)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : ¬ Good (m + 6) ((s : ℝ) * (1 / ((m : ℝ) + j) + σ * (1 / (((m : ℝ) + 6) * w))))) :
    (∃ c : ℤ, (s : ℤ) + σ = ((m : ℤ) + j) * c) ∧ (6 - j) * w < (m + j) * s := by
  have hq : 0 < m + j := by omega
  have hsw : s < w := by omega
  have hw0 : 0 < w := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  set q : ℝ := (m : ℝ) + j with hqr
  have q0 : 0 < q := by positivity
  set N : ℝ := (m : ℝ) + 6 with hNr
  have N0 : 0 < N := by positivity
  have hqN : q ≤ N := by rw [hqr, hNr]; linarith
  have hr0 : 0 < s % (m + j) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hr1 : s % (m + j) < m + j := Nat.mod_lt _ hq
  have hdm := Nat.div_add_mod s (m + j)
  set k := s / (m + j) with hk
  set r := s % (m + j) with hr
  have hsq : (s : ℝ) / q = k + r / q := by
    have : (s : ℝ) = q * k + r := by
      rw [hqr]; exact_mod_cast hdm.symm
    rw [this]; field_simp
  set u : ℝ := (s : ℝ) / (N * w) with hu
  have u0 : 0 < u := by positivity
  have usmall : u < 1 / N := by
    rw [hu, div_lt_div_iff₀ (by positivity) N0, one_mul]
    have : (s : ℝ) < w := by exact_mod_cast hsw
    nlinarith
  have eq1 : (s : ℝ) * (1 / q + σ * (1 / (N * w))) = k + r / q + σ * u := by
    rw [← hsq, hu]; ring
  rw [eq1] at h
  have hr1r : (r : ℝ) + 1 ≤ q := by rw [hqr]; exact_mod_cast hr1
  have hr0r : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrq1 : 1 / q ≤ (r : ℝ) / q := div_le_div_of_nonneg_right hr0r q0.le
  have hrq2 : (r : ℝ) / q ≤ 1 - 1 / q := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one q0]; exact hr1r
  have h1N : 1 / N ≤ 1 / q := one_div_le_one_div_of_le q0 hqN
  have h2N : 2 / N ≤ 1 / 2 := by
    rw [div_le_iff₀ N0, hNr]
    have : (0 : ℝ) ≤ m := hmr.le
    linarith
  have e2N : 2 / N = 1 / N + 1 / N := by ring
  have goodk : 1 / N ≤ r / q + σ * u → r / q + σ * u ≤ 1 - 1 / N → False := by
    intro a b
    apply h
    refine ⟨(k : ℤ), ?_, ?_⟩
    · rw [cast6, ← hNr, Int.cast_natCast]; linarith
    · rw [cast6, ← hNr, Int.cast_natCast]; linarith
  -- the only residue which can fail
  have key : (s : ℤ) + σ = ((m : ℤ) + j) * (if σ = 1 then (k : ℤ) + 1 else k) ∧
      1 / q - 1 / N < u := by
    have hdmZ : (s : ℤ) = ((m : ℤ) + j) * k + r := by exact_mod_cast hdm.symm
    rcases hσ with hσ | hσ
    · subst hσ
      push_cast at goodk
      have hfail : 1 - 1 / N < r / q + u := by
        by_contra c
        exact goodk (by linarith) (by linarith [not_lt.1 c])
      have hrq : r + 1 = m + j := by
        by_contra c
        have : r + 2 ≤ m + j := by omega
        have : (r : ℝ) + 2 ≤ q := by rw [hqr]; exact_mod_cast this
        have h3 : (r : ℝ) / q ≤ 1 - 2 / q := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one q0]; exact this
        have e : 2 / q = 1 / q + 1 / q := by ring
        linarith
      constructor
      · rw [if_pos rfl, hdmZ]
        have : (r : ℤ) + 1 = (m : ℤ) + j := by exact_mod_cast hrq
        linear_combination this
      · have : (r : ℝ) + 1 = q := by rw [hqr]; exact_mod_cast hrq
        have e : (r : ℝ) / q = 1 - 1 / q := by
          rw [eq_sub_iff_add_eq, ← add_div, this, div_self q0.ne']
        linarith
    · subst hσ
      push_cast at goodk
      have hfail : r / q - u < 1 / N := by
        by_contra c
        exact goodk (by linarith [not_lt.1 c]) (by linarith [div_nonneg (zero_le_one' ℝ) q0.le])
      have hr' : r = 1 := by
        by_contra c
        have : 2 ≤ r := by omega
        have : (2 : ℝ) ≤ r := by exact_mod_cast this
        have h3 : 2 / q ≤ (r : ℝ) / q := div_le_div_of_nonneg_right this q0.le
        have e : 2 / q = 1 / q + 1 / q := by ring
        linarith
      constructor
      · rw [if_neg (by norm_num), hdmZ, hr']; push_cast; ring
      · have e : (r : ℝ) / q = 1 / q := by rw [hr']; simp
        linarith
  refine ⟨⟨_, key.1⟩, ?_⟩
  have h2 := key.2
  have e : 1 / q - 1 / N = (6 - j) / (q * N) := by
    rw [hqr, hNr]; field_simp; ring
  rw [e, hu, div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : ((6 : ℝ) - j) * w < q * s := by
    have : ((6 : ℝ) - j) * w * (N * 1) < q * s * N := by nlinarith
    rw [mul_one] at this
    exact lt_of_mul_lt_mul_right this N0.le
  have e6 : (((6 - j : ℕ)) : ℝ) = 6 - j := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have : (((6 - j) * w : ℕ) : ℝ) < (((m + j) * s : ℕ) : ℝ) := by
    rw [Nat.cast_mul, e6, Nat.cast_mul, Nat.cast_add, ← hqr]; exact h3
  exact_mod_cast this

/-- A simple speed divisible by `m+a`, with `s ≡ ∓1 (mod m+j)`, is `m+a` with `a ≤ j+1`. -/
theorem cover_unit5 {m j a s : ℕ} (hm : 104 ≤ m) (hj : 1 ≤ j) (hj5 : j ≤ 5) (ha : 1 ≤ a)
    (ha6 : a ≤ 6) (haj : a ≠ j) (hs : 0 < s) (hT : 5 * s ≤ m * (m + 4))
    (hda : (m + a) ∣ s) (ε c : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hc : (s : ℤ) + ε = ((m : ℤ) + j) * c) : s = m + a ∧ a ≤ j + 1 := by
  obtain ⟨x, hx⟩ := hda
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hx; omega
    · exact h
  have h5x : 5 * x < m + 4 := by
    by_contra h
    have h1 : (m + 4) * (m + 1) ≤ (5 * x) * (m + a) := Nat.mul_le_mul (by omega) (by omega)
    have e : (5 * x) * (m + a) = 5 * s := by rw [hx]; ring
    have e2 : (m + 4) * (m + 1) = m * (m + 4) + (m + 4) := by ring
    omega
  have hZ : ((m : ℤ) + j) * (c - x) = (x : ℤ) * ((a : ℤ) - j) + ε := by
    have h2 : (s : ℤ) = ((m : ℤ) + a) * x := by exact_mod_cast hx
    linear_combination -hc + h2
  have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx0
  have hx5 : (5 : ℤ) * x ≤ m + 3 := by exact_mod_cast (by omega : 5 * x ≤ m + 3)
  have hmZ : (104 : ℤ) ≤ m := by exact_mod_cast hm
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have haZ6 : (a : ℤ) ≤ 6 := by exact_mod_cast ha6
  have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hjZ5 : (j : ℤ) ≤ 5 := by exact_mod_cast hj5
  have hd : (a : ℤ) - j = -4 ∨ (a : ℤ) - j = -3 ∨ (a : ℤ) - j = -2 ∨ (a : ℤ) - j = -1 ∨
      (a : ℤ) - j = 1 ∨ (a : ℤ) - j = 2 ∨ (a : ℤ) - j = 3 ∨ (a : ℤ) - j = 4 ∨
      (a : ℤ) - j = 5 := by omega
  have hylo : -(m : ℤ) ≤ (x : ℤ) * ((a : ℤ) - j) + ε := by
    rcases hd with h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega
  have hyhi : (x : ℤ) * ((a : ℤ) - j) + ε < (m : ℤ) + 5 := by
    rcases hd with h | h | h | h | h | h | h | h | h <;> rw [h] <;> omega
  have hd0 : 0 ≤ c - x := by
    by_contra h
    have : ((m : ℤ) + j) * (c - x) ≤ ((m : ℤ) + j) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    omega
  have hd1 : c - x ≤ 1 := by
    by_contra h
    have : ((m : ℤ) + j) * 2 ≤ ((m : ℤ) + j) * (c - x) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    omega
  rcases (show c - (x : ℤ) = 0 ∨ c - (x : ℤ) = 1 by omega) with h | h
  · rw [h, mul_zero] at hZ
    have hx' : x = 1 ∧ a ≤ j + 1 := by
      rcases hd with g | g | g | g | g | g | g | g | g <;> rw [g] at hZ <;> omega
    obtain ⟨x1, hle⟩ := hx'
    rw [x1, mul_one] at hx
    exact ⟨hx, hle⟩
  · exfalso
    rw [h, mul_one] at hZ
    rcases hd with g | g | g | g | g | g | g | g | g
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · -- `j = 1`, `a = 6`: `x` would be too large for a simple speed
      rw [g] at hZ
      have hj1 : j = 1 := by omega
      have ha' : a = 6 := by omega
      have hxm : m ≤ 5 * x := by omega
      have h1 : m * (m + 6) ≤ (5 * x) * (m + 6) := Nat.mul_le_mul_right _ hxm
      have e : (5 * x) * (m + 6) = 5 * s := by rw [hx, ha']; ring
      have h2 : m * (m + 4) < m * (m + 6) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega

/-- Four uncovered pivots: no simple speed is large enough to spoil. -/
theorem no_spoil5 {m j k l s w : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkl : k < l)
    (hl : l ≤ 6) (hw : 0 < w) (hT : 5 * s ≤ m * (m + 4))
    (hG : (k - j) * ((l - j) * (l - k)) ≤ 5 * (6 - j))
    (dj : (m + j) ∣ w) (dk : (m + k) ∣ w) (dl : (m + l) ∣ w)
    (hf : (6 - j) * w < (m + j) * s) : False := by
  have h := triple_lcm (a := m + j) (b := m + k) (c := m + l) (by omega) (by omega) (by omega)
    hw dj dk dl
  have e1 : m + k - (m + j) = k - j := by omega
  have e2 : m + l - (m + j) = l - j := by omega
  have e3 : m + l - (m + k) = l - k := by omega
  rw [e1, e2, e3] at h
  have h8 : (m + j) * ((m + k) * (m + l)) ≤ 5 * (6 - j) * w := by
    rw [← mul_assoc]; exact le_trans h (Nat.mul_le_mul_right _ hG)
  have h9 : m * (m + 4) ≤ (m + k) * (m + l) := by
    have a : (m + 2) * (m + 3) ≤ (m + k) * (m + l) := Nat.mul_le_mul (by omega) (by omega)
    have e : (m + 2) * (m + 3) = m * (m + 4) + (m + 6) := by ring
    omega
  have h10 : (m + j) * (5 * s) ≤ 5 * ((6 - j) * w) := by
    calc (m + j) * (5 * s) ≤ (m + j) * (m * (m + 4)) := Nat.mul_le_mul_left _ hT
      _ ≤ (m + j) * ((m + k) * (m + l)) := Nat.mul_le_mul_left _ h9
      _ ≤ 5 * (6 - j) * w := h8
      _ = 5 * ((6 - j) * w) := by ring
  have e : (m + j) * (5 * s) = 5 * ((m + j) * s) := by ring
  omega

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- Among four of the pivots `1..6` there are three with small differences. -/
theorem skelG : ∀ a b c d : Fin 6, a < b → b < c → c < d →
    (b.val - a.val) * ((c.val - a.val) * (c.val - b.val)) ≤ 5 * (5 - a.val) ∨
    (b.val - a.val) * ((d.val - a.val) * (d.val - b.val)) ≤ 5 * (5 - a.val) ∨
    (c.val - a.val) * ((d.val - a.val) * (d.val - c.val)) ≤ 5 * (5 - a.val) := by
  decide +kernel

/-- The pivot covered by a simple speed (index `0..5`). -/
theorem cover_data5 (m s : ℕ) (hs : 0 < s) (hT : 5 * s ≤ m * (m + 4)) :
    ∃ c : Option (Fin 6),
      (∀ i : Fin 6, c ≠ some i → ¬ (m + (i.val + 1)) ∣ s) ∧
      (∀ a : Fin 6, c = some a → (m + (a.val + 1)) ∣ s) := by
  by_cases h : ∃ a : Fin 6, (m + (a.val + 1)) ∣ s
  · obtain ⟨a, ha⟩ := h
    refine ⟨some a, fun i hi hd => hi ?_, fun b hb => by
      rw [Option.some.injEq] at hb; rw [← hb]; exact ha⟩
    have h1 := a.isLt
    have h2 := i.isLt
    rcases lt_trichotomy i.val a.val with g | g | g
    · exact (simple_one5 hs hT (i := i.val + 1) (j := a.val + 1) (by omega) (by omega)
        (by omega) hd ha).elim
    · rw [Fin.ext g]
    · exact (simple_one5 hs hT (i := a.val + 1) (j := i.val + 1) (by omega) (by omega)
        (by omega) ha hd).elim
  · exact ⟨none, fun i _ hd => h ⟨i, hd⟩, fun a g => by simp at g⟩

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- Four simple speeds cover at most four of six pivots, hence two are free. -/
theorem skelU : ∀ c1 c2 c3 c4 : Option (Fin 6), ∃ j k : Fin 6, j < k ∧
    (c1 ≠ some j ∧ c2 ≠ some j ∧ c3 ≠ some j ∧ c4 ≠ some j) ∧
    (c1 ≠ some k ∧ c2 ≠ some k ∧ c3 ≠ some k ∧ c4 ≠ some k) := by
  decide +kernel

/-- Five simple speeds miss a pivot. -/
theorem five_pivot (l : List (Option (Fin 6))) (h : l.length ≤ 5) :
    ∃ i : Fin 6, some i ∉ l := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ.image (fun i : Fin 6 => some i)) ⊆ l.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact List.mem_toFinset.2 (hc i)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin] at h1
  have h2 := List.toFinset_card_le l
  omega

/-- Pigeonhole used for the free speeds: two speeds covering nothing leave four free pivots. -/
theorem four_free (c1 c2 : Option (Fin 6)) (j : Fin 6) (h1 : c1 ≠ some j) (h2 : c2 ≠ some j) :
    ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
      ∀ x ∈ [a, b, c, d], c1 ≠ some x ∧ c2 ≠ some x := by
  set F : Finset (Fin 6) := Finset.univ.filter (fun x => c1 ≠ some x ∧ c2 ≠ some x) with hF
  have hcard : 4 ≤ F.card := by
    have hsub : Finset.univ \ (c1.toFinset ∪ c2.toFinset) ⊆ F := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union, not_or, Option.mem_toFinset,
        Option.mem_toFinset] at hx
      rw [hF, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun e => hx.2.1 e, fun e => hx.2.2 e⟩
    have h3 := Finset.card_le_card hsub
    have h4 := Finset.le_card_sdiff (c1.toFinset ∪ c2.toFinset) Finset.univ
    have h5 := Finset.card_union_le c1.toFinset c2.toFinset
    have h6 : ∀ o : Option (Fin 6), o.toFinset.card ≤ 1 := by
      intro o; cases o <;> simp
    have := h6 c1
    have := h6 c2
    rw [Finset.card_univ, Fintype.card_fin] at h4
    omega
  obtain ⟨G, hG, hG4⟩ := Finset.exists_subset_card_eq hcard
  set e := G.orderEmbOfFin hG4 with he
  refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide), e.strictMono (by decide),
    e.strictMono (by decide), fun x hx => ?_⟩
  have : x ∈ G := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact G.orderEmbOfFin_mem hG4 _
  exact (Finset.mem_filter.1 (hG this)).2

/-- **At most one big speed**: four simple speeds and one big speed. -/
theorem one_big5 {m w : ℕ} (hm : 104 ≤ m) (S : List ℕ) (hlen : S.length = 4)
    (hS : ∀ s ∈ S, 0 < s ∧ 5 * s ≤ m * (m + 4)) (hwT : m * (m + 4) < 5 * w) :
    Wit5 m (S ++ [w]) := by
  have hw : 0 < w := by omega
  have hm0 : 0 < m := by omega
  by_contra hno
  -- a pivot good for everything gives a witness
  have hpiv : ∀ i : Fin 6, (∀ s ∈ S, ¬ (m + (i.val + 1)) ∣ s) → (m + (i.val + 1)) ∣ w := by
    intro i hi
    by_contra hd
    have h6 := i.isLt
    refine hno ⟨_, pivot_inW (j := i.val + 1) hm0 (by omega) (by omega), fun x hx => ?_⟩
    refine pivot6_good hm0 (by omega) ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact hi x hx
    · rw [List.mem_singleton] at hx; rw [hx]; exact hd
  match S, hlen with
  | [s1, s2, s3, s4], _ =>
    obtain ⟨c1, n1, y1⟩ := cover_data5 m s1 (hS s1 (by simp)).1 (hS s1 (by simp)).2
    obtain ⟨c2, n2, y2⟩ := cover_data5 m s2 (hS s2 (by simp)).1 (hS s2 (by simp)).2
    obtain ⟨c3, n3, y3⟩ := cover_data5 m s3 (hS s3 (by simp)).1 (hS s3 (by simp)).2
    obtain ⟨c4, n4, y4⟩ := cover_data5 m s4 (hS s4 (by simp)).1 (hS s4 (by simp)).2
    have hU : ∀ i : Fin 6, c1 ≠ some i → c2 ≠ some i → c3 ≠ some i → c4 ≠ some i →
        (m + (i.val + 1)) ∣ w := by
      intro i a b c d
      refine hpiv i (fun s hs => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      exacts [n1 i a, n2 i b, n3 i c, n4 i d]
    -- the smallest uncovered pivot and a second one
    set P : Fin 6 → Prop := fun i => c1 ≠ some i ∧ c2 ≠ some i ∧ c3 ≠ some i ∧ c4 ≠ some i
      with hP
    obtain ⟨a, b, hab, Pa, Pb⟩ := skelU c1 c2 c3 c4
    set U : Finset (Fin 6) := Finset.univ.filter P with hUdef
    have hUne : U.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, Pa⟩⟩
    set j0 := U.min' hUne with hj0
    have Pj0 : P j0 := (Finset.mem_filter.1 (U.min'_mem hUne)).2
    obtain ⟨jp, hjp, Pjp⟩ : ∃ jp : Fin 6, j0 < jp ∧ P jp := by
      have h1 : j0 ≤ a := U.min'_le a (Finset.mem_filter.2 ⟨Finset.mem_univ _, Pa⟩)
      exact ⟨b, lt_of_le_of_lt h1 hab, Pb⟩
    set j : ℕ := j0.val + 1 with hj
    have hj1 : 1 ≤ j := by omega
    have hjpv : j0.val < jp.val := hjp
    have hjp6 := jp.isLt
    have hj5 : j ≤ 5 := by omega
    have djw : (m + j) ∣ w := hU j0 Pj0.1 Pj0.2.1 Pj0.2.2.1 Pj0.2.2.2
    have dpw : (m + (jp.val + 1)) ∣ w := hU jp Pjp.1 Pjp.2.1 Pjp.2.2.1 Pjp.2.2.2
    set t0 : ℝ := 1 / ((m : ℝ) + j) with ht0
    set ρ : ℝ := 1 / (((m : ℝ) + 6) * w) with hρ
    have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
    have hwr : (m : ℝ) * ((m : ℝ) + 4) < 5 * w := by exact_mod_cast hwT
    have hwr0 : (0 : ℝ) < w := by exact_mod_cast hw
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjr5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
    have ρ0 : 0 < ρ := by positivity
    -- both points lie in the window
    have hρ1 : ρ ≤ 5 / (((m : ℝ) + 6) * (m * ((m : ℝ) + 4))) := by
      rw [hρ, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hwr.le (show (0:ℝ) ≤ (m:ℝ) + 6 by positivity)
      linear_combination this
    have hρlo : ρ ≤ t0 - 1 / ((m : ℝ) + 6) := by
      refine le_trans hρ1 ?_
      have e : t0 - 1 / ((m : ℝ) + 6) = (6 - j) / (((m : ℝ) + j) * ((m : ℝ) + 6)) := by
        rw [ht0]; field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 5 * ((m : ℝ) + j) ≤ 1 * (m * ((m : ℝ) + 4)) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (m:ℝ) + 6 by positivity)
      have h3 : 1 * (((m : ℝ) + 6) * (m * ((m : ℝ) + 4)))
          ≤ (6 - j) * (((m : ℝ) + 6) * (m * ((m : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have hρhi : ρ ≤ ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) - t0 := by
      refine le_trans hρ1 ?_
      have h1 : t0 ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have e : ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) - 1 / ((m : ℝ) + 1)
          = 5 / (((m : ℝ) + 6) * (m * ((m : ℝ) + 1))) := by field_simp; ring
      have h2 : 5 / (((m : ℝ) + 6) * (m * ((m : ℝ) + 4)))
          ≤ 5 / (((m : ℝ) + 6) * (m * ((m : ℝ) + 1))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity))
      linarith
    have hpin := pivot_inW (m := m) (j := j) hm0 hj1 (by omega)
    have hIn : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → InW m (t0 + σ * ρ) := by
      intro σ hσ
      rcases hσ with h | h <;> subst h <;> push_cast <;> constructor <;> linarith [hpin.1, hpin.2]
    -- `w` is good at both points
    have gw : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → Good (m + 6) ((w : ℝ) * (t0 + σ * ρ)) := by
      intro σ hσ
      obtain ⟨q, hq⟩ := djw
      have hz : (w : ℝ) * t0 = (q : ℤ) := by
        rw [ht0, hq]; push_cast; field_simp
      have hr : (w : ℝ) * ρ = 1 / ((m + 6 : ℕ) : ℝ) := by
        rw [hρ, cast6]; field_simp
      have e := good_edge (N := m + 6) (by omega) (q : ℤ)
      rw [mul_add, hz]
      have e2 : (w : ℝ) * (σ * ρ) = σ * (1 / ((m + 6 : ℕ) : ℝ)) := by rw [← hr]; ring
      rw [e2]
      rcases hσ with h | h <;> subst h
      · simp only [Int.cast_one, one_mul]; exact e.1
      · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
        exact e.2
    -- a spoiler of one side covers no pivot
    have spoil : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∃ s ∈ [s1, s2, s3, s4], ∃ cs : Option (Fin 6),
        (∀ i : Fin 6, cs ≠ some i → ¬ (m + (i.val + 1)) ∣ s) ∧
        cs = none ∧ (∃ c : ℤ, (s : ℤ) + σ = ((m : ℤ) + j) * c) ∧ (6 - j) * w < (m + j) * s ∧
        ((s = s1 ∧ c1 = cs) ∨ (s = s2 ∧ c2 = cs) ∨ (s = s3 ∧ c3 = cs) ∨
          (s = s4 ∧ c4 = cs)) := by
      intro σ hσ
      have : ∃ s ∈ [s1, s2, s3, s4],
          ¬ Good (m + 6) ((s : ℝ) * (t0 + σ * ρ)) := by
        by_contra hc
        push Not at hc
        refine hno ⟨_, hIn σ hσ, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hc x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact gw σ hσ
      obtain ⟨s, hs, hbad⟩ := this
      obtain ⟨cs, ns, ys, hwhich⟩ : ∃ cs : Option (Fin 6),
          (∀ i : Fin 6, cs ≠ some i → ¬ (m + (i.val + 1)) ∣ s) ∧
          (∀ a : Fin 6, cs = some a → (m + (a.val + 1)) ∣ s) ∧
          ((s = s1 ∧ c1 = cs) ∨ (s = s2 ∧ c2 = cs) ∨ (s = s3 ∧ c3 = cs) ∨
            (s = s4 ∧ c4 = cs)) := by
        have hs' := hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl
        · exact ⟨c1, n1, y1, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨c2, n2, y2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨c3, n3, y3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨c4, n4, y4, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      have hsS := hS s hs
      have hnd : ¬ (m + j) ∣ s := by
        refine ns j0 (fun e => ?_)
        rcases hwhich with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        exacts [Pj0.1 (h.trans e), Pj0.2.1 (h.trans e), Pj0.2.2.1 (h.trans e),
          Pj0.2.2.2 (h.trans e)]
      have sp := side_spoil (by omega) hj1 hj5 hsS.1 hsS.2 hwT hnd σ hσ hbad
      refine ⟨s, hs, cs, ns, ?_, sp.1, sp.2, hwhich⟩
      cases hcs : cs with
      | none => rfl
      | some a =>
        exfalso
        have haU : ¬ P a := by
          intro h
          rcases hwhich with ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩ | ⟨_, g⟩
          exacts [h.1 (g.trans hcs), h.2.1 (g.trans hcs), h.2.2.1 (g.trans hcs),
            h.2.2.2 (g.trans hcs)]
        have ha6 := a.isLt
        have haj : a.val + 1 ≠ j := by
          intro e
          have : a = j0 := Fin.ext (by omega)
          exact haU (this ▸ Pj0)
        obtain ⟨c, hc⟩ := sp.1
        obtain ⟨hsa, hale⟩ := cover_unit5 hm hj1 hj5 (a := a.val + 1) (by omega) (by omega)
          haj hsS.1 hsS.2 (ys a hcs) σ c hσ hc
        have hjpa : jp ≠ a := fun e => haU (e ▸ Pjp)
        have hjpa' : jp.val ≠ a.val := fun e => hjpa (Fin.ext e)
        have hlt : a.val + 1 < jp.val + 1 := by omega
        -- `lcm (m+j) (m+jp)` divides `w`
        have pl := pair_lcm (a := m + j) (b := m + (jp.val + 1)) (by omega) hw djw dpw
        have h1 : (m + (jp.val + 1) - (m + j)) * w ≤ (6 - j) * w :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 := lt_of_le_of_lt (le_trans pl h1) sp.2
        rw [hsa] at h2
        have h3 : m + (jp.val + 1) < m + (a.val + 1) := Nat.lt_of_mul_lt_mul_left h2
        omega
    obtain ⟨u, _, cu, nu, eu, ⟨c, hcu⟩, fu, wu⟩ := spoil 1 (Or.inl rfl)
    obtain ⟨v, _, cv, nv, ev, ⟨c', hcv⟩, _, wv⟩ := spoil (-1) (Or.inr rfl)
    have huv : u ≠ v := by
      intro e
      rw [e] at hcu
      have h2 : ((m : ℤ) + j) * (c - c') = 2 := by linear_combination -hcu + hcv
      have hbig : (104 : ℤ) ≤ (m : ℤ) + j := by
        have : (104 : ℤ) ≤ m := by exact_mod_cast hm
        omega
      rcases lt_trichotomy (c - c') 0 with h | h | h
      · have := mul_le_mul_of_nonneg_left (show c - c' ≤ -1 by omega)
          (show (0:ℤ) ≤ (m : ℤ) + j by omega)
        omega
      · rw [h, mul_zero] at h2; omega
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ c - c' by omega)
          (show (0:ℤ) ≤ (m : ℤ) + j by omega)
        omega
    -- two free speeds leave at most two covering speeds
    have four : ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧ ∀ x ∈ [a, b, c, d], P x := by
      have mk : ∀ d1 d2 : Option (Fin 6),
          (∀ x : Fin 6, d1 ≠ some x → d2 ≠ some x → P x) → d1 ≠ some j0 → d2 ≠ some j0 →
          ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧ ∀ x ∈ [a, b, c, d], P x := by
        intro d1 d2 h a1 a2
        obtain ⟨a, b, c, d, x, y, z, hx⟩ := four_free d1 d2 j0 a1 a2
        exact ⟨a, b, c, d, x, y, z, fun t ht => h t (hx t ht).1 (hx t ht).2⟩
      have nn : ∀ x : Fin 6, (none : Option (Fin 6)) ≠ some x := fun x => by simp
      subst eu
      subst ev
      rcases wu with ⟨u1, g⟩ | ⟨u1, g⟩ | ⟨u1, g⟩ | ⟨u1, g⟩ <;>
        rcases wv with ⟨v1, g'⟩ | ⟨v1, g'⟩ | ⟨v1, g'⟩ | ⟨v1, g'⟩ <;>
        first
          | exact absurd (u1.trans v1.symm) huv
          | (refine mk c1 c2 (fun x a b => ⟨a, b, ?_, ?_⟩) Pj0.1 Pj0.2.1 <;>
              simp only [g, g'] <;> exact nn x)
          | (refine mk c1 c3 (fun x a b => ⟨a, ?_, b, ?_⟩) Pj0.1 Pj0.2.2.1 <;>
              simp only [g, g'] <;> exact nn x)
          | (refine mk c1 c4 (fun x a b => ⟨a, ?_, ?_, b⟩) Pj0.1 Pj0.2.2.2 <;>
              simp only [g, g'] <;> exact nn x)
          | (refine mk c2 c3 (fun x a b => ⟨?_, a, b, ?_⟩) Pj0.2.1 Pj0.2.2.1 <;>
              simp only [g, g'] <;> exact nn x)
          | (refine mk c2 c4 (fun x a b => ⟨?_, a, ?_, b⟩) Pj0.2.1 Pj0.2.2.2 <;>
              simp only [g, g'] <;> exact nn x)
          | (refine mk c3 c4 (fun x a b => ⟨?_, ?_, a, b⟩) Pj0.2.2.1 Pj0.2.2.2 <;>
              simp only [g, g'] <;> exact nn x)
    obtain ⟨a', b', c'', d', x1, x2, x3, hx⟩ := four
    -- put `j0` in front: the smallest of the four may be taken to be `j0`
    have le0 : j0 ≤ a' := U.min'_le a'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx a' (by simp)⟩)
    have tri : ∃ k l : Fin 6, j0 < k ∧ k < l ∧ P k ∧ P l ∧
        (k.val - j0.val) * ((l.val - j0.val) * (l.val - k.val)) ≤ 5 * (5 - j0.val) := by
      have key : ∀ b c d : Fin 6, j0 < b → b < c → c < d → P b → P c → P d →
          ∃ k l : Fin 6, j0 < k ∧ k < l ∧ P k ∧ P l ∧
            (k.val - j0.val) * ((l.val - j0.val) * (l.val - k.val)) ≤ 5 * (5 - j0.val) := by
        intro b c d h1 h2 h3 pb pc pd
        rcases skelG j0 b c d h1 h2 h3 with g | g | g
        · exact ⟨b, c, h1, h2, pb, pc, g⟩
        · exact ⟨b, d, h1, lt_trans h2 h3, pb, pd, g⟩
        · exact ⟨c, d, lt_trans h1 h2, h3, pc, pd, g⟩
      rcases eq_or_lt_of_le le0 with h | h
      · exact key b' c'' d' (h ▸ x1) x2 x3 (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))
      · exact key a' b' c'' h x1 x2 (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))
    obtain ⟨k, l, k1, k2, Pk, Pl, hG⟩ := tri
    have hk1 : j0.val < k.val := k1
    have hk2 : k.val < l.val := k2
    have hl6 := l.isLt
    have hsu : 5 * u ≤ m * (m + 4) := by
      rcases wu with ⟨u1, _⟩ | ⟨u1, _⟩ | ⟨u1, _⟩ | ⟨u1, _⟩ <;> rw [u1] <;>
        exact (hS _ (by simp)).2
    refine no_spoil5 (m := m) (j := j) (k := k.val + 1) (l := l.val + 1) (s := u) (w := w)
      hj1 (by omega) (by omega) (by omega) hw hsu ?_ djw
      (hU k Pk.1 Pk.2.1 Pk.2.2.1 Pk.2.2.2) (hU l Pl.1 Pl.2.1 Pl.2.2.1 Pl.2.2.2) fu
    have e1 : k.val + 1 - j = k.val - j0.val := by omega
    have e2 : l.val + 1 - j = l.val - j0.val := by omega
    have e3 : l.val + 1 - (k.val + 1) = l.val - k.val := by omega
    have e4 : 6 - j = 5 - j0.val := by omega
    rw [e1, e2, e3, e4]; exact hG

end LRSpectrumFull.J56
