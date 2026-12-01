/- J(6), three big speeds, `m ≥ 66`: the simple speeds are forced to be `m+2, m+4, m+6`.
Also the two facts used by every hand case: speeds in `(m+7, 2m)` are harmless, and
big speeds cannot cover a long enough closed interval. -/
import LRSpectrumFull.J6.Hand6A

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

/-- Speeds in `(m+7, 2m)` are good on the whole window. -/
theorem harmless6 {m s : ℕ} (hm : 0 < m) (h1 : m + 8 ≤ s) (h2 : s + 1 ≤ 2 * m) {t : ℝ}
    (ht : InW m t) : Good (m + 7) ((s : ℝ) * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have a : (m : ℝ) + 8 ≤ s := by exact_mod_cast h1
  have b : (s : ℝ) + 1 ≤ 2 * m := by exact_mod_cast h2
  obtain ⟨t1, t2⟩ := ht
  have ht0 : 0 ≤ t := le_trans (by positivity) t1
  refine ⟨1, ?_, ?_⟩
  · rw [cast7, Int.cast_one]
    have e : ((m : ℝ) + 8) * (1 / ((m : ℝ) + 7)) = 1 + 1 / ((m : ℝ) + 7) := by
      field_simp; ring
    rw [← e]
    exact mul_le_mul a t1 (by positivity) (Nat.cast_nonneg _)
  · rw [cast7, Int.cast_one]
    have h : (s : ℝ) * t ≤ (2 * m - 1) * (((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7))) :=
      mul_le_mul (by linarith) t2 ht0 (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])
    have e : (1 : ℝ) + 1 - 1 / ((m : ℝ) + 7)
        - (2 * m - 1) * (((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)))
        = (2 * (m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by field_simp; ring
    have : 0 ≤ (2 * (m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by positivity
    linarith

theorem bnd_big {m w : ℕ} (hm : 0 < m) (hw : m * (m + 5) < 6 * w) (l : ℝ) :
    BndS (m + 7) w l ≤ 2 * l / ((m : ℝ) + 7) + 12 / (((m : ℝ) + 7) ^ 2 * m) := by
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
      = 12 / (((m : ℝ) + 7) ^ 2 * m) := by field_simp
  have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 12 * ((m : ℝ) + 5) by positivity)
    (show (0:ℝ) < ((m : ℝ) + 7) ^ 2 * (m * ((m : ℝ) + 5)) by positivity)
    (mul_le_mul_of_nonneg_left hwr (sq_nonneg ((m : ℝ) + 7)))
  rw [e]
  rw [e2] at h
  linarith

/-- A closed interval of the window on which the speeds `S` are good, and which is long
compared with the big speeds `C`, gives a witness. -/
theorem long_wit {m : ℕ} (hm : 0 < m) (S C : List ℕ)
    (hC : ∀ w ∈ C, m * (m + 5) < 6 * w) (a l : ℝ) (hl : 0 ≤ l)
    (hI : ∀ t ∈ Icc a (a + l), InW m t) (hS : ∀ t ∈ Icc a (a + l), ∀ s ∈ S, Good (m + 7) (s * t))
    (hlong : (C.length : ℝ) * 12
      < l * ((m : ℝ) + 7 - 2 * C.length) * ((m : ℝ) + 7) * m) :
    Wit6 m (S ++ C) := by
  by_contra hno
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hCpos : ∀ w ∈ C, 0 < w := by
    intro w hw; have := hC w hw; omega
  have cov := le_sum_of_coveredS (N := m + 7) (by omega) a l hl C hCpos (by
    intro t ht
    by_contra hc
    push Not at hc
    refine hno ⟨t, hI t ht, fun w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact hS t ht w hw
    · exact hc w hw)
  have h := List.sum_le_card_nsmul (C.map (fun w => BndS (m + 7) w l))
    (2 * l / ((m : ℝ) + 7) + 12 / (((m : ℝ) + 7) ^ 2 * m)) (by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact bnd_big hm (hC x hx) l)
  rw [List.length_map, nsmul_eq_mul] at h
  have h2 := le_trans cov h
  have e : l - (C.length : ℝ) * (2 * l / ((m : ℝ) + 7) + 12 / (((m : ℝ) + 7) ^ 2 * m))
      = (l * ((m : ℝ) + 7 - 2 * C.length) * ((m : ℝ) + 7) * m - (C.length : ℝ) * 12)
        / (((m : ℝ) + 7) ^ 2 * m) := by field_simp; ring
  have : 0 < (l * ((m : ℝ) + 7 - 2 * C.length) * ((m : ℝ) + 7) * m - (C.length : ℝ) * 12)
        / (((m : ℝ) + 7) ^ 2 * m) := div_pos (by linarith) (by positivity)
  linarith

/-- A multiplier-one speed `m+i` is good on the segment between two other adjacent pivots. -/
theorem seg_good {m i j : ℕ} (hm6 : 6 ≤ m) (hi : 1 ≤ i) (hi7 : i ≤ 7) (hj : 1 ≤ j) (hj6 : j ≤ 6)
    (h1 : i ≠ j) (h2 : i ≠ j + 1) {t : ℝ} (t1 : 1 / ((m : ℝ) + j + 1) ≤ t)
    (t2 : t ≤ 1 / ((m : ℝ) + j)) : Good (m + 7) (((m + i : ℕ) : ℝ) * t) := by
  have hm : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hir : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi7r : (i : ℝ) ≤ 7 := by exact_mod_cast hi7
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have ht0 : 0 ≤ t := le_trans (by positivity) t1
  have ec : ((m + i : ℕ) : ℝ) = (m : ℝ) + i := by push_cast; ring
  rw [ec]
  have lo : ((m : ℝ) + i) * (1 / ((m : ℝ) + j + 1)) ≤ ((m : ℝ) + i) * t :=
    mul_le_mul_of_nonneg_left t1 (by positivity)
  have hi' : ((m : ℝ) + i) * t ≤ ((m : ℝ) + i) * (1 / ((m : ℝ) + j)) :=
    mul_le_mul_of_nonneg_left t2 (by positivity)
  rcases lt_or_gt_of_ne h1 with c | c
  · have cr : (i : ℝ) + 1 ≤ j := by exact_mod_cast c
    refine ⟨0, ?_, ?_⟩
    · rw [cast7, Int.cast_zero, zero_add]
      refine le_trans ?_ lo
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [cast7, Int.cast_zero, zero_add]
      refine le_trans hi' ?_
      have e : 1 - 1 / ((m : ℝ) + 7) = ((m : ℝ) + 6) / ((m : ℝ) + 7) := by field_simp; ring
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hmr.le (sub_nonneg.2 cr)]
  · have c2 : j + 2 ≤ i := by omega
    have cr : (j : ℝ) + 2 ≤ i := by exact_mod_cast c2
    refine ⟨1, ?_, ?_⟩
    · rw [cast7, Int.cast_one]
      refine le_trans ?_ lo
      have e : 1 + 1 / ((m : ℝ) + 7) = ((m : ℝ) + 8) / ((m : ℝ) + 7) := by field_simp; ring
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hmr.le (sub_nonneg.2 cr)]
    · rw [cast7, Int.cast_one]
      refine le_trans hi' ?_
      have e : (1 : ℝ) + 1 - 1 / ((m : ℝ) + 7) = (2 * (m : ℝ) + 13) / ((m : ℝ) + 7) := by
        field_simp; ring
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm6r : (6 : ℝ) ≤ m := by exact_mod_cast hm6
      nlinarith [mul_nonneg (sub_nonneg.2 hi7r) (show (0:ℝ) ≤ (m:ℝ) + 7 by positivity),
        mul_nonneg (sub_nonneg.2 hjr) (show (0:ℝ) ≤ 2 * (m:ℝ) + 13 by positivity),
        mul_nonneg hmr.le (sub_nonneg.2 hm6r)]

/-- With three big speeds the three simple speeds leave no two adjacent pivots free. -/
theorem no_adjacent {m j : ℕ} (hm : 66 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6) (S C : List ℕ)
    (hC3 : C.length = 3) (hC : ∀ w ∈ C, m * (m + 5) < 6 * w)
    (hS : ∀ s ∈ S, ∃ i, 1 ≤ i ∧ i ≤ 7 ∧ i ≠ j ∧ i ≠ j + 1 ∧ s = m + i) : Wit6 m (S ++ C) := by
  have hm0 : 0 < m := by omega
  have hmr : (66 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  set a : ℝ := 1 / ((m : ℝ) + j + 1) with ha
  set l : ℝ := 1 / (((m : ℝ) + j) * ((m : ℝ) + j + 1)) with hl
  have hal : a + l = 1 / ((m : ℝ) + j) := by rw [ha, hl]; field_simp
  have hl0 : 0 ≤ l := by positivity
  refine long_wit hm0 S C hC a l hl0 ?_ ?_ ?_
  · intro t ht
    have p1 := pivot_inW (m := m) (j := j + 1) hm0 (by omega) (by omega)
    have p2 := pivot_inW (m := m) (j := j) hm0 hj (by omega)
    have e : (m : ℝ) + ((j + 1 : ℕ) : ℝ) = (m : ℝ) + j + 1 := by push_cast; ring
    rw [e] at p1
    exact ⟨le_trans p1.1 ht.1, le_trans (hal ▸ ht.2) p2.2⟩
  · intro t ht s hs
    obtain ⟨i, i1, i7, n1, n2, rfl⟩ := hS s hs
    exact seg_good (by omega) i1 i7 hj hj6 n1 n2 ht.1 (hal ▸ ht.2)
  · rw [hC3, hl]
    have e : 1 / (((m : ℝ) + j) * ((m : ℝ) + j + 1)) * ((m : ℝ) + 7 - 2 * ((3 : ℕ) : ℝ))
          * ((m : ℝ) + 7) * m
        = (((m : ℝ) + 1) * ((m : ℝ) + 7) * m) / (((m : ℝ) + j) * ((m : ℝ) + j + 1)) := by
      push_cast; field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]
    push_cast
    have h1 : ((m : ℝ) + j) * ((m : ℝ) + j + 1) ≤ ((m : ℝ) + 6) * ((m : ℝ) + 7) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 36 * ((m : ℝ) + 6) < ((m : ℝ) + 1) * m := by nlinarith
    have h3 := mul_lt_mul_of_pos_right h2 (show (0:ℝ) < (m : ℝ) + 7 by positivity)
    linarith

theorem free_pattern : ∀ u : Finset (Fin 7), u.card = 3 →
    (∀ j : Fin 6, j.castSucc ∈ u ∨ j.succ ∈ u) → u = {1, 3, 5} := by decide +kernel

/-- **Three big speeds**: without a witness the simple speeds are exactly `m+2, m+4, m+6`. -/
theorem three_big_S3 {m : ℕ} (hm : 66 ≤ m) (S C : List ℕ) (hS3 : S.length = 3)
    (hC3 : C.length = 3) (hS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5))
    (hC : ∀ w ∈ C, m * (m + 5) < 6 * w) (hno : ¬ Wit6 m (S ++ C)) :
    ∀ s, s ∈ S ↔ s = m + 2 ∨ s = m + 4 ∨ s = m + 6 := by
  have hm0 : 0 < m := by omega
  have short := three_big_short hm S C hS3 hC3 hS hC hno
  set A := (S.filter (fun s => decide (s ≤ m + 7))).toFinset with hA
  have memA : ∀ s, s ∈ A ↔ s ∈ S ∧ s ≤ m + 7 := by
    intro s; rw [hA, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have noA : ¬ Wit6 m (A.toList ++ C) := by
    rintro ⟨t, ht, hg⟩
    refine hno ⟨t, ht, fun w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · by_cases h : w ≤ m + 7
      · exact hg w (List.mem_append_left _ (Finset.mem_toList.2 ((memA w).2 ⟨hw, h⟩)))
      · have := short w hw
        exact harmless6 hm0 (by omega) (by omega) ht
    · exact hg w (List.mem_append_right _ hw)
  have meas := measure6 hm0 A.toList C (fun s hs => by
    have := hS s ((memA s).1 (Finset.mem_toList.1 hs)).1
    exact ⟨by omega, this.2⟩) hC noA
  have sum := sum_ratio_le (m := m) A.toList (fun s hs =>
    (hS s ((memA s).1 (Finset.mem_toList.1 hs)).1).1)
  have Ale : A.card ≤ 3 := by
    rw [hA]
    exact le_trans (List.toFinset_card_le _) (le_trans (List.length_filter_le _ _) hS3.le)
  have A3 : A.card = 3 := by
    by_contra h
    have h2 : A.card ≤ 2 := by omega
    have h3 : (A.toList.length : ℝ) ≤ 2 := by
      rw [Finset.length_toList]; exact_mod_cast h2
    have hmr : (66 : ℝ) ≤ m := by exact_mod_cast hm
    have frac : 24 * (C.length : ℝ) / ((m : ℝ) + 7) < 2 := by
      rw [hC3, div_lt_iff₀ (by positivity)]; push_cast; linarith
    linarith
  set u : Finset (Fin 7) := Finset.univ.filter (fun i => m + (i.val + 1) ∈ A) with hu
  have memu : ∀ i, i ∈ u ↔ m + (i.val + 1) ∈ A := by intro i; simp [hu]
  have img : u.image (fun i : Fin 7 => m + (i.val + 1)) = A := by
    apply Finset.Subset.antisymm
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
      exact (memu i).1 hi
    · intro s hs
      have a := (memA s).1 hs
      have b := hS s a.1
      refine Finset.mem_image.2 ⟨⟨s - m - 1, by omega⟩, (memu _).2 ?_, ?_⟩
      · have e : m + (s - m - 1 + 1) = s := by omega
        simp only [e]; exact hs
      · show m + (s - m - 1 + 1) = s
        omega
  have uc : u.card = 3 := by
    rw [← A3, ← img, Finset.card_image_of_injective]
    intro a b h
    exact Fin.ext (by simp only at h; omega)
  have hu' : u = {1, 3, 5} := by
    refine free_pattern u uc (fun j => ?_)
    by_contra h
    rw [not_or] at h
    have j6 := j.isLt
    refine noA (no_adjacent (j := j.val + 1) hm (by omega) (by omega) A.toList C hC3 hC ?_)
    intro s hs
    have hsA := Finset.mem_toList.1 hs
    have hsA' := hsA
    rw [← img] at hsA'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hsA'
    have i7 := i.isLt
    refine ⟨i.val + 1, by omega, by omega, ?_, ?_, rfl⟩
    · intro e
      have : i = j.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
      exact h.1 (this ▸ hi)
    · intro e
      have : i = j.succ := Fin.ext (by rw [Fin.val_succ]; omega)
      exact h.2 (this ▸ hi)
  have Aeq : A = {m + 2, m + 4, m + 6} := by
    rw [← img, hu']
    simp [Finset.image_insert, Finset.image_singleton]
  have sub : A ⊆ S.toFinset := fun s hs => List.mem_toFinset.2 ((memA s).1 hs).1
  have SA : A = S.toFinset := Finset.eq_of_subset_of_card_le sub
    (by rw [A3]; exact le_trans (List.toFinset_card_le S) hS3.le)
  intro s
  rw [← List.mem_toFinset, ← SA, Aeq]
  simp only [Finset.mem_insert, Finset.mem_singleton]

end LRSpectrumFull.J6
