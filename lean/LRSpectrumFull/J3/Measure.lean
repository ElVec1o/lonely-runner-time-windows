/- J(3): Lemmas 5 and 6, and the cases c = 3 (m ≥ 10) and c = 2 (m ≥ 26). -/
import LRSpectrumFull.J3.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace LRSpectrumFull.J3

open MeasureTheory Set

theorem near_of_not_good {N : ℕ} {x : ℝ} (h : ¬ Good N x) :
    ∃ z : ℤ, (z : ℝ) - 1 / N < x ∧ x < z + 1 / N := by
  have f1 := Int.floor_le x
  have f2 := Int.lt_floor_add_one x
  by_cases h1 : x < ⌊x⌋ + 1 / N
  · have : (0 : ℝ) ≤ 1 / N := by positivity
    refine ⟨⌊x⌋, ?_, h1⟩
    rcases eq_or_lt_of_le this with h0 | h0
    · rw [← h0] at h1; linarith
    · linarith
  · by_cases h2 : x ≤ ⌊x⌋ + 1 - 1 / N
    · exact absurd ⟨⌊x⌋, not_lt.1 h1, h2⟩ h
    · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
      · push_cast; linarith [not_le.1 h2]
      · have : (0 : ℝ) ≤ 1 / N := by positivity
        rcases eq_or_lt_of_le this with h0 | h0
        · rw [← h0] at h2; exact absurd (by linarith : x ≤ ⌊x⌋ + 1 - 0) h2
        · push_cast; linarith

/-- The Lemma 5 bound. -/
noncomputable def Bnd (N : ℕ) (l : ℝ) (w : ℕ) : ℝ :=
  2 * l / N + 2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * w)

theorem Bnd_nonneg {N w : ℕ} {l : ℝ} (hl : 0 ≤ l) : 0 ≤ Bnd N l w := by
  unfold Bnd; positivity

/-- **Lemma 5**: the bad set of `w` on `[a, a+l]` is covered by a set of measure `< Bnd`. -/
theorem lemma5 {N w : ℕ} (hN : 0 < N) (hw : 0 < w) (a l : ℝ) (hl : 0 ≤ l) :
    ∃ S : Set ℝ, ∃ c : ℝ, 0 ≤ c ∧ c < Bnd N l w ∧ volume S ≤ ENNReal.ofReal c ∧
      ∀ t ∈ Icc a (a + l), ¬ Good N (w * t) → t ∈ S := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set e : ℝ := 1 / N with he
  have he0 : 0 < e := by positivity
  set X : ℝ := w * a - e with hX
  set Y : ℝ := w * (a + l) + e with hY
  set F : Finset ℤ := Finset.Icc (⌊X⌋ + 1) (⌈Y⌉ - 1) with hF
  have hXY : X < Y := by
    have := mul_le_mul_of_nonneg_left (show a ≤ a + l by linarith) hwr.le
    rw [hX, hY]; linarith
  have hfl : ⌊X⌋ < ⌈Y⌉ := by
    have h : (⌊X⌋ : ℝ) < (⌈Y⌉ : ℝ) :=
      lt_of_le_of_lt (Int.floor_le X) (lt_of_lt_of_le hXY (Int.le_ceil Y))
    exact_mod_cast h
  have hcard : (F.card : ℝ) < w * l + 2 * e + 1 := by
    have h1 : (F.card : ℤ) = ⌈Y⌉ - ⌊X⌋ - 1 := by
      rw [hF, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have h2 : (F.card : ℝ) = (⌈Y⌉ : ℝ) - ⌊X⌋ - 1 := by exact_mod_cast h1
    have h3 := Int.ceil_lt_add_one Y
    have h4 := Int.sub_one_lt_floor X
    have h5 : Y - X = w * l + 2 * e := by rw [hX, hY]; ring
    rw [h2]; linarith
  refine ⟨⋃ z ∈ F, Ioo (((z : ℝ) - e) / w) (((z : ℝ) + e) / w),
    (F.card : ℝ) * (2 * e / w), by positivity, ?_, ?_, ?_⟩
  · have h1 : (F.card : ℝ) * (2 * e / w) < (w * l + 2 * e + 1) * (2 * e / w) :=
      mul_lt_mul_of_pos_right hcard (by positivity)
    have h2 : (w * l + 2 * e + 1) * (2 * e / w) = Bnd N l w := by
      rw [he]; unfold Bnd; field_simp; ring
    linarith
  · refine le_trans (measure_biUnion_finset_le F _) ?_
    have : ∀ z ∈ F, volume (Ioo (((z : ℝ) - e) / w) (((z : ℝ) + e) / w))
        = ENNReal.ofReal (2 * e / w) := by
      intro z _
      rw [Real.volume_Ioo]; congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro t ht hbad
    obtain ⟨z, z1, z2⟩ := near_of_not_good hbad
    rw [← he] at z1 z2
    have t1 : (w : ℝ) * a ≤ w * t := mul_le_mul_of_nonneg_left ht.1 hwr.le
    have t2 : (w : ℝ) * t ≤ w * (a + l) := mul_le_mul_of_nonneg_left ht.2 hwr.le
    have hz : z ∈ F := by
      rw [hF, Finset.mem_Icc]
      constructor
      · have : ⌊X⌋ < z := by
          rw [Int.floor_lt, hX]; linarith
        omega
      · have : z < ⌈Y⌉ := by
          rw [Int.lt_ceil, hY]; linarith
        omega
    refine mem_biUnion hz ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hwr, mul_comm]; linarith
    · rw [lt_div_iff₀ hwr, mul_comm]; linarith

theorem union_bad {N : ℕ} (hN : 0 < N) (a l : ℝ) (hl : 0 ≤ l) :
    ∀ ws : List ℕ, (∀ w ∈ ws, 0 < w) →
      ∃ S : Set ℝ, ∃ c : ℝ, 0 ≤ c ∧ c ≤ (ws.map (Bnd N l)).sum ∧
        (ws ≠ [] → c < (ws.map (Bnd N l)).sum) ∧ volume S ≤ ENNReal.ofReal c ∧
        ∀ t ∈ Icc a (a + l), (∃ w ∈ ws, ¬ Good N (w * t)) → t ∈ S := by
  intro ws
  induction ws with
  | nil =>
    intro _
    exact ⟨∅, 0, le_refl _, by simp, by simp, by simp, by simp⟩
  | cons v vs ih =>
    intro hpos
    obtain ⟨S, c, c0, c1, _, cv, cm⟩ := ih (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    obtain ⟨S', c', c0', c1', cv', cm'⟩ :=
      lemma5 hN (hpos v List.mem_cons_self) a l hl
    have hs : (List.map (Bnd N l) (v :: vs)).sum = Bnd N l v + (vs.map (Bnd N l)).sum := by
      simp
    refine ⟨S' ∪ S, c' + c, by linarith, by rw [hs]; linarith, fun _ => by rw [hs]; linarith,
      ?_, ?_⟩
    · rw [ENNReal.ofReal_add c0' c0]
      exact le_trans (measure_union_le _ _) (add_le_add cv' cv)
    · rintro t ht ⟨w, hw, hb⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inl (cm' t ht hb)
      · exact Or.inr (cm t ht ⟨w, hw, hb⟩)

/-- If every point of `[a, a+l]` is bad for one of the speeds then `l < Σ Bnd`. -/
theorem lt_sum_of_covered {N : ℕ} (hN : 0 < N) (a l : ℝ) (hl : 0 ≤ l) (ws : List ℕ)
    (hpos : ∀ w ∈ ws, 0 < w)
    (hcov : ∀ t ∈ Icc a (a + l), ∃ w ∈ ws, ¬ Good N (w * t)) :
    l < (ws.map (Bnd N l)).sum := by
  obtain ⟨S, c, c0, _, c2, cv, cm⟩ := union_bad hN a l hl ws hpos
  have hne : ws ≠ [] := by
    intro h
    obtain ⟨w, hw, _⟩ := hcov a ⟨le_refl _, by linarith⟩
    rw [h] at hw; exact List.not_mem_nil hw
  have hsub : Icc a (a + l) ⊆ S := fun t ht => cm t ht (hcov t ht)
  have h := le_trans (measure_mono (μ := volume) hsub) cv
  rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_le_ofReal_iff c0] at h
  exact lt_of_le_of_lt h (c2 hne)

/-- **Lemma 6** (connectedness): one speed with `N w l ≥ 2` leaves a good point. -/
theorem lemma6 {N w : ℕ} (hN : 2 ≤ N) (hw : 0 < w) (a l : ℝ) (hl : 0 ≤ l)
    (h : 2 ≤ (N : ℝ) * w * l) : ∃ t ∈ Icc a (a + l), Good N (w * t) := by
  by_cases hg : Good N (w * a)
  · exact ⟨a, ⟨le_refl _, by linarith⟩, hg⟩
  obtain ⟨z, z1, z2⟩ := near_of_not_good hg
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set e : ℝ := 1 / N with he
  have he2 : e ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNr
  have h2e : 2 * e ≤ w * l := by
    rw [he, mul_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨((z : ℝ) + e) / w, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hwr, mul_comm]; linarith
  · rw [div_le_iff₀ hwr]
    have : (a + l) * w = w * a + w * l := by ring
    linarith
  · have e1 : (w : ℝ) * (((z : ℝ) + e) / w) = z + e := by field_simp
    rw [e1]
    exact ⟨z, by rw [← he], by rw [← he]; linarith⟩

/-- Bound for `Bnd` when the speed exceeds `m(m+2)/3`. -/
theorem Bnd_big {m w : ℕ} (hm : 0 < m) (hw : m * (m + 2) < 3 * w) (l : ℝ) :
    Bnd (m + 4) l w ≤ 2 * l / ((m : ℝ) + 4)
      + 6 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hwr : (m : ℝ) * ((m : ℝ) + 2) ≤ 3 * w := by exact_mod_cast hw.le
  unfold Bnd
  rw [cast_N]
  have e : 2 * ((m : ℝ) + 4 + 2) / (((m : ℝ) + 4) ^ 2 * w)
      = 6 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (3 * w)) := by
    have : (0 : ℝ) < w := by
      have : (0 : ℝ) < m * ((m : ℝ) + 2) := by positivity
      linarith
    field_simp; ring
  rw [e]
  have h1 : (0 : ℝ) < m * ((m : ℝ) + 2) := by positivity
  have := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 6 * ((m : ℝ) + 6) by positivity)
    (show (0:ℝ) < ((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2)) by positivity)
    (mul_le_mul_of_nonneg_left hwr (sq_nonneg ((m : ℝ) + 4)))
  linarith

/-- **Case c = 3** (`m ≥ 10`): all three speeds exceed `m(m+2)/3`. -/
theorem caseThree {m a b c : ℕ} (hm : 10 ≤ m) (ha : m * (m + 2) < 3 * a)
    (hb : m * (m + 2) < 3 * b) (hc : m * (m + 2) < 3 * c) : Wit m a b c := by
  by_contra hno
  have hmr : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set lo : ℝ := 1 / ((m : ℝ) + 4) with hlo
  set L : ℝ := 3 / ((m : ℝ) * ((m : ℝ) + 4)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hhi : lo + L = ((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4)) := by
    rw [hlo, hL]; field_simp
  have hpos : ∀ w ∈ [a, b, c], 0 < w := by
    intro w hw
    have : ∀ x, m * (m + 2) < 3 * x → 0 < x := fun x hx => by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [this _ ha, this _ hb, this _ hc]
  have h := lt_sum_of_covered (N := m + 4) (by omega) lo L hL0 [a, b, c] hpos (by
    intro t ht
    have hI : InI m t := ⟨ht.1, hhi ▸ ht.2⟩
    by_contra hc'
    push Not at hc'
    exact hno ⟨t, hI, hc' a (by simp), hc' b (by simp), hc' c (by simp)⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have Ba := Bnd_big (by omega : 0 < m) ha L
  have Bb := Bnd_big (by omega : 0 < m) hb L
  have Bc := Bnd_big (by omega : 0 < m) hc L
  have key : 3 * (2 * L / ((m : ℝ) + 4)
      + 6 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2)))) ≤ L := by
    have e : L - 3 * (2 * L / ((m : ℝ) + 4)
        + 6 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))))
        = 3 * (((m : ℝ) - 10) * ((m : ℝ) + 4)) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))) := by
      rw [hL]; field_simp; ring
    have : 0 ≤ 3 * (((m : ℝ) - 10) * ((m : ℝ) + 4))
        / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
        (by positivity)
    linarith
  linarith

/-- One closed piece `[p, q]` against two big speeds. -/
theorem piece {m a b : ℕ} (hm : 0 < m) (ha : m * (m + 2) < 3 * a) (hb : m * (m + 2) < 3 * b)
    (p q : ℝ) (hno : ∀ t, p ≤ t → t ≤ q →
      ¬ (Good (m + 4) (a * t) ∧ Good (m + 4) (b * t))) :
    (q - p) * m / ((m : ℝ) + 4)
      ≤ 12 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : 0 ≤ 12 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))) := by
    positivity
  rcases lt_or_ge q p with h | hpq
  · refine le_trans ?_ hC
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hmr.le) (by positivity)
  have hpos : ∀ w ∈ [a, b], 0 < w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  have h := lt_sum_of_covered (N := m + 4) (by omega) p (q - p) (by linarith) [a, b] hpos (by
    intro t ht
    have := hno t ht.1 (by have := ht.2; linarith)
    by_contra hc'
    push Not at hc'
    exact this ⟨hc' a (by simp), hc' b (by simp)⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have Ba := Bnd_big hm ha (q - p)
  have Bb := Bnd_big hm hb (q - p)
  have e : (q - p) * m / ((m : ℝ) + 4)
      = (q - p) - 2 * (2 * (q - p) / ((m : ℝ) + 4)) := by field_simp; ring
  have e2 : 12 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2)))
      = 2 * (6 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2)))) := by ring
  rw [e, e2]; linarith

/-- **Case c = 2** (`m ≥ 26`): one simple speed `s ≥ m+1`, two big speeds. -/
theorem caseTwo {m s a b : ℕ} (hm : 26 ≤ m) (hs : m + 1 ≤ s) (hsT : 3 * s ≤ m * (m + 2))
    (ha : m * (m + 2) < 3 * a) (hb : m * (m + 2) < 3 * b) : Wit m s a b := by
  by_contra hno
  have hmr : (26 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsr : (m : ℝ) + 1 ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  obtain ⟨z, hz⟩ := lemma4 (by omega : 0 < m) hsT
  set lo : ℝ := 1 / ((m : ℝ) + 4) with hlo
  set hi : ℝ := ((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4)) with hhi
  set u : ℝ := ((z : ℝ) - lo) / s with hu
  set v : ℝ := ((z : ℝ) + lo) / s with hv
  have P : ∀ t, lo ≤ t → t ≤ hi → (t ≤ u ∨ v ≤ t) →
      ¬ (Good (m + 4) (a * t) ∧ Good (m + 4) (b * t)) := by
    intro t h1 h2 h3 hg
    have hI : InI m t := ⟨h1, h2⟩
    refine hno ⟨t, hI, hz t hI ?_, hg.1, hg.2⟩
    rcases h3 with h | h
    · left; rw [hu, le_div_iff₀ hs0, mul_comm] at h; exact h
    · right; rw [hv, div_le_iff₀ hs0, mul_comm] at h; exact h
  have q1 := piece (by omega : 0 < m) ha hb lo (min hi u) (fun t h1 h2 =>
    P t h1 (le_trans h2 (min_le_left _ _)) (Or.inl (le_trans h2 (min_le_right _ _))))
  have q2 := piece (by omega : 0 < m) ha hb (max lo v) hi (fun t h1 h2 =>
    P t (le_trans (le_max_left _ _) h1) h2 (Or.inr (le_trans (le_max_right _ _) h1)))
  set C : ℝ := 12 * ((m : ℝ) + 6) / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2))) with hC
  set κ : ℝ := (m : ℝ) / ((m : ℝ) + 4) with hκ
  have hκ0 : 0 < κ := by positivity
  have hC0 : 0 ≤ C := by positivity
  have r1 : (min hi u - lo) * κ ≤ C := by rw [hκ, ← mul_div_assoc]; exact q1
  have r2 : (hi - max lo v) * κ ≤ C := by rw [hκ, ← mul_div_assoc]; exact q2
  set L' : ℝ := ((m : ℝ) + 3) / (m * ((m : ℝ) + 4) * ((m : ℝ) + 1)) with hL'
  have key : 2 * C < L' * κ := by
    have e : L' * κ - 2 * C
        = (m * ((m : ℝ) + 2) * ((m : ℝ) + 3) - 24 * ((m : ℝ) + 1) * ((m : ℝ) + 6))
          / (((m : ℝ) + 4) ^ 2 * (m * ((m : ℝ) + 2)) * ((m : ℝ) + 1)) := by
      rw [hL', hκ, hC]; field_simp; ring
    have hnum : 0 < m * ((m : ℝ) + 2) * ((m : ℝ) + 3) - 24 * ((m : ℝ) + 1) * ((m : ℝ) + 6) := by
      have h1 : 0 ≤ ((m : ℝ) - 26) := by linarith
      nlinarith [mul_nonneg h1 hm0.le, mul_nonneg (mul_nonneg h1 hm0.le) hm0.le]
    have : 0 < L' * κ - 2 * C := by
      rw [e]; exact div_pos hnum (by positivity)
    linarith
  have hgap : v - u ≤ hi - lo - L' := by
    have e1 : v - u = 2 * lo / s := by rw [hu, hv]; ring
    have e2 : hi - lo - L' = 2 * lo / ((m : ℝ) + 1) := by
      rw [hlo, hhi, hL']; field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hsr
  have huv : u ≤ v := by
    rw [hu, hv]
    have : 0 ≤ lo := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  have hL'0 : 0 ≤ L' := by positivity
  have hlh : L' ≤ hi - lo := by
    have : 0 ≤ v - u := by linarith
    linarith
  -- the two pieces together are long
  have big : (min hi u - lo) * κ ≤ C → (hi - max lo v) * κ ≤ C → False := by
    intro r1 r2
    have side : ∀ x : ℝ, x * κ ≤ C → L' ≤ x → False := by
      intro x hx hxl
      have := mul_le_mul_of_nonneg_right hxl hκ0.le
      linarith
    rcases le_total hi u with h1 | h1
    · rw [min_eq_left h1] at r1
      exact side _ r1 hlh
    rcases le_total v lo with h2 | h2
    · rw [max_eq_left h2] at r2
      exact side _ r2 hlh
    rw [min_eq_right h1] at r1
    rw [max_eq_right h2] at r2
    have hsum : L' ≤ (u - lo) + (hi - v) := by linarith
    have := mul_le_mul_of_nonneg_right hsum hκ0.le
    rw [add_mul] at this
    linarith
  exact big r1 r2

end LRSpectrumFull.J3
