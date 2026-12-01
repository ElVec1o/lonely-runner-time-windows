/- Lemma W3 (PROOF6 v2, Section 5): three big speeds cannot cover the two full holes at the
pivots `1/(m+3)` and `1/(m+1)`. The first step is a corollary of the two-speed witness lemma. -/
import LRSpectrumFull.J6.Three6A

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

/-- Half widths of the full hole `a` at the pivot `1/q`, with `N = n`. -/
noncomputable def hdm (n q a : ℝ) : ℝ := a / (n * q * (q + 1))
noncomputable def hdp (n q a : ℝ) : ℝ := a / (n * q * (q - 1))

/-- `t` lies in the full hole `a` at the pivot `1/q`. -/
def Hole (n q a t : ℝ) : Prop := 1 / q - hdm n q a ≤ t ∧ t ≤ 1 / q + hdp n q a

theorem hlam {n q a : ℝ} (hn : 0 < n) (hq : 1 < q) :
    hdm n q a + hdp n q a = 2 * a / (n * (q ^ 2 - 1)) := by
  unfold hdm hdp
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q + 1 ≠ 0 := by linarith
  have h3 : q ≠ 0 := by linarith
  have h4 : q ^ 2 - 1 ≠ 0 := by
    have : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp; ring

/-- A bad point of a small speed determines its single bad zone on an interval. -/
theorem small_zone {N w : ℕ} (hN : 0 < N) {lo hi : ℝ}
    (hs : (w : ℝ) * (hi - lo) + 2 / N < 1) {z : ℤ} {t1 : ℝ} (m1 : t1 ∈ Icc lo hi)
    (b1 : |(w : ℝ) * t1 - z| < 1 / N) {t : ℝ} (mt : t ∈ Icc lo hi)
    (bt : ¬ Good N (w * t)) : |(w : ℝ) * t - z| < 1 / N := by
  obtain ⟨z', a, b⟩ := near_of_not_good bt
  have b' : |(w : ℝ) * t - z'| < 1 / N := abs_lt.2 ⟨by linarith, by linarith⟩
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have d : |(w : ℝ) * t - w * t1| ≤ w * (hi - lo) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hw
    · linarith [m1.2, mt.1]
    · linarith [m1.1, mt.2]
  have e2 : (2 : ℝ) / N = 1 / N + 1 / N := by ring
  have k : |((z' : ℝ) - z)| < 1 := by
    have x1 := abs_lt.1 b1
    have x2 := abs_lt.1 b'
    have x3 := abs_le.1 d
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have : z' = z := by
    have k' : |z' - z| < 1 := by exact_mod_cast k
    have := Int.abs_lt_one_iff.1 k'
    omega
  rwa [this] at b'

theorem bad_abs {N : ℕ} {x : ℝ} (h : ¬ Good N x) : ∃ z : ℤ, |x - z| < 1 / N := by
  obtain ⟨z, a, b⟩ := near_of_not_good h
  exact ⟨z, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- The representative of a bad zone `z` of `w` at the pivot `1/q`: `R = w - z q`. -/
theorem rep_bound {n q a : ℝ} (hn : 0 < n) (hq : 1 < q) (hqn : q < n) (ha : 0 ≤ a)
    {w t z : ℝ} (hw : 0 ≤ w) (ht : Hole n q a t) (hb : |w * t - z| < 1 / n) :
    |w - z * q| < 1 + a * w / (n * (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have dm_le : hdm n q a ≤ hdp n q a := by
    unfold hdm hdp
    exact div_le_div_of_nonneg_left ha (mul_pos (mul_pos hn hq0) hq1)
      (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hn hq0).le)
  have d : |1 / q - t| ≤ hdp n q a :=
    abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e : w - z * q = q * ((w * t - z) + w * (1 / q - t)) := by field_simp; ring
  have h1 : |(w * t - z) + w * (1 / q - t)| < 1 / n + w * hdp n q a := by
    refine lt_of_le_of_lt (abs_add_le _ _) (add_lt_add_of_lt_of_le hb ?_)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left d hw
  rw [e, abs_mul, abs_of_pos hq0]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hq0) ?_
  have e2 : q * (1 / n + w * hdp n q a) = q / n + a * w / (n * (q - 1)) := by
    unfold hdp; field_simp
  rw [e2]
  have : q / n ≤ 1 := by rw [div_le_one hn]; exact hqn.le
  linarith

/-- A non-centred zone lies on one side of the pivot. -/
theorem rep_side {n q w t : ℝ} {z R : ℝ} (hn : 0 < n) (hq : 0 < q) (hqn : q ≤ n)
    (hw : 0 < w) (hR : R = w - z * q) (hb : |w * t - z| < 1 / n) :
    (1 ≤ R → t < 1 / q) ∧ (R ≤ -1 → 1 / q < t) := by
  have hb' := abs_lt.1 hb
  have e : w * (1 / q) - z = R / q := by rw [hR]; field_simp
  have h1 : 1 / n ≤ 1 / q := one_div_le_one_div_of_le hq hqn
  constructor
  · intro h
    have h2 : 1 / q ≤ R / q := div_le_div_of_nonneg_right h hq.le
    have : w * t < w * (1 / q) := by linarith [hb'.2]
    exact lt_of_mul_lt_mul_left this hw.le
  · intro h
    have h2 : R / q ≤ -1 / q := div_le_div_of_nonneg_right h hq.le
    have e3 : (-1 : ℝ) / q = -(1 / q) := by ring
    have : w * (1 / q) < w * t := by linarith [hb'.1]
    exact lt_of_mul_lt_mul_left this hw.le

/-- A centred speed whose radius is at most `r` is good at some point between the pivot and
any point at distance at least `r`; for a small speed this gives goodness far from the pivot. -/
theorem centred_far {N w : ℕ} (hN : 2 ≤ N) (hw : 0 < w) {lo hi t0 r : ℝ} {k : ℤ}
    (hk : (w : ℝ) * t0 = k) (h0 : t0 ∈ Icc lo hi)
    (hs : (w : ℝ) * (hi - lo) + 2 / N < 1) (hr : 1 / ((N : ℝ) * w) ≤ r)
    {t : ℝ} (mt : t ∈ Icc lo hi) (far : r ≤ |t - t0|) : Good N (w * t) := by
  by_contra hb
  have hNr : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have b0 : |(w : ℝ) * t0 - k| < 1 / N := by
    rw [hk, sub_self, abs_zero]; positivity
  have z := small_zone (by omega) hs h0 b0 mt hb
  rw [← hk, ← mul_sub, abs_mul, abs_of_pos hwr] at z
  have : (w : ℝ) * (1 / ((N : ℝ) * w)) = 1 / N := by field_simp
  have := mul_le_mul_of_nonneg_left (le_trans hr far) hwr.le
  linarith

/-! ### Step 1 -/

/-- The full hole `6` at the pivot `1/(m+1)` cannot be covered by two big speeds. -/
theorem lx6 {m x y : ℕ} (hm : 6 ≤ m) (hx : m * (m + 5) < 6 * x) (hy : m * (m + 5) < 6 * y) :
    ∃ t : ℝ, Hole (m + 7) (m + 1) 6 t ∧ Good (m + 7) (x * t) ∧ Good (m + 7) (y * t) := by
  by_contra hno
  have hmr : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set n : ℝ := (m : ℝ) + 7 with hn
  set q : ℝ := (m : ℝ) + 1 with hq
  set dm : ℝ := hdm n q 6 with hdm'
  set dp : ℝ := hdp n q 6 with hdp'
  have hn0 : 0 < n := by rw [hn]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : 0 < q - 1 := by rw [hq]; linarith
  have dm0 : 0 < dm := by
    rw [hdm']; unfold hdm; positivity
  have dp0 : 0 < dp := by
    rw [hdp']; unfold hdp
    exact div_pos (by norm_num) (mul_pos (mul_pos hn0 hq0) hq1)
  have x0 : 0 < x := by omega
  have y0 : 0 < y := by omega
  have c : Cover (m + 7) x y (1 / ((m + 1 : ℕ) : ℝ)) dm dp := by
    refine ⟨by omega, x0, y0, dm0, dp0, fun t a b g => hno ⟨t, ?_, g.1, g.2⟩⟩
    have e : ((m + 1 : ℕ) : ℝ) = q := by rw [hq]; push_cast; ring
    rw [e] at a b
    exact ⟨a, b⟩
  have piv : Pivot (m + 7) (m + 1) (1 / ((m + 1 : ℕ) : ℝ)) := ⟨by omega, by omega, rfl⟩
  have eN : ((m + 7 : ℕ) : ℝ) = n := by rw [hn]; push_cast; ring
  have lam : dm + dp = 12 / (n * (q ^ 2 - 1)) := by
    rw [hdm', hdp', hlam hn0 (by linarith)]; ring
  have q2 : 0 < q ^ 2 - 1 := by
    have : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    rw [this]; exact mul_pos hq1 (by linarith)
  have dmdp : dm ≤ dp := by
    rw [hdm', hdp']; unfold hdm hdp
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos hn0 hq0) hq1)
      (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hn0 hq0).le)
  have n2 : n - 2 = q + 4 := by rw [hn, hq]; ring
  have key : dm + dp ≤ (n - 2) * dm := by
    have e : (n - 2) * dm - (dm + dp)
        = 6 * ((q + 4) * (q - 1) - 2 * q) / (n * q * (q ^ 2 - 1)) := by
      rw [lam, n2, hdm']; unfold hdm
      have h1 : q + 1 ≠ 0 := by linarith
      have h2 : q ^ 2 - 1 ≠ 0 := q2.ne'
      field_simp; ring
    have : 0 ≤ 6 * ((q + 4) * (q - 1) - 2 * q) / (n * q * (q ^ 2 - 1)) := by
      apply div_nonneg _ (mul_pos (mul_pos hn0 hq0) q2).le
      have hq7 : 7 ≤ q := by rw [hq]; linarith
      nlinarith
    linarith
  have h1 : dm + dp ≤ (((m + 7 : ℕ) : ℝ) - 2) * dm := by rw [eN]; exact key
  have h2 : dm + dp ≤ (((m + 7 : ℕ) : ℝ) - 2) * dp := by
    rw [eN]
    exact le_trans key (mul_le_mul_of_nonneg_left dmdp (by rw [n2]; linarith))
  have fin : ∀ v : ℕ, m * (m + 5) < 6 * v →
      ¬ IsWit (m + 7) (m + 1) v dm dp := by
    rintro v hv ⟨_, hw⟩
    have hvr : (m : ℝ) * (m + 5) < 6 * v := by exact_mod_cast hv
    have eT : (m : ℝ) * (m + 5) = (q - 1) * (q + 4) := by rw [hq]; ring
    rw [eT] at hvr
    have v0 : (0 : ℝ) < v := by
      have : (0 : ℝ) < (q - 1) * (q + 4) := mul_pos hq1 (by linarith)
      linarith
    rw [min_eq_left dmdp, max_eq_right dmdp, eN] at hw
    rcases hw with hw | hw
    · have e : (v : ℝ) * (n * dm) = 6 * v / (q * (q + 1)) := by
        rw [hdm']; unfold hdm
        have h1 : q + 1 ≠ 0 := by linarith
        field_simp
      rw [e, div_le_one (mul_pos hq0 (by linarith))] at hw
      have hq3 : 4 ≤ 2 * q := by rw [hq]; linarith
      nlinarith
    · have e : (v : ℝ) * (n * (dp - 2 * (dm + dp) / (n - 2)))
          = (6 * v) * (q ^ 2 + q + 4) / (q * (q ^ 2 - 1) * (q + 4)) := by
        rw [lam, n2, hdp']; unfold hdp
        have h1 : q + 4 ≠ 0 := by linarith
        have h2 : q ^ 2 - 1 ≠ 0 := q2.ne'
        have h3 : q - 1 ≠ 0 := hq1.ne'
        field_simp; ring
      rw [e, div_le_one (mul_pos (mul_pos hq0 q2) (by linarith))] at hw
      have s1 : (q - 1) * (q + 4) * (q ^ 2 + q + 4) < (6 * v) * (q ^ 2 + q + 4) :=
        mul_lt_mul_of_pos_right hvr (by nlinarith)
      have s2 : q * (q ^ 2 - 1) * (q + 4)
          = (q - 1) * (q + 4) * (q ^ 2 + q) := by ring
      have s3 : (q - 1) * (q + 4) * (q ^ 2 + q) ≤ (q - 1) * (q + 4) * (q ^ 2 + q + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_pos hq1 (by linarith)).le
      linarith
  rcases witness piv c h1 h2 with w | w
  · exact fin x hx w
  · exact fin y hy w

/-! ### Steps 3 and 4: three roles at a hole -/

/-- The finite sum of the sharp Lemma 5 bounds on a closed interval covered by speeds. -/
theorem cover_sum {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (hab : a ≤ b) (ws : List ℕ)
    (hpos : ∀ w ∈ ws, 0 < w) (hcov : ∀ t ∈ Icc a b, ∃ w ∈ ws, ¬ Good N (w * t)) :
    b - a ≤ (ws.map (fun w => BndS N w (b - a))).sum := by
  refine le_sum_of_coveredS hN a (b - a) (by linarith) ws hpos ?_
  rwa [add_sub_cancel]

/-- Large speeds cover little: if `[a, b]` is covered by speeds that are not small for an
interval of length `lam`, then `(b - a)(N - 6) ≤ 6 lam`. -/
theorem large_cover {N : ℕ} (hN : 11 ≤ N) {a b lam : ℝ} (hab : a ≤ b)
    (ws : List ℕ) (hlen : ws.length ≤ 3) (hpos : ∀ w ∈ ws, 0 < w)
    (hcov : ∀ t ∈ Icc a b, ∃ w ∈ ws, ¬ Good N (w * t) ∧ 1 ≤ (w : ℝ) * lam + 2 / N)
    (hlam0 : 0 ≤ lam) : (b - a) * ((N : ℝ) - 6) ≤ 6 * lam := by
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set L : List ℕ := ws.filter (fun w : ℕ => decide (1 ≤ (w : ℝ) * lam + 2 / N)) with hL
  have Lmem : ∀ w ∈ L, w ∈ ws ∧ 1 ≤ (w : ℝ) * lam + 2 / N := by
    intro w hw
    rw [hL, List.mem_filter, decide_eq_true_eq] at hw
    exact hw
  have h := cover_sum (N := N) (by omega) a b hab L (fun w hw => hpos w (Lmem w hw).1) (by
    intro t ht
    obtain ⟨w, hw, hb, hl⟩ := hcov t ht
    exact ⟨w, by rw [hL, List.mem_filter, decide_eq_true_eq]; exact ⟨hw, hl⟩, hb⟩)
  have h2 := List.sum_le_card_nsmul (L.map (fun w => BndS N w (b - a)))
    (2 * (b - a) / N + 2 * lam / N) (by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      have w0 : (0 : ℝ) < w := by exact_mod_cast hpos w (Lmem w hw).1
      have hl := (Lmem w hw).2
      unfold BndS
      have : 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * w) ≤ 2 * lam / N := by
        rw [div_le_div_iff₀ (by positivity) hN0]
        have e : 1 - 2 / (N : ℝ) = ((N : ℝ) - 2) / N := by field_simp
        have h3 : ((N : ℝ) - 2) / N ≤ w * lam := by linarith
        rw [div_le_iff₀ hN0] at h3
        have h4 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 2 * N by positivity)
        linear_combination h4
      linarith)
  rw [List.length_map, nsmul_eq_mul] at h2
  have len : (L.length : ℝ) ≤ 3 := by
    exact_mod_cast le_trans (List.length_filter_le _ _) hlen
  have nn : 0 ≤ 2 * (b - a) / N + 2 * lam / N := by
    apply add_nonneg <;> apply div_nonneg <;> linarith
  have h3 := le_trans h (le_trans h2 (mul_le_mul_of_nonneg_right len nn))
  have h4 := mul_le_mul_of_nonneg_right h3 hN0.le
  have e : 3 * (2 * (b - a) / N + 2 * lam / N) * N = 6 * (b - a) + 6 * lam := by
    field_simp; ring
  rw [e] at h4
  linarith

/-! ### Steps 2 to 5 -/

theorem three_sets {lo hi : ℝ} (v : Fin 3 → ℕ) (e : Fin 3 → ℝ) (he : ∀ i, 0 ≤ e i)
    (E : Fin 3 → Set ℝ) (hv : ∀ i, volume (E i) ≤ ENNReal.ofReal (e i))
    (hcov : ∀ t ∈ Icc lo hi, ∃ i, t ∈ E i) : hi - lo ≤ e 0 + e 1 + e 2 := by
  have hsub : Icc lo hi ⊆ E 0 ∪ E 1 ∪ E 2 := by
    intro t ht
    obtain ⟨i, hi⟩ := hcov t ht
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with h | h | h <;> subst h
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  have h := le_trans (measure_mono (μ := volume) hsub)
    (le_trans (measure_union_le _ _) (add_le_add (le_trans (measure_union_le _ _)
      (add_le_add (hv 0) (hv 1))) (hv 2)))
  rw [Real.volume_Icc, ← ENNReal.ofReal_add (he 0) (he 1),
    ← ENNReal.ofReal_add (add_nonneg (he 0) (he 1)) (he 2),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (he 0) (he 1)) (he 2))] at h
  exact h

/-- The zone of a small speed contains all its bad points in `[lo, hi]`. -/
theorem small_set {N w : ℕ} (hN : 0 < N) (hw : 0 < w) {lo hi : ℝ}
    (hs : (w : ℝ) * (hi - lo) + 2 / N < 1) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (2 / ((N : ℝ) * w)) ∧
      ∀ t ∈ Icc lo hi, ¬ Good N (w * t) → t ∈ E := by
  by_cases h : ∃ t ∈ Icc lo hi, ¬ Good N (w * t)
  · obtain ⟨t1, m1, b1⟩ := h
    obtain ⟨z, hz⟩ := bad_abs b1
    have hwr : (0 : ℝ) < w := by exact_mod_cast hw
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨Ioo (((z : ℝ) - 1 / N) / w) (((z : ℝ) + 1 / N) / w), ?_, ?_⟩
    · rw [Real.volume_Ioo]
      apply le_of_eq
      congr 1
      field_simp; ring
    · intro t mt bt
      have a := abs_lt.1 (small_zone hN hs m1 hz mt bt)
      constructor
      · rw [div_lt_iff₀ hwr, mul_comm]; linarith [a.1]
      · rw [lt_div_iff₀ hwr, mul_comm]; linarith [a.2]
  · refine ⟨∅, by simp, fun t mt bt => (h ⟨t, mt, bt⟩).elim⟩

/-- `w` is bad somewhere in the hole, in the zone `z`, with representative sign `R`. -/
def Rep (N : ℕ) (n q a : ℝ) (w : ℕ) (z : ℤ) : Prop :=
  ∃ t : ℝ, Hole n q a t ∧ |(w : ℝ) * t - z| < 1 / N

/-- Three roles at a hole: one speed centred, one with positive and one with negative
representative. -/
theorem roles {N q : ℕ} (hN : 11 ≤ N) (hq : 1 < q) (hqN : q ≤ N) (a : ℝ) (ha : 0 < a)
    (v : Fin 3 → ℕ) (hv : ∀ i, 0 < v i) (W lam : ℝ) (hW : 0 < W)
    (hlamdef : lam = hdm N q a + hdp N q a)
    (cov : ∀ t, Hole N q a t → ∃ i, ¬ Good N (v i * t))
    (meetW : ∀ i (z : ℤ), Rep N N q a (v i) z → W ≤ v i)
    (hrho : 1 / ((N : ℝ) * W) < hdm N q a)
    (hlarge : (∀ i, (v i : ℝ) * lam + 2 / N < 1) ∨
      6 * lam < (hdm N q a - 1 / ((N : ℝ) * W)) * ((N : ℝ) - 6)) :
    ∃ c l r : Fin 3, c ≠ l ∧ c ≠ r ∧ l ≠ r ∧
      (∃ k : ℤ, v c = k * q ∧ Rep N N q a (v c) k) ∧
      (∃ z : ℤ, 1 ≤ (v l : ℤ) - z * q ∧ Rep N N q a (v l) z) ∧
      (∃ z : ℤ, (v r : ℤ) - z * q ≤ -1 ∧ Rep N N q a (v r) z) := by
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqNr : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have dm0 : 0 < hdm N q a := by
    unfold hdm
    exact div_pos ha (mul_pos (mul_pos hN0 hq0) (by linarith))
  have dmdp : hdm N q a ≤ hdp N q a := by
    unfold hdm hdp
    exact div_le_div_of_nonneg_left ha.le (mul_pos (mul_pos hN0 hq0) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hN0 hq0).le)
  have dp0 : 0 < hdp N q a := lt_of_lt_of_le dm0 dmdp
  have lam0 : 0 ≤ lam := by rw [hlamdef]; linarith
  set t0 : ℝ := 1 / q with ht0
  set lo : ℝ := t0 - hdm N q a with hlo
  set hi : ℝ := t0 + hdp N q a with hhi
  have hole : ∀ t, Hole N q a t ↔ t ∈ Icc lo hi := fun t => Iff.rfl
  have len : hi - lo = lam := by rw [hlamdef, hhi, hlo]; ring
  have piv : t0 ∈ Icc lo hi := ⟨by rw [hlo]; linarith, by rw [hhi]; linarith⟩
  -- the centred speeds
  have cval : ∀ i, q ∣ v i → ∃ k : ℤ, (v i : ℤ) = k * q ∧ (v i : ℝ) * t0 = k := by
    intro i ⟨k, hk⟩
    refine ⟨k, by rw [hk]; push_cast; ring, ?_⟩
    rw [ht0, hk]; push_cast; field_simp
  have exc : ∃ i, q ∣ v i := by
    by_contra h
    push Not at h
    obtain ⟨i, hb⟩ := cov t0 ((hole _).2 piv)
    rw [ht0] at hb
    exact hb (pivot_good (by omega) hqN (h i))
  have : ∃ c, q ∣ v c ∧ ∀ i, q ∣ v i → v c ≤ v i := by
    have ne : (Finset.univ.filter (fun i => q ∣ v i)).Nonempty := by
      obtain ⟨i, hi⟩ := exc
      exact ⟨i, by simp [hi]⟩
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ v ne
    rw [Finset.mem_filter] at hc
    exact ⟨c, hc.2, fun i hi => hmin i (by simp [hi])⟩
  obtain ⟨c, cd, cmin⟩ := this
  obtain ⟨kc, kc1, kc2⟩ := cval c cd
  have cRep : Rep N N q a (v c) kc := by
    refine ⟨t0, (hole _).2 piv, ?_⟩
    rw [kc2, sub_self, abs_zero]; positivity
  have cW := meetW c kc cRep
  have cr : (0 : ℝ) < v c := by exact_mod_cast hv c
  set ρ : ℝ := 1 / ((N : ℝ) * v c) with hρ
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρW : ρ ≤ 1 / ((N : ℝ) * W) :=
    one_div_le_one_div_of_le (mul_pos hN0 hW) (mul_le_mul_of_nonneg_left cW hN0.le)
  have ρdm : ρ < hdm N q a := lt_of_le_of_lt ρW hrho
  -- a side interval away from the centre needs a non-centred small speed
  have side : ∀ α β : ℝ, α ≤ β → Icc α β ⊆ Icc lo hi → (∀ t ∈ Icc α β, ρ ≤ |t - t0|) →
      hdm N q a - ρ ≤ β - α →
      ∃ i t, t ∈ Icc α β ∧ ¬ Good N (v i * t) ∧ ¬ q ∣ v i ∧
        (v i : ℝ) * lam + 2 / N < 1 := by
    intro α β hab hsub far hlen
    by_contra hno
    have hc : ∀ t ∈ Icc α β, ∃ i, ¬ Good N (v i * t) ∧ 1 ≤ (v i : ℝ) * lam + 2 / N := by
      intro t ht
      obtain ⟨i, hb⟩ := cov t ((hole _).2 (hsub ht))
      refine ⟨i, hb, ?_⟩
      by_contra hs
      rw [not_le] at hs
      by_cases hd : q ∣ v i
      · obtain ⟨k, _, k2⟩ := cval i hd
        have ir : (v c : ℝ) ≤ v i := by exact_mod_cast cmin i hd
        have hr : 1 / ((N : ℝ) * v i) ≤ ρ :=
          one_div_le_one_div_of_le (mul_pos hN0 cr) (mul_le_mul_of_nonneg_left ir hN0.le)
        exact hb (centred_far (by omega) (hv i) k2 piv (by rw [len]; exact hs) hr
          (hsub ht) (far t ht))
      · exact hno ⟨i, t, ht, hb, hd, hs⟩
    rcases hlarge with h | h
    · obtain ⟨i, _, h1⟩ := hc α ⟨le_rfl, hab⟩
      have := h i
      linarith
    · have lc := large_cover (N := N) hN hab (lam := lam) (List.ofFn v) (by simp) (by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
        exact hv i) (by
        intro t ht
        obtain ⟨i, h1, h2⟩ := hc t ht
        exact ⟨v i, List.mem_ofFn.2 ⟨i, rfl⟩, h1, h2⟩) lam0
      have h1 : hdm N q a - 1 / ((N : ℝ) * W) ≤ β - α := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (N : ℝ) - 6 by linarith)
      linarith
  have sideRep : ∀ i t, t ∈ Icc lo hi → ¬ Good N (v i * t) → ¬ q ∣ v i →
      ∃ z : ℤ, Rep N N q a (v i) z ∧ |(v i : ℝ) * t - z| < 1 / N ∧
        (1 ≤ (v i : ℤ) - z * q ∧ t < t0 ∨ (v i : ℤ) - z * q ≤ -1 ∧ t0 < t) := by
    intro i t ht hb hd
    obtain ⟨z, hz⟩ := bad_abs hb
    refine ⟨z, ⟨t, (hole _).2 ht, hz⟩, hz, ?_⟩
    have ne : (v i : ℤ) - z * q ≠ 0 := by
      intro h
      refine hd (Int.natCast_dvd_natCast.1 ⟨z, ?_⟩)
      rw [mul_comm]; omega
    have rs := rep_side (n := N) (q := q) (w := v i) (t := t) (z := z)
      (R := (((v i : ℤ) - z * q : ℤ) : ℝ)) hN0 hq0 hqNr
      (by exact_mod_cast hv i) (by push_cast; ring) hz
    rcases lt_or_gt_of_ne ne with h | h
    · right
      have h' : (v i : ℤ) - z * q ≤ -1 := by omega
      exact ⟨h', rs.2 (by exact_mod_cast h')⟩
    · left
      have h' : 1 ≤ (v i : ℤ) - z * q := by omega
      exact ⟨h', rs.1 (by exact_mod_cast h')⟩
  -- left and right
  obtain ⟨l, tl, ml, bl, dl, sl⟩ := side lo (t0 - ρ) (by rw [hlo]; linarith)
    (fun t ht => ⟨ht.1, le_trans ht.2 (by rw [hhi]; linarith)⟩)
    (fun t ht => by
      rw [abs_sub_comm]
      exact le_trans (by linarith [ht.2]) (le_abs_self _))
    (by rw [hlo]; linarith)
  obtain ⟨r, tr, mr, br, dr, sr⟩ := side (t0 + ρ) hi (by rw [hhi]; linarith)
    (fun t ht => ⟨le_trans (by rw [hlo]; linarith) ht.1, ht.2⟩)
    (fun t ht => le_trans (by linarith [ht.1]) (le_abs_self _))
    (by rw [hhi]; linarith)
  have mlI : tl ∈ Icc lo hi := ⟨ml.1, le_trans ml.2 (by rw [hhi]; linarith)⟩
  have mrI : tr ∈ Icc lo hi := ⟨le_trans (by rw [hlo]; linarith) mr.1, mr.2⟩
  have tlt : tl < t0 := lt_of_le_of_lt ml.2 (by linarith)
  have trt : t0 < tr := lt_of_lt_of_le (by linarith) mr.1
  obtain ⟨zl, repl, zlb, hl⟩ := sideRep l tl mlI bl dl
  obtain ⟨zr, repr', zrb, hr⟩ := sideRep r tr mrI br dr
  have hl1 : 1 ≤ (v l : ℤ) - zl * q := by
    rcases hl with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 tlt.le)
  have hr1 : (v r : ℤ) - zr * q ≤ -1 := by
    rcases hr with h | h
    · exact absurd h.2 (not_lt.2 trt.le)
    · exact h.1
  refine ⟨c, l, r, fun h => dl (h ▸ cd), fun h => dr (h ▸ cd), ?_, ⟨kc, kc1, cRep⟩,
    ⟨zl, hl1, repl⟩, ⟨zr, hr1, repr'⟩⟩
  intro h
  subst h
  -- one small speed cannot be bad on both sides
  have z1 : |(v l : ℝ) * tr - zl| < 1 / N :=
    small_zone (by omega) (by rw [len]; exact sl) mlI zlb mrI br
  have rs := (rep_side (n := N) (q := q) (w := v l) (t := tr) (z := zl)
    (R := (((v l : ℤ) - zl * q : ℤ) : ℝ)) hN0 hq0 hqNr
    (by exact_mod_cast hv l) (by push_cast; ring) z1).1 (by exact_mod_cast hl1)
  exact absurd trt (not_lt.2 rs.le)

/-- The five final reciprocal inequalities (six role assignments). -/
theorem recip6 {n : ℝ} (hn : 73 ≤ n) (a b c : ℤ)
    (h : (a = 0 ∧ b = -1 ∧ c = -2) ∨ (a = 0 ∧ b = 2 ∧ c = -5) ∨ (a = -2 ∧ b = 1 ∧ c = -2) ∨
      (a = -2 ∧ b = 2 ∧ c = -3) ∨ (a = 1 ∧ b = 1 ∧ c = -5) ∨ (a = 1 ∧ b = -1 ∧ c = -3)) :
    2 / (n ^ 2 - 10 * n + 20 + (n - 4) * a) + 2 / (n ^ 2 - 10 * n + 20 + (n - 4) * b)
      + 2 / (n ^ 2 - 10 * n + 20 + (n - 4) * c) < 6 / ((n - 7) * (n - 5)) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ n = u + 73 := ⟨n - 73, by linarith, by ring⟩
  have p : ∀ l : ℤ, -5 ≤ l → 0 < (u + 73) ^ 2 - 10 * (u + 73) + 20 + ((u + 73) - 4) * l := by
    intro l hl
    have : (-5 : ℝ) ≤ l := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ (u + 73) - 4 by linarith)
    nlinarith [mul_nonneg hu hu]
  have q : (0:ℝ) < (u + 73 - 7) * (u + 73 - 5) := mul_pos (by linarith) (by linarith)
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    rw [div_add_div _ _ (p _ (by norm_num)).ne' (p _ (by norm_num)).ne',
      div_add_div _ _ (mul_pos (p _ (by norm_num)) (p _ (by norm_num))).ne'
        (p _ (by norm_num)).ne',
      div_lt_div_iff₀ (mul_pos (mul_pos (p _ (by norm_num)) (p _ (by norm_num)))
        (p _ (by norm_num))) q]
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity

end LRSpectrumFull.J6
