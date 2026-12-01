/- J(8): one type near one hole (J8.tex, Lemma `lem:local`) and the measure of a fast speed on a
hole piece (the degenerate step of Proposition `prop:limit`). -/
import LRSpectrumFull.J8.Elem
import LRSpectrumFull.J8.SameJ
import LRSpectrumFull.J8.NF
import Mathlib.MeasureTheory.Measure.Hausdorff

set_option autoImplicit false

namespace J8

open MeasureTheory Filter

/-- `e_x = n (x - c) / D`. -/
def eQ (d : Data) (x : ℕ) : ℚ := (d.n : ℚ) * ((x : ℚ) - d.c) / d.D

/-- `λ_x(N) = j(N) + e_x`. -/
def lam (d : Data) (x : ℕ) (N : ℚ) : ℚ := d.j N + eQ d x

theorem Q_lam (d : Data) (h : d.c < d.c') (x : ℕ) (N : ℚ) :
    d.Q N = lam d x N * (N - x) - d.resid x := by
  have hD : (d.D : ℚ) ≠ 0 := by
    have := D_pos d h; positivity
  unfold lam eQ Data.resid Data.Q Data.j
  field_simp
  ring

theorem lam_lin (d : Data) (x : ℕ) (N : ℚ) :
    lam d x N = (d.n : ℚ) / d.D * N + lam d x 0 := by
  unfold lam Data.j; ring

theorem den_bounds (N x : ℕ) (hN : 297 ≤ N) (hx : x ≤ 8) (u : ℝ) (hu : |u| ≤ 9) :
    (N : ℝ) - 9 ≤ (N : ℝ) - x - u / N ∧ (N : ℝ) - x - u / N ≤ N + 1 ∧
      (N : ℝ) / 2 ≤ (N : ℝ) - x - u / N ∧ 0 < (N : ℝ) - x - u / N := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have hxr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have h1 : |u / N| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_le_one (by linarith)]; linarith
  rw [abs_le] at h1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `w t - λ = (λ u / N - r) / (N - x - u/N)`. -/
theorem phase (N x : ℕ) (w lm r u : ℝ) (hw : w = lm * ((N : ℝ) - x) - r)
    (hden : (N : ℝ) - x - u / N ≠ 0) :
    w * holeT N x u - lm = (lm * u / N - r) / ((N : ℝ) - x - u / N) := by
  unfold holeT
  rw [mul_one_div, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden, hw]
  ring

/-- Real form of `Q_lam` at an integer `N`. -/
theorem w_eq (d : Data) (h : d.c < d.c') (x N w : ℕ) (hw : (w : ℚ) = d.Q N) :
    (w : ℝ) = (lam d x N : ℝ) * ((N : ℝ) - x) - (d.resid x : ℝ) := by
  have := hw.trans (Q_lam d h x N)
  exact_mod_cast this

theorem lam_real (d : Data) (x N : ℕ) :
    (lam d x N : ℝ) = ((d.n : ℚ) / d.D : ℚ) * (N : ℝ) + (lam d x 0 : ℝ) := by
  rw [lam_lin]; push_cast; ring

/-- The phase is `O(1/N)` on `|u| ≤ 9`. -/
theorem phase_bound (d : Data) (h : d.c < d.c') (x : ℕ) (hx : x ≤ 8) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N w : ℕ, 297 ≤ N → (w : ℚ) = d.Q N → ∀ u : ℝ, |u| ≤ 9 →
      |(w : ℝ) * holeT N x u - (lam d x N : ℝ)| ≤ B / N := by
  set a : ℝ := (((d.n : ℚ) / d.D : ℚ) : ℝ) with ha
  set K : ℝ := (lam d x 0 : ℝ) with hK
  set r : ℝ := (d.resid x : ℝ) with hr
  have ha0 : 0 ≤ a := by rw [ha]; exact_mod_cast (by positivity : (0 : ℚ) ≤ (d.n : ℚ) / d.D)
  refine ⟨2 * (9 * (a + |K|) + |r|), by positivity, fun N w hN hw u hu => ?_⟩
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨_, _, d3, d4⟩ := den_bounds N x hN hx u hu
  rw [phase N x w (lam d x N) r u (w_eq d h x N w hw) d4.ne', abs_div, abs_of_pos d4,
    div_le_iff₀ d4]
  have hl : (lam d x N : ℝ) = a * N + K := lam_real d x N
  have num : |(lam d x N : ℝ) * u / N - r| ≤ 9 * (a + |K|) + |r| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_div, abs_mul, Nat.abs_cast, div_le_iff₀ hN0, hl]
    have h1 : |a * N + K| ≤ (a + |K|) * N := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg ha0 hN0.le), add_mul]
      have := le_mul_of_one_le_right (abs_nonneg K) (show (1 : ℝ) ≤ N by linarith)
      linarith
    calc |a * N + K| * |u| ≤ (a + |K|) * N * 9 :=
          mul_le_mul h1 hu (abs_nonneg _) (by positivity)
      _ = 9 * (a + |K|) * N := by ring
  refine num.trans ?_
  have hB : 0 ≤ 9 * (a + |K|) + |r| := by positivity
  calc 9 * (a + |K|) + |r| = 2 * (9 * (a + |K|) + |r|) / N * (N / 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left d3 (by positivity)

theorem ev_div_lt (C ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, C / N < ε :=
  (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hε

/-- `lem:local`(i): outside the class the speed is good on the whole hole piece. -/
theorem local_good (d : Data) (h : d.c < d.c') (h8c : d.c' ≤ 8) (x : ℕ) (hx : x ≤ 8)
    (ncls : ¬ (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, d.jInt N → (w : ℚ) = d.Q N → ∀ u : ℝ, |u| ≤ 9 →
      ¬ Bad N w (holeT N x u) := by
  obtain ⟨B, hB0, hB⟩ := phase_bound d h x hx
  filter_upwards [eventually_ge_atTop 297, ev_div_lt (B + 1) (1 / 8) (by norm_num)]
    with N hN hs w hj hw u hu hbad
  obtain ⟨z, hz⟩ := (bad_iff _ _ _).1 hbad
  obtain ⟨k, hk⟩ := (J8.jInt_iff d h N).1 hj
  have close : |(lam d x N : ℝ) - z| < 1 / 8 := by
    have h1 := hB N w hN hw u hu
    have : |(lam d x N : ℝ) - z| ≤ B / N + |(w : ℝ) * holeT N x u - z| := by
      refine (abs_sub_le _ ((w : ℝ) * holeT N x u) _).trans (add_le_add ?_ le_rfl)
      rwa [abs_sub_comm]
    have e : (B + 1) / (N : ℝ) = B / N + 1 / N := by ring
    linarith
  set m : ℤ := (d.D : ℤ) * (k - z) + (d.n : ℤ) * ((x : ℤ) - d.c) with hm
  have hm0 : m ≠ 0 := by
    intro c
    exact ncls ⟨z - k, by rw [hm] at c; linear_combination c⟩
  have hD : (0 : ℝ) < d.D := by exact_mod_cast D_pos d h
  have hlm : (lam d x N : ℝ) - z = (m : ℝ) / d.D := by
    have : lam d x N - z = (m : ℚ) / d.D := by
      have hDq : (d.D : ℚ) ≠ 0 := by
        have := D_pos d h; positivity
      unfold lam eQ
      rw [hk, hm]
      push_cast
      field_simp
      ring
    exact_mod_cast this
  have h8r : (d.D : ℝ) ≤ 8 := by
    have : d.D ≤ 8 := by unfold Data.D; omega
    exact_mod_cast this
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have low : (1 : ℝ) / 8 ≤ |(m : ℝ) / d.D| := by
    rw [abs_div, abs_of_pos hD, le_div_iff₀ hD]; linarith
  rw [hlm] at close
  linarith

/-- `lem:local`(ii), the inclusion used: on the class the bad set is eventually within `ε` of
the limit interval. -/
theorem local_bad (d : Data) (h : d.c < d.c') (hn : 1 ≤ d.n) (x : ℕ) (hx : x ≤ 8)
    (cls : (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, d.jInt N → (w : ℚ) = d.Q N → ∀ u : ℝ, |u| ≤ 9 →
      Bad N w (holeT N x u) →
      (((d.resid x - 1) * d.step : ℚ) : ℝ) - ε ≤ u ∧
        u ≤ (((d.resid x + 1) * d.step : ℚ) : ℝ) + ε := by
  obtain ⟨B, hB0, hB⟩ := phase_bound d h x hx
  set K : ℝ := (lam d x 0 : ℝ) with hK
  set s : ℝ := (d.step : ℝ) with hs
  have hD : (0 : ℝ) < d.D := by exact_mod_cast D_pos d h
  have hnr : (0 : ℝ) < d.n := by exact_mod_cast hn
  have hs0 : 0 < s := by
    have : s = (d.D : ℝ) / d.n := by rw [hs]; unfold Data.step; push_cast; ring
    rw [this]; positivity
  filter_upwards [eventually_ge_atTop 297, ev_div_lt (B + 1) 1 (by norm_num),
    ev_div_lt (s * (1 + 9 * |K|)) ε hε] with N hN h1 h2 w hj hw u hu hbad
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨z, hz⟩ := (bad_iff _ _ _).1 hbad
  obtain ⟨k, hk⟩ := (J8.jInt_iff d h N).1 hj
  obtain ⟨e, he⟩ := cls
  have hlam : lam d x N = ((k + e : ℤ) : ℚ) := by
    have hDq : (d.D : ℚ) ≠ 0 := by
      have := D_pos d h; positivity
    have heq : (d.n : ℚ) * ((x : ℚ) - d.c) = d.D * e := by exact_mod_cast he
    unfold lam eQ
    rw [hk, heq]; push_cast; field_simp
  have hlr : (lam d x N : ℝ) = ((k + e : ℤ) : ℝ) := by
    rw [hlam]; exact Rat.cast_intCast _
  have zeq : k + e = z := by
    have close : |((k + e : ℤ) : ℝ) - z| < 1 := by
      have a := hB N w hN hw u hu
      rw [hlr] at a
      have : |((k + e : ℤ) : ℝ) - z| ≤ B / N + |(w : ℝ) * holeT N x u - z| := by
        refine (abs_sub_le _ ((w : ℝ) * holeT N x u) _).trans (add_le_add ?_ le_rfl)
        rwa [abs_sub_comm]
      have ee : (B + 1) / (N : ℝ) = B / N + 1 / N := by ring
      linarith
    have : |(k + e) - z| < 1 := by exact_mod_cast close
    have := Int.abs_lt_one_iff.1 this; omega
  obtain ⟨_, d2, _, d4⟩ := den_bounds N x hN hx u hu
  rw [← zeq, ← hlr, phase N x w (lam d x N) (d.resid x) u (w_eq d h x N w hw) d4.ne',
    abs_div, abs_of_pos d4, div_lt_iff₀ d4] at hz
  have hz' : |(lam d x N : ℝ) * u / N - (d.resid x : ℝ)| < 1 + 1 / N := by
    refine lt_of_lt_of_le hz ?_
    calc 1 / (N : ℝ) * ((N : ℝ) - x - u / N) ≤ 1 / (N : ℝ) * (N + 1) :=
          mul_le_mul_of_nonneg_left d2 (by positivity)
      _ = 1 + 1 / N := by field_simp
  have hsa : (((d.n : ℚ) / d.D : ℚ) : ℝ) = 1 / s := by
    rw [hs]; unfold Data.step; push_cast; rw [one_div_div]
  have eq1 : (lam d x N : ℝ) * u / N - (d.resid x : ℝ)
      = (u / s - d.resid x) + K * u / N := by
    rw [lam_real d x N, hsa, ← hK]; field_simp; ring
  rw [eq1] at hz'
  have kb : |K * u / N| ≤ 9 * |K| / N := by
    rw [abs_div, abs_mul, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ hN0.le
    calc |K| * |u| ≤ |K| * 9 := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = 9 * |K| := by ring
  have main : |u / s - d.resid x| < 1 + (1 + 9 * |K|) / N := by
    have : |u / s - (d.resid x : ℝ)| ≤ |(u / s - d.resid x) + K * u / N| + |K * u / N| := by
      have := abs_sub ((u / s - (d.resid x : ℝ)) + K * u / N) (K * u / N)
      rwa [add_sub_cancel_right] at this
    have ee : (1 + 9 * |K|) / (N : ℝ) = 1 / N + 9 * |K| / N := by ring
    linarith
  have scaled : |u - d.resid x * s| < s + ε := by
    have e2 : u - (d.resid x : ℝ) * s = (u / s - d.resid x) * s := by
      field_simp
    rw [e2, abs_mul, abs_of_pos hs0]
    have := mul_lt_mul_of_pos_right main hs0
    have e3 : (1 + (1 + 9 * |K|) / (N : ℝ)) * s = s + s * (1 + 9 * |K|) / N := by ring
    linarith
  rw [abs_lt] at scaled
  have c1 : (((d.resid x - 1) * d.step : ℚ) : ℝ) = (d.resid x : ℝ) * s - s := by
    rw [hs]; push_cast; ring
  have c2 : (((d.resid x + 1) * d.step : ℚ) : ℝ) = (d.resid x : ℝ) * s + s := by
    rw [hs]; push_cast; ring
  rw [c1, c2]
  constructor <;> linarith [scaled.1, scaled.2]

/-- `lem:local`(iii): for large `N`, `N - x` divides the speed only at a centre. -/
theorem local_centre (d : Data) (h : d.c < d.c') (h8c : d.c' ≤ 8) (x : ℕ) (hx : x ≤ 8) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, d.jInt N → (w : ℚ) = d.Q N → (N - x) ∣ w →
      (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c) ∧ d.resid x = 0 := by
  have good : ∀ᶠ N : ℕ in atTop, (¬ (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)) →
      ∀ w : ℕ, d.jInt N → (w : ℚ) = d.Q N → ∀ u : ℝ, |u| ≤ 9 →
        ¬ Bad N w (holeT N x u) := by
    by_cases c : (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)
    · exact Eventually.of_forall (fun _ nc => absurd c nc)
    · exact (local_good d h h8c x hx c).mono (fun _ a _ => a)
  have big : ∀ᶠ N : ℕ in atTop, |(d.resid x : ℝ)| < (N : ℝ) - 8 := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (|(d.resid x : ℝ)| + 8)
    exact this.mono (fun N a => by linarith)
  filter_upwards [eventually_ge_atTop 297, good, big] with N hN hg hb w hj hw hdvd
  have cls : (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c) := by
    by_contra c
    refine hg c w hj hw 0 (by norm_num) ?_
    have e : holeT N x 0 = 1 / (((N - x : ℕ)) : ℝ) := by
      unfold holeT; rw [Nat.cast_sub (by omega), zero_div, sub_zero]
    rw [e]
    exact (bad_point N (N - x) w (by omega) (by omega)).2 hdvd
  refine ⟨cls, ?_⟩
  obtain ⟨k, hk⟩ := (J8.jInt_iff d h N).1 hj
  obtain ⟨e, he⟩ := cls
  have hlam : lam d x N = ((k + e : ℤ) : ℚ) := by
    have hDq : (d.D : ℚ) ≠ 0 := by
      have := D_pos d h; positivity
    have heq : (d.n : ℚ) * ((x : ℚ) - d.c) = d.D * e := by exact_mod_cast he
    unfold lam eQ
    rw [hk, heq]; push_cast; field_simp
  obtain ⟨q, hq⟩ := hdvd
  have hr : d.resid x = (((k + e - q) * ((N : ℤ) - x) : ℤ) : ℚ) := by
    have a := Q_lam d h x N
    rw [← hw, hlam, hq] at a
    rw [Nat.cast_mul, Nat.cast_sub (by omega : x ≤ N)] at a
    push_cast at a ⊢
    linear_combination a
  have zero : (k + e - q) = 0 := by
    by_contra c
    have h1 : (1 : ℤ) ≤ |k + e - q| := Int.one_le_abs c
    have hxN : (0 : ℤ) ≤ (N : ℤ) - x := by omega
    have h2 : (N : ℤ) - x ≤ |(k + e - q) * ((N : ℤ) - x)| := by
      rw [abs_mul, abs_of_nonneg hxN]
      exact le_mul_of_one_le_left hxN h1
    have h3 : ((N : ℝ) - x) ≤ |(d.resid x : ℝ)| := by
      rw [hr, Rat.cast_intCast]; exact_mod_cast h2
    have : (x : ℝ) ≤ 8 := by exact_mod_cast hx
    linarith
  rw [hr, zero]; simp

/-- The degenerate step: the `u`-measure of the bad set of a speed `z` on a piece of a hole. -/
theorem hole_measure (N x z : ℕ) (hN : 297 ≤ N) (hx : x ≤ 8) (hz : 1 ≤ z) (p q : ℝ)
    (hp : -9 ≤ p) (hpq : p ≤ q) (hq : q ≤ 9) :
    volume {u | u ∈ Set.Icc p q ∧ Bad N z (holeT N x u)} ≤
      ENNReal.ofReal (72 * (N : ℝ) / ((N : ℝ) - 9) ^ 2 + 4 * ((N : ℝ) ^ 2 / z)) := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have ap : |p| ≤ 9 := abs_le.2 ⟨hp, by linarith⟩
  have aq : |q| ≤ 9 := abs_le.2 ⟨by linarith, hq⟩
  have dp := den_bounds N x hN hx p ap
  have dq := den_bounds N x hN hx q aq
  set t0 := holeT N x p with ht0
  set t1 := holeT N x q with ht1
  have mono : ∀ a b : ℝ, a ≤ b → |b| ≤ 9 → holeT N x a ≤ holeT N x b := by
    intro a b hab hb
    have db := den_bounds N x hN hx b hb
    unfold holeT
    apply one_div_le_one_div_of_le db.2.2.2
    have : a / (N : ℝ) ≤ b / N := div_le_div_of_nonneg_right hab hN0.le
    linarith
  have h01 : t0 ≤ t1 := mono p q hpq aq
  have low : 1 / ((N : ℝ) + 1) ≤ t0 := by
    rw [ht0]; unfold holeT
    exact one_div_le_one_div_of_le dp.2.2.2 dp.2.1
  set g : ℝ → ℝ := fun t => (N : ℝ) * ((N : ℝ) - x - 1 / t) with hg
  have ginv : ∀ u : ℝ, |u| ≤ 9 → g (holeT N x u) = u := by
    intro u hu
    simp only [hg, holeT, one_div_one_div]
    field_simp
    ring
  have lip : LipschitzOnWith (Real.toNNReal ((N : ℝ) * ((N : ℝ) + 1) ^ 2)) g
      (Set.Icc t0 t1) := by
    refine LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    have key : ∀ c ∈ Set.Icc t0 t1, 0 < c ∧ 1 / c ≤ (N : ℝ) + 1 := by
      intro c hc
      have c0 : 0 < c := lt_of_lt_of_le (by positivity) (low.trans hc.1)
      refine ⟨c0, ?_⟩
      have := one_div_le_one_div_of_le (by positivity) (low.trans hc.1)
      rwa [one_div_one_div] at this
    obtain ⟨a0, a1⟩ := key a ha
    obtain ⟨b0, b1⟩ := key b hb
    have e : g a - g b = (N : ℝ) * ((1 / a) * (1 / b)) * (a - b) := by
      simp only [hg]; field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    rw [sq]
    exact mul_le_mul a1 b1 (by positivity) (by positivity)
  have sub : {u | u ∈ Set.Icc p q ∧ Bad N z (holeT N x u)} ⊆
      g '' ({t | Bad N z t} ∩ Set.Icc t0 t1) := by
    rintro u ⟨⟨h1, h2⟩, hb⟩
    have au : |u| ≤ 9 := abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨holeT N x u, ⟨hb, mono p u h1 au, mono u q h2 aq⟩, ginv u au⟩
  have img := (lip.mono (Set.inter_subset_right (s := {t | Bad N z t}))).hausdorffMeasure_image_le
    (d := 1) zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at img
  refine (measure_mono sub).trans (img.trans ?_)
  set l := t1 - t0 with hl
  have l0 : 0 ≤ l := by rw [hl]; linarith
  have e1 : t1 = t0 + l := by rw [hl]; ring
  have bm := bad_measure N z (by omega) hz t0 l l0
  rw [← e1] at bm
  refine (mul_le_mul_right bm _).trans ?_
  change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h9 : (0 : ℝ) < (N : ℝ) - 9 := by linarith
  have lb : l ≤ 18 / ((N : ℝ) * ((N : ℝ) - 9) ^ 2) := by
    have e : l = ((q - p) / N) /
        (((N : ℝ) - x - p / N) * ((N : ℝ) - x - q / N)) := by
      rw [hl, ht1, ht0]; unfold holeT
      rw [div_sub_div _ _ dq.2.2.2.ne' dp.2.2.2.ne',
        mul_comm ((N : ℝ) - x - q / N), one_mul]
      congr 1 <;> ring
    rw [e]
    have e' : 18 / ((N : ℝ) * ((N : ℝ) - 9) ^ 2)
        = (18 / N) / (((N : ℝ) - 9) * ((N : ℝ) - 9)) := by
      rw [div_div, sq]
    rw [e']
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact div_le_div_of_nonneg_right (by linarith) hN0.le
    · exact mul_le_mul dp.1 dq.1 h9.le dp.2.2.2.le
  have sq1 : ((N : ℝ) + 1) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  have second : 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * z) ≤ 2 / ((N : ℝ) * z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hN0 hzr]
  have tot : 2 * l / N + 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * z)
      ≤ 36 / ((N : ℝ) ^ 2 * ((N : ℝ) - 9) ^ 2) + 2 / ((N : ℝ) * z) := by
    refine add_le_add ?_ second
    have : 2 * l / N ≤ 2 * (18 / ((N : ℝ) * ((N : ℝ) - 9) ^ 2)) / N :=
      div_le_div_of_nonneg_right (by linarith) hN0.le
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans ?_
  have : (N : ℝ) * ((N : ℝ) + 1) ^ 2 ≤ (N : ℝ) * (2 * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left sq1 hN0.le
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

end J8
