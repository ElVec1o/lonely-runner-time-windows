/- J(8), module 2: the three elementary facts of J8.tex, Section `sec:elem`
(point, interval, sharp one-speed bound). -/
import LRSpectrumFull.J8.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false

namespace J8

open LRSpectrumFull MeasureTheory

theorem nid_eq_round (x : ℝ) : nearestIntDist x = |x - round x| := by
  rw [abs_sub_round_eq_min]; rfl

theorem nid_lt_iff (x r : ℝ) : nearestIntDist x < r ↔ ∃ z : ℤ, |x - z| < r := by
  rw [nid_eq_round]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨z, h⟩ => lt_of_le_of_lt (round_le x z) h⟩

theorem bad_iff (N w : ℕ) (t : ℝ) : Bad N w t ↔ ∃ z : ℤ, |(w : ℝ) * t - z| < 1 / N :=
  nid_lt_iff _ _

/-- Lemma `lem:point`. -/
theorem bad_point (N q w : ℕ) (hq : 1 ≤ q) (hqN : q ≤ N) :
    Bad N w (1 / (q : ℝ)) ↔ q ∣ w := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hq hqN)
  rw [bad_iff]
  constructor
  · rintro ⟨z, hz⟩
    have h1 : |(w : ℝ) - z * q| < 1 := by
      have e : (w : ℝ) - z * q = ((w : ℝ) * (1 / q) - z) * q := by field_simp
      rw [e, abs_mul, abs_of_pos hq0]
      calc _ < 1 / (N : ℝ) * q := mul_lt_mul_of_pos_right hz hq0
        _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one hN0]; exact_mod_cast hqN
    have h2 : |(w : ℤ) - z * q| < 1 := by exact_mod_cast h1
    have h3 : (w : ℤ) = z * q := by
      have := Int.abs_lt_one_iff.1 h2; omega
    exact Int.natCast_dvd_natCast.1 ⟨z, by rw [h3, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have : ((q * k : ℕ) : ℝ) * (1 / q) - ((k : ℤ) : ℝ) = 0 := by
      push_cast; field_simp; ring
    rw [this, abs_zero]; positivity

/-- Lemma `lem:interval`. -/
theorem bad_interval (N w : ℕ) (hN : 2 ≤ N) (hw : 1 ≤ w) (a l : ℝ) (hl : 0 < l)
    (h : ∀ t ∈ Set.Icc a (a + l), Bad N w t) : l < 2 / ((N : ℝ) * w) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : (1 : ℝ) / N ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  obtain ⟨z, hz⟩ := (bad_iff _ _ _).1 (h a ⟨le_rfl, by linarith⟩)
  rw [abs_lt] at hz
  have key : (w : ℝ) * (a + l) < z + 1 / N := by
    by_contra c
    push Not at c
    set t := ((z : ℝ) + 1 / N) / w with ht
    have e : (w : ℝ) * t = z + 1 / N := by rw [ht]; field_simp
    have ht1 : a ≤ t := le_of_mul_le_mul_left (by rw [e]; linarith) hw0
    have ht2 : t ≤ a + l := le_of_mul_le_mul_left (by rw [e]; linarith) hw0
    obtain ⟨z', hz'⟩ := (bad_iff _ _ _).1 (h t ⟨ht1, ht2⟩)
    rw [e, abs_lt] at hz'
    have h1 : ((z : ℝ)) < z' := by linarith [hz'.2]
    have h2 : ((z' : ℝ)) < z + 1 := by linarith [hz'.1]
    have h1' : z < z' := by exact_mod_cast h1
    have h2' : z' < z + 1 := by exact_mod_cast h2
    omega
  rw [lt_div_iff₀ (mul_pos hN0 hw0)]
  have : (w : ℝ) * l < 2 / N := by
    have : (2 : ℝ) / N = 1 / N + 1 / N := by ring
    linarith [hz.1]
  rw [lt_div_iff₀ hN0] at this
  linarith

/-- The periodic set `{y : ‖y‖ < r}`. -/
def perSet (r : ℝ) : Set ℝ := {y | ‖(y : AddCircle (1 : ℝ))‖ < r}

theorem mem_perSet (r y : ℝ) : y ∈ perSet r ↔ nearestIntDist y < r := by
  unfold perSet
  rw [Set.mem_setOf_eq, AddCircle.norm_eq, nid_eq_round]
  simp

theorem perSet_unit (r a : ℝ) (hr : 0 ≤ r) :
    volume (perSet r ∩ Set.Ioc a (a + 1)) ≤ ENNReal.ofReal (2 * r) := by
  have mp := AddCircle.measurePreserving_mk (1 : ℝ) a
  have e : perSet r = (fun y : ℝ => (y : AddCircle (1 : ℝ))) ⁻¹'
      Metric.ball (0 : AddCircle (1 : ℝ)) r := by
    ext y; simp [perSet]
  have h1 := mp.measure_preimage
    (Metric.isOpen_ball (x := (0 : AddCircle (1 : ℝ))) (ε := r)).measurableSet.nullMeasurableSet
  rw [← e] at h1
  have hm : MeasurableSet (perSet r) := by
    rw [e]; exact (AddCircle.continuous_mk' (1 : ℝ)).measurable Metric.isOpen_ball.measurableSet
  rw [Measure.restrict_apply hm] at h1
  rw [h1]
  refine (measure_mono Metric.ball_subset_closedBall).trans ?_
  rw [AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem perSet_len (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (y f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    volume (perSet r ∩ Set.Icc y (y + n + f)) ≤
      ENNReal.ofReal (n * (2 * r) + min f (2 * r)) := by
  induction n generalizing y with
  | zero =>
    rw [Nat.cast_zero, add_zero, zero_mul, zero_add]
    rcases le_total f (2 * r) with h | h
    · rw [min_eq_left h]
      refine (measure_mono Set.inter_subset_right).trans ?_
      rw [Real.volume_Icc, add_sub_cancel_left]
    · rw [min_eq_right h]
      have s : perSet r ∩ Set.Icc y (y + f) ⊆ {y} ∪ (perSet r ∩ Set.Ioc y (y + 1)) := by
        rintro t ⟨ht, h1, h2⟩
        rcases eq_or_lt_of_le h1 with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr ⟨ht, h1, by linarith⟩
      refine (measure_mono s).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_singleton, zero_add]
      exact perSet_unit r y hr
  | succ n ih =>
    have s : perSet r ∩ Set.Icc y (y + (n + 1 : ℕ) + f) ⊆
        {y} ∪ (perSet r ∩ Set.Ioc y (y + 1)) ∪
          (perSet r ∩ Set.Icc (y + 1) (y + 1 + n + f)) := by
      rintro t ⟨ht, h1, h2⟩
      push_cast at h2
      rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inl (Or.inl h1.symm)
      · rcases le_total t (y + 1) with c | c
        · exact Or.inl (Or.inr ⟨ht, h1, c⟩)
        · exact Or.inr ⟨ht, c, by linarith⟩
    refine (measure_mono s).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add_left (measure_union_le _ _) _).trans ?_
    rw [Real.volume_singleton, zero_add]
    refine (add_le_add (perSet_unit r y hr) (ih (y + 1))).trans ?_
    have hm : 0 ≤ min f (2 * r) := le_min hf0 (by linarith)
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast; linarith

/-- Lemma `lem:sharp`. -/
theorem bad_measure (N w : ℕ) (hN : 2 ≤ N) (hw : 1 ≤ w) (a l : ℝ) (hl : 0 ≤ l) :
    volume ({t | Bad N w t} ∩ Set.Icc a (a + l)) ≤
      ENNReal.ofReal (2 * l / N + 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * w)) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have e : {t | Bad N w t} ∩ Set.Icc a (a + l) =
      ((w : ℝ) * ·) ⁻¹' (perSet (1 / N) ∩ Set.Icc (w * a) (w * a + w * l)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, mem_perSet,
      Set.mem_Icc, ← mul_add, mul_le_mul_iff_right₀ hw0, Bad]
  rw [e, Real.volume_preimage_mul_left hw0.ne']
  set u : ℝ := w * l with hu
  have hu0 : 0 ≤ u := by positivity
  set n := ⌊u⌋₊ with hn
  set f := u - n with hf
  have hf0 : 0 ≤ f := by have := Nat.floor_le hu0; rw [hf, hn]; linarith
  have hf1 : f < 1 := by have := Nat.lt_floor_add_one u; rw [hf, hn]; linarith
  have eq : w * a + u = w * a + n + f := by rw [hf]; ring
  rw [eq]
  have h1 := perSet_len (1 / (N : ℝ)) (by positivity) n (w * a) f hf0 hf1.le
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.2 hw0)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ hw0]
  set β : ℝ := 2 * (1 / N) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by
    rw [hβ, mul_one_div, div_le_one hN0]; exact hN2
  have rhs : (w : ℝ) * (2 * l / N + 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * w))
      = u * β + β * (1 - β) := by
    rw [hu, hβ]; field_simp
  rw [rhs]
  have hun : u = n + f := by rw [hf]; ring
  rw [hun]
  rcases le_total f β with c | c
  · rw [min_eq_left c]
    nlinarith [mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 hβ1),
      mul_nonneg (sub_nonneg.2 c) hβ0, mul_nonneg hβ0 (sub_nonneg.2 hβ1)]
  · rw [min_eq_right c]
    nlinarith [mul_nonneg (sub_nonneg.2 c) hβ0]

end J8
