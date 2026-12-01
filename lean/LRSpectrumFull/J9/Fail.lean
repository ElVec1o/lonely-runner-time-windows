/- **J(9) is false**: counterexample at `m = 259` (`N = 269`).  The window
`[1/269, 268/(259·269)]` is covered by twelve open bad intervals of the nine speeds.
LRC itself holds for `[1,259] ∪ W` (Theorem K2). -/
import LRSpectrumFull.J3.Basic
import LRSpectrumFull.ThmK.Main2

namespace LRSpectrumFull.J9

open LRSpectrumFull.J3

/-- **J(9)**, same shape as `J3.J3Statement`, with nine speeds. -/
def J9Statement : Prop :=
  ∀ m : ℕ, 9 ≤ m → ∀ w : Fin 9 → ℕ, (∀ i, 0 < w i) →
    ∃ t : ℝ, 1 / ((m : ℝ) + 10) ≤ t ∧ t ≤ ((m : ℝ) + 9) / ((m : ℝ) * ((m : ℝ) + 10)) ∧
      ∀ i, 1 / ((m : ℝ) + 10) ≤ nearestIntDist ((w i : ℝ) * t)

/-- The nine speeds of the counterexample. -/
def W9 : Fin 9 → ℕ := ![261, 262, 263, 264, 266, 268, 7801, 9879, 13780]

theorem W9_injective : Function.Injective W9 := by decide

theorem W9_gt : ∀ i, 259 < W9 i := by decide

theorem nid_lt_of_near {x : ℝ} (a : ℤ) (h1 : (a : ℝ) - 1 / 269 < x)
    (h2 : x < (a : ℝ) + 1 / 269) : nearestIntDist x < 1 / 269 := by
  have e : nearestIntDist x = nearestIntDist (x - a) := by
    have := nearestIntDist_add_int (x - a) a
    rwa [sub_add_cancel] at this
  rw [e]
  unfold nearestIntDist
  rcases le_or_gt 0 (x - a) with h | h
  · have hf : Int.fract (x - a) = x - a := Int.fract_eq_self.2 ⟨h, by linarith⟩
    rw [hf]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have hf : Int.fract (x - a) = x - a + 1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [hf]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- Speed `W9 i = w` is bad on the open interval `((269a-1)/(269w), (269a+1)/(269w))`. -/
theorem bad (i : Fin 9) (w a : ℕ) (hw : W9 i = w) {t : ℝ}
    (h1 : 269 * (a : ℝ) - 1 < t * (269 * w)) (h2 : t * (269 * w) < 269 * (a : ℝ) + 1) :
    ∃ i, nearestIntDist ((W9 i : ℝ) * t) < 1 / 269 := by
  refine ⟨i, ?_⟩
  rw [hw]
  refine nid_lt_of_near (a : ℤ) ?_ ?_
  · rw [Int.cast_natCast]; linarith
  · rw [Int.cast_natCast]; linarith

/-- **The explicit lemma at `m = 259`**: every `t ∈ [1/269, 268/(259·269)]` has a speed of
`W9` at distance `< 1/269` from the integers. -/
theorem cover259 {t : ℝ} (hlo : 1 / 269 ≤ t) (hhi : t ≤ 268 / (259 * 269)) :
    ∃ i, nearestIntDist ((W9 i : ℝ) * t) < 1 / 269 := by
  by_cases c1 : t < 7802/2098469
  · refine bad 6 7801 29 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c1 := not_lt.1 c1
  by_cases c2 : t < 270/72092
  · refine bad 5 268 1 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c2 := not_lt.1 c2
  by_cases c3 : t < 9954/2657451
  · refine bad 7 9879 37 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c3 := not_lt.1 c3
  by_cases c4 : t < 270/71554
  · refine bad 4 266 1 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c4 := not_lt.1 c4
  by_cases c5 : t < 13989/3706820
  · refine bad 8 13780 52 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c5 := not_lt.1 c5
  by_cases c6 : t < 270/71016
  · refine bad 3 264 1 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c6 := not_lt.1 c6
  by_cases c7 : t < 270/70747
  · refine bad 2 263 1 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c7 := not_lt.1 c7
  by_cases c8 : t < 270/70478
  · refine bad 1 262 1 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c8 := not_lt.1 c8
  by_cases c9 : t < 270/70209
  · refine bad 0 261 1 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c9 := not_lt.1 c9
  by_cases c10 : t < 8071/2098469
  · refine bad 6 7801 30 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c10 := not_lt.1 c10
  by_cases c11 : t < 14258/3706820
  · refine bad 8 13780 53 rfl ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  replace c11 := not_lt.1 c11
  have c12 : t < 10223/2657451 := lt_of_le_of_lt hhi (by norm_num)
  refine bad 7 9879 38 rfl ?_ ?_
  · push_cast; linarith
  · push_cast; linarith

/-- The failure of the J(9) conclusion at `m = 259`, speeds `W9`. -/
theorem no_witness259 :
    ¬ ∃ t : ℝ, 1 / (((259 : ℕ) : ℝ) + 10) ≤ t ∧
      t ≤ (((259 : ℕ) : ℝ) + 9) / (((259 : ℕ) : ℝ) * (((259 : ℕ) : ℝ) + 10)) ∧
      ∀ i, 1 / (((259 : ℕ) : ℝ) + 10) ≤ nearestIntDist ((W9 i : ℝ) * t) := by
  rintro ⟨t, hlo, hhi, h⟩
  have e1 : ((259 : ℕ) : ℝ) + 10 = 269 := by norm_num
  have e2 : (((259 : ℕ) : ℝ) + 9) / (((259 : ℕ) : ℝ) * (((259 : ℕ) : ℝ) + 10))
      = 268 / (259 * 269) := by norm_num
  rw [e2] at hhi
  rw [e1] at hlo h
  obtain ⟨i, hi⟩ := cover259 hlo hhi
  exact absurd (h i) (not_le.2 hi)

/-- **J(9) is false.** -/
theorem not_J9 : ¬ J9Statement := fun h =>
  no_witness259 (h 259 (by norm_num) W9 (fun i => lt_trans (by norm_num) (W9_gt i)))

/-! ### LRC holds for `[1,259] ∪ W` -/

/-- The nine speeds as a set. -/
def W9set : Finset ℕ := Finset.univ.image W9

theorem W9set_eq : W9set = {261, 262, 263, 264, 266, 268, 7801, 9879, 13780} := by decide

theorem W9set_card : W9set.card = 9 := by
  rw [W9set, Finset.card_image_of_injective _ W9_injective]; rfl

theorem card_union259 : (Finset.Icc 1 259 ∪ W9set).card = 268 := by
  rw [Finset.card_union_of_disjoint, Nat.card_Icc, W9set_card]
  rw [Finset.disjoint_left]
  intro x hx hW
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hW
  exact absurd (Finset.mem_Icc.1 hx).2 (not_le.2 (W9_gt i))

theorem phi259 : ∀ q, 259 < q → q ≤ 259 + 9 → 9 * 9 ≤ q.totient + 1 := by
  intro q h1 h2
  interval_cases q <;> decide +kernel

/-- **LRC for `[1,259] ∪ W`** (268 distinct speeds, level `1/269`). -/
theorem lrc259 : ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 259 ∪ W9set,
    1 / 269 ≤ nearestIntDist (x * t) := by
  obtain ⟨t, h⟩ := ThmK.lrc_union2 (m := 259) (k := 9) (by norm_num) phi259 W9set
    W9set_card.le (fun w hw => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hw
      exact lt_trans (by norm_num) (W9_gt i))
  refine ⟨t, fun x hx => ?_⟩
  have := h x hx
  rw [card_union259] at this
  norm_num at this ⊢; exact this

/-! ### Negative controls: dropping a speed leaves a good point in the window -/

theorem good_ctl (q p z w : ℕ) {t : ℝ} (e : (w : ℝ) * t = (p : ℝ) / q) (hq : 0 < q)
    (h1 : (z * 269 + 1) * q ≤ p * 269) (h2 : p * 269 + q ≤ (z + 1) * 269 * q) :
    1 / 269 ≤ nearestIntDist ((w : ℝ) * t) := by
  have := le_nid_of_good (N := 269) (by norm_num) (good_of_nat (by norm_num) hq h1 h2)
  rw [e]; exact_mod_cast this

/-- Without `7801` the left endpoint `1/269` is good. -/
theorem control_without_7801 : ∃ t : ℝ, 1 / 269 ≤ t ∧ t ≤ 268 / (259 * 269) ∧
    ∀ i : Fin 9, i ≠ 6 → 1 / 269 ≤ nearestIntDist ((W9 i : ℝ) * t) := by
  refine ⟨1 / 269, le_refl _, by norm_num, fun i hi => ?_⟩
  refine good_ctl 269 (W9 i) (W9 i / 269) (W9 i) (by push_cast; ring) (by norm_num) ?_ ?_
  all_goals (revert i; decide)

/-- Without `13780` the interior point `270/(269·266)` is good. -/
theorem control_without_13780 : ∃ t : ℝ, 1 / 269 ≤ t ∧ t ≤ 268 / (259 * 269) ∧
    ∀ i : Fin 9, i ≠ 8 → 1 / 269 ≤ nearestIntDist ((W9 i : ℝ) * t) := by
  refine ⟨270 / 71554, by norm_num, by norm_num, fun i hi => ?_⟩
  refine good_ctl 71554 (W9 i * 270) (W9 i * 270 / 71554) (W9 i)
    (by push_cast; ring) (by norm_num) ?_ ?_
  all_goals (revert i; decide)

end LRSpectrumFull.J9
