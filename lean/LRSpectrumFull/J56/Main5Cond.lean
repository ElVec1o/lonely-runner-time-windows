/- J(5) assembled from the hand part (`m ≥ 104`) and the finite part (hypothesis here), and the
written-out statement with its equivalence with `J9.JStatement 5`. -/
import LRSpectrumFull.J56.Hand5C
import LRSpectrumFull.J56.Reduce

namespace LRSpectrumFull.J56

open LRSpectrumFull

/-- **J(5)** written out. -/
def J5Statement : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ a b c d e : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
    ∃ t : ℝ, 1 / ((m : ℝ) + 6) ≤ t ∧ t ≤ ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) ∧
      1 / ((m : ℝ) + 6) ≤ nearestIntDist ((a : ℝ) * t) ∧
      1 / ((m : ℝ) + 6) ≤ nearestIntDist ((b : ℝ) * t) ∧
      1 / ((m : ℝ) + 6) ≤ nearestIntDist ((c : ℝ) * t) ∧
      1 / ((m : ℝ) + 6) ≤ nearestIntDist ((d : ℝ) * t) ∧
      1 / ((m : ℝ) + 6) ≤ nearestIntDist ((e : ℝ) * t)

theorem JStatement_five_iff : J9.JStatement 5 ↔ J5Statement := by
  have e1 : ∀ m : ℝ, m + 5 + 1 = m + 6 := fun m => by ring
  unfold J9.JStatement J9.JAt J5Statement
  simp only [Nat.cast_ofNat, e1]
  constructor
  · intro h m hm a b c d e ha hb hc hd he
    obtain ⟨t, t1, t2, g⟩ := h m hm ![a, b, c, d, e] (by
      intro i; fin_cases i <;> assumption)
    exact ⟨t, t1, t2, g 0, g 1, g 2, g 3, g 4⟩
  · intro h m hm w hw
    obtain ⟨t, t1, t2, ga, gb, gc, gd, ge⟩ :=
      h m hm (w 0) (w 1) (w 2) (w 3) (w 4) (hw 0) (hw 1) (hw 2) (hw 3) (hw 4)
    refine ⟨t, t1, t2, fun i => ?_⟩
    fin_cases i <;> assumption

/-- J(5) for every `m ≥ 104`, unconditional. -/
theorem J5_at_large (m : ℕ) (hm : 104 ≤ m) (w : Fin 5 → ℕ) (hw : ∀ i, 0 < w i) :
    J9.JAt 5 m w :=
  jat_of_finOK (by omega) (finOK5_large m hm) w hw

/-- J(5), conditional on the finite check `5 ≤ m ≤ 103`. -/
theorem J5_of_fin (h : ∀ m, 5 ≤ m → m ≤ 103 → FinOK 5 m) : J9.JStatement 5 := by
  intro m hm w hw
  rcases le_or_gt m 103 with h1 | h1
  · exact jat_of_finOK (by omega) (h m hm h1) w hw
  · exact J5_at_large m (by omega) w hw

end LRSpectrumFull.J56
