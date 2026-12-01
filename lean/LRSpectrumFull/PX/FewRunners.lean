/- Corollary `cor:allm`, conditional on the published / announced results on few speeds,
taken as explicit hypotheses. -/
import LRSpectrumFull.ThmKLog.SmallK

namespace LRSpectrumFull.PX

/-- The Lonely Runner Conjecture for `n` distinct positive integer speeds (`n+1` runners).
Used only as a hypothesis. -/
def LRCSpeeds (n : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card = n → (∀ v ∈ V, 0 < v) →
    ∃ t : ℝ, ∀ v ∈ V, 1 / ((n : ℝ) + 1) ≤ nearestIntDist ((v : ℝ) * t)

theorem concl_of_speeds (m : ℕ) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    (h : LRCSpeeds (Finset.Icc 1 m ∪ W).card) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  h _ rfl (fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact (Finset.mem_Icc.1 h).1
    · exact hpos v h)

theorem card_union_outside (m : ℕ) (W : Finset ℕ) :
    (Finset.Icc 1 m ∪ W).card = m + (W \ Finset.Icc 1 m).card := by
  rw [← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint Finset.disjoint_sdiff, Nat.card_Icc]
  omega

/-- **Corollary, `m ≥ 4`**: only the case of nine speeds is assumed. -/
theorem cor_allm_four (h9 : LRCSpeeds 9) (m : ℕ) (hm : 4 ≤ m) (W : Finset ℕ)
    (hpos : ∀ w ∈ W, 0 < w) (h5 : W.card ≤ 5) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) := by
  have h : (W \ Finset.Icc 1 m).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
  by_cases c : (W \ Finset.Icc 1 m).card ≤ m
  · exact ThmKLog.lrc_union_outside m (by omega) W hpos (le_trans h h5) c
  refine concl_of_speeds m W hpos ?_
  have e : (Finset.Icc 1 m ∪ W).card = 9 := by
    rw [card_union_outside]; omega
  rw [e]; exact h9

/-- **Corollary, every `m ≥ 1`**: all the cases of `3` to `9` speeds that the proof uses. -/
theorem cor_allm (h3 : LRCSpeeds 3) (h4 : LRCSpeeds 4) (h5' : LRCSpeeds 5) (h6 : LRCSpeeds 6)
    (h7 : LRCSpeeds 7) (h8 : LRCSpeeds 8) (h9 : LRCSpeeds 9) (m : ℕ) (hm : 1 ≤ m)
    (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w) (h5 : W.card ≤ 5) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) := by
  by_cases hm4 : 4 ≤ m
  · exact cor_allm_four h9 m hm4 W hpos h5
  have h : (W \ Finset.Icc 1 m).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
  by_cases c : (W \ Finset.Icc 1 m).card ≤ m
  · exact ThmKLog.lrc_union_outside m hm W hpos (le_trans h h5) c
  refine concl_of_speeds m W hpos ?_
  have e := card_union_outside m W
  have lo : 3 ≤ (Finset.Icc 1 m ∪ W).card := by omega
  have hi : (Finset.Icc 1 m ∪ W).card ≤ 8 := by omega
  generalize (Finset.Icc 1 m ∪ W).card = n at lo hi ⊢
  have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end LRSpectrumFull.PX
