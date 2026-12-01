/- The reduction J(3) → `ML ([m] ∪ {a,b,c}) ≥ 1/(m+4)`. -/
import LRSpectrumFull.J3.Basic
import LRSpectrumFull.MaxLoneliness

namespace LRSpectrumFull.J3

/-- J(3) gives the bound for every speed vector whose entries lie in `[1,m] ∪ {a,b,c}`. -/
theorem ML_ge_of_J3 (H : J3Statement) {k : ℕ} (v : Fin (k + 1) → ℤ) {m a b c : ℕ}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ v i = a ∨ v i = b ∨ v i = c) :
    1 / ((m : ℝ) + 4) ≤ ML v := by
  obtain ⟨t, hlo, hhi, ga, gb, gc⟩ := H m hm a b c ha hb hc
  refine le_trans (le_gap v t _ fun i => ?_) (le_csSup (bddAbove_range_gap v) ⟨t, rfl⟩)
  rcases hv i with ⟨h1, h2⟩ | h | h | h
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, v i = j := ⟨(v i).toNat, by omega⟩
    have g := lemma1 (m := m) (j := j) (by omega) (by omega) (by omega) (t := t) ⟨hlo, hhi⟩
    have := le_nid_of_good (by omega : 0 < m + 4) g
    rw [cast_N] at this
    rw [hj, Int.cast_natCast]; exact this
  · rw [h, Int.cast_natCast]; exact ga
  · rw [h, Int.cast_natCast]; exact gb
  · rw [h, Int.cast_natCast]; exact gc

/-- The speed vector `(1, 2, …, m, a, b, c)`. -/
def speeds (m a b c : ℕ) : Fin (m + 2 + 1) → ℤ := fun i =>
  if i.val < m then (i.val : ℤ) + 1 else if i.val = m then (a : ℤ)
  else if i.val = m + 1 then (b : ℤ) else (c : ℤ)

theorem speeds_cases (m a b c : ℕ) (i : Fin (m + 2 + 1)) :
    (1 ≤ speeds m a b c i ∧ speeds m a b c i ≤ (m : ℤ)) ∨ speeds m a b c i = a ∨
      speeds m a b c i = b ∨ speeds m a b c i = c := by
  unfold speeds
  split_ifs with h1 h2 h3
  · left; omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem ML_speeds_of_J3 (H : J3Statement) {m a b c : ℕ} (hm : 3 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : 1 / ((m : ℝ) + 4) ≤ ML (speeds m a b c) :=
  ML_ge_of_J3 H _ hm ha hb hc (speeds_cases m a b c)

end LRSpectrumFull.J3
