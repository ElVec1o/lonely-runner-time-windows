/- **J(3)**, hypothesis-free, and the corollary `ML ([m] ∪ {a,b,c}) ≥ 1/(m+4)`, `m ≥ 3`. -/
import LRSpectrumFull.J3.CaseOne
import LRSpectrumFull.J3.Corollary
import LRSpectrumFull.J3.Fin03
import LRSpectrumFull.J3.FinA
import LRSpectrumFull.J3.FinB
import LRSpectrumFull.J3.FinC
import LRSpectrumFull.J3.FinD

namespace LRSpectrumFull.J3

theorem checkM_all (m : ℕ) (h1 : 3 ≤ m) (h2 : m ≤ 25) : checkM m = true := by
  interval_cases m
  exacts [checkM_3, checkM_4, checkM_5, checkM_6, checkM_7, checkM_8, checkM_9, checkM_10,
    checkM_11, checkM_12, checkM_13, checkM_14, checkM_15, checkM_16, checkM_17, checkM_18,
    checkM_19, checkM_20, checkM_21, checkM_22, checkM_23, checkM_24, checkM_25]

theorem Wit.swap12 {m a b c : ℕ} (h : Wit m a b c) : Wit m b a c := by
  obtain ⟨t, hI, ha, hb, hc⟩ := h
  exact ⟨t, hI, hb, ha, hc⟩

theorem Wit.swap23 {m a b c : ℕ} (h : Wit m a b c) : Wit m a c b := by
  obtain ⟨t, hI, ha, hb, hc⟩ := h
  exact ⟨t, hI, ha, hc, hb⟩

/-- The finite range `3 ≤ m ≤ 25`, speeds `≥ m+1` in any order. -/
theorem wit_small {m a b c : ℕ} (h1 : 3 ≤ m) (h2 : m ≤ 25) (ha : m + 1 ≤ a)
    (hb : m + 1 ≤ b) (hc : m + 1 ≤ c) : Wit m a b c := by
  have S : ∀ x y z, m + 1 ≤ x → x ≤ y → y ≤ z → Wit m x y z := fun x y z p q r =>
    wit_sorted_of_check h1 (checkM_all m h1 h2) p q r
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | exact S a b c ha (by omega) (by omega)
    | exact (S a c b ha (by omega) (by omega)).swap23
    | exact (S b a c hb (by omega) (by omega)).swap12
    | exact (S b c a hb (by omega) (by omega)).swap23.swap12
    | exact (S c a b hc (by omega) (by omega)).swap12.swap23
    | exact (S c b a hc (by omega) (by omega)).swap12.swap23.swap12

/-- The range `m ≥ 26` (no computation), speeds `≥ m+1`. -/
theorem wit_large {m a b c : ℕ} (hm : 26 ≤ m) (ha : m + 1 ≤ a) (hb : m + 1 ≤ b)
    (hc : m + 1 ≤ c) : Wit m a b c := by
  have h3 : 3 ≤ m := by omega
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  by_cases Sa : 3 * a ≤ m * (m + 2) <;> by_cases Sb : 3 * b ≤ m * (m + 2) <;>
    by_cases Sc : 3 * c ≤ m * (m + 2)
  · exact caseOne h3 a0 b0 c0 Sa Sb
  · exact caseOne h3 a0 b0 c0 Sa Sb
  · exact (caseOne h3 a0 c0 b0 Sa Sc).swap23
  · exact caseTwo hm ha Sa (not_le.1 Sb) (not_le.1 Sc)
  · exact (caseOne h3 b0 c0 a0 Sb Sc).swap23.swap12
  · exact (caseTwo hm hb Sb (not_le.1 Sa) (not_le.1 Sc)).swap12
  · exact (caseTwo hm hc Sc (not_le.1 Sa) (not_le.1 Sb)).swap12.swap23
  · exact caseThree (by omega) (not_le.1 Sa) (not_le.1 Sb) (not_le.1 Sc)

/-- J(3) in `Good` form. -/
theorem wit_all {m a b c : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Wit m a b c := by
  -- replace speeds `≤ m` (harmless on the interval, Lemma 1) by `m+1`
  have W : Wit m (max a (m + 1)) (max b (m + 1)) (max c (m + 1)) := by
    rcases le_or_gt m 25 with h | h
    · exact wit_small hm h (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    · exact wit_large h (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨t, hI, ga, gb, gc⟩ := W
  have back : ∀ w, 0 < w → Good (m + 4) ((max w (m + 1) : ℕ) * t) → Good (m + 4) (w * t) := by
    intro w hw g
    rcases le_or_gt w m with h | h
    · exact lemma1 (by omega) hw h hI
    · rwa [max_eq_left (by omega : m + 1 ≤ w)] at g
  exact ⟨t, hI, back a ha ga, back b hb gb, back c hc gc⟩

/-- **J(3)**, no hypotheses. -/
theorem J3 : J3Statement := by
  intro m hm a b c ha hb hc
  obtain ⟨t, ⟨h1, h2⟩, ga, gb, gc⟩ := wit_all hm ha hb hc
  have f : ∀ x : ℝ, Good (m + 4) x → 1 / ((m : ℝ) + 4) ≤ nearestIntDist x := by
    intro x g
    have := le_nid_of_good (by omega : 0 < m + 4) g
    rwa [cast_N] at this
  exact ⟨t, h1, h2, f _ ga, f _ gb, f _ gc⟩

/-- **Corollary**: `ML ≥ 1/(m+4)` for every vector with entries in `[1,m] ∪ {a,b,c}`. -/
theorem ML_ge {k : ℕ} (v : Fin (k + 1) → ℤ) {m a b c : ℕ}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ v i = a ∨ v i = b ∨ v i = c) :
    1 / ((m : ℝ) + 4) ≤ ML v :=
  ML_ge_of_J3 J3 v hm ha hb hc hv

/-- **Corollary** for the vector `(1, …, m, a, b, c)` of `m+3` speeds. -/
theorem ML_speeds {m a b c : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / ((m : ℝ) + 4) ≤ ML (speeds m a b c) :=
  ML_speeds_of_J3 J3 hm ha hb hc

end LRSpectrumFull.J3
