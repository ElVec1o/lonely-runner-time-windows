/- Axiom audit, non-vacuity instances and negative controls for the sharpened Theorem K. -/
import LRSpectrumFull.ThmK.K1b

namespace LRSpectrumFull.ThmK

open LRSpectrumFull.J3 MeasureTheory Set

/-! ### Non-vacuity -/

/-- Speeds `1..18` together with `20` (the pivot level `N` itself). -/
example : (1 : ℝ) / 20 ≤ ML (speeds 18 1 (fun _ => 20)) := by
  have := ML_speeds2 (m := 18) (k := 1) (by norm_num)
    (fun q h _ => by have := phi1 (q := q) h; omega) (fun _ => 20) (fun _ => by norm_num)
  norm_num at this ⊢; exact this

example (a : Fin 2 → ℕ) (ha : ∀ j, 0 < a j) :
    1 / (((60 : ℕ) : ℝ) + (2 : ℕ) + 1) ≤ ML (speeds 60 2 a) :=
  ML_speeds2 (by norm_num) (fun q h _ => by have := phi2 (q := q) h; omega) a ha

example (a : Fin 3 → ℕ) (ha : ∀ j, 0 < a j) :
    1 / (((90 : ℕ) : ℝ) + (3 : ℕ) + 1) ≤ ML (speeds 90 3 a) :=
  ML_speeds2 (by norm_num) (fun q h _ => by have := phi3 (q := q) h; omega) a ha

/-- Elementary thresholds `98, 512, 1250`. -/
example (m : ℕ) (hm : 98 ≤ m) (a : Fin 1 → ℕ) (ha : ∀ j, 0 < a j) :
    1 / ((m : ℝ) + (1 : ℕ) + 1) ≤ ML (speeds m 1 a) := K1b_ML (by omega) (by omega) a ha
example (m : ℕ) (hm : 512 ≤ m) (a : Fin 2 → ℕ) (ha : ∀ j, 0 < a j) :
    1 / ((m : ℝ) + (2 : ℕ) + 1) ≤ ML (speeds m 2 a) := K1b_ML (by omega) (by omega) a ha
example (m : ℕ) (hm : 1250 ≤ m) (a : Fin 3 → ℕ) (ha : ∀ j, 0 < a j) :
    1 / ((m : ℝ) + (3 : ℕ) + 1) ≤ ML (speeds m 3 a) := K1b_ML (by omega) (by omega) a ha

/-! ### Negative controls -/

/-- The thresholds `18, 60, 90` cannot be lowered by one for this totient hypothesis. -/
example : ¬ (9 * 1 ≤ Nat.totient 18 + 1) ∧ ¬ (9 * 2 ≤ Nat.totient 60 + 1) ∧
    ¬ (9 * 3 ≤ Nat.totient 90 + 1) := by decide +kernel

/-- The hypothesis `q ∣ w → 1 ≤ N w ρ` of the spoil bound is needed: with `q = w = 7`,
`N = 8`, `ρ = 0`, `R = 1/112` two units already exceed `2 q R / N`. -/
theorem control_spoil :
    ¬ ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal (2 * 7 * (1 / 112) / 8) ∧
      ∀ a ∈ ({1, 2} : Finset ℕ), ∀ t ∈ Icc ((a : ℝ) / 7 + 0) (a / 7 + 1 / 112),
        ¬ Good 8 (7 * t) → t ∈ S := by
  rintro ⟨S, hv, hS⟩
  have hsub : ∀ a ∈ ({1, 2} : Finset ℕ), Ioc ((a : ℝ) / 7) (a / 7 + 1 / 112) ⊆ S := by
    intro a ha t ht
    refine hS a ha t ⟨by have := ht.1; linarith, ht.2⟩ ?_
    rintro ⟨z, h1, h2⟩
    have l : (a : ℝ) < 7 * t := by have := ht.1; linarith
    have u : 7 * t ≤ a + 1 / 16 := by have := ht.2; linarith
    push_cast at h1 h2
    have c1 : (z : ℝ) < ((a : ℤ) : ℝ) + 1 := by push_cast; linarith
    have c2 : ((a : ℤ) : ℝ) < (z : ℝ) + 1 := by push_cast; linarith
    have d1 : z < (a : ℤ) + 1 := by exact_mod_cast c1
    have d2 : (a : ℤ) < z + 1 := by exact_mod_cast c2
    have e : z = (a : ℤ) := by omega
    rw [e] at h1
    push_cast at h1
    linarith
  have hu : Ioc ((1 : ℝ) / 7) (1 / 7 + 1 / 112) ∪ Ioc (2 / 7) (2 / 7 + 1 / 112) ⊆ S := by
    refine union_subset ?_ ?_
    · simpa using hsub 1 (by simp)
    · simpa using hsub 2 (by simp)
  have h := le_trans (measure_mono (μ := volume) hu) hv
  rw [measure_union (by
    rw [Set.disjoint_left]
    intro t a b
    have h1 := a.2
    have h2 := b.1
    linarith) measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  norm_num at h

#print axioms spoil
#print axioms sum_bumps
#print axioms propG2
#print axioms theoremK2_safe
#print axioms theoremK2_good
#print axioms theoremK2
#print axioms ML_ge2
#print axioms ML_speeds2
#print axioms lrc_union2
#print axioms totient_large2
#print axioms K1b_ML
#print axioms K1b_lrc_union
#print axioms phi1
#print axioms phi2
#print axioms phi3
#print axioms one_extra
#print axioms two_extra
#print axioms three_extra
#print axioms control_spoil

end LRSpectrumFull.ThmK
