/- General `k`: the finite form (all speeds `≥ m+1`) implies J(k) at `m`. -/
import LRSpectrumFull.J56.Check
import LRSpectrumFull.J9.AllK

namespace LRSpectrumFull.J56

open LRSpectrumFull LRSpectrumFull.J3

/-- Every speed `1 ≤ j ≤ m` is good on the whole window. -/
theorem low_speed {k m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hjm : j ≤ m) {t : ℝ}
    (h1 : 1 / ((m : ℝ) + k + 1) ≤ t)
    (h2 : t ≤ ((m : ℝ) + k) / ((m : ℝ) * ((m : ℝ) + k + 1))) :
    Good (m + k + 1) ((j : ℝ) * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjmr : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have e : ((m + k + 1 : ℕ) : ℝ) = (m : ℝ) + k + 1 := by push_cast; ring
  have ht0 : 0 ≤ t := le_trans (by positivity) h1
  refine ⟨0, ?_, ?_⟩
  · rw [e, Int.cast_zero, zero_add]
    calc 1 / ((m : ℝ) + k + 1) ≤ t := h1
      _ = 1 * t := (one_mul t).symm
      _ ≤ j * t := mul_le_mul_of_nonneg_right hjr ht0
  · rw [e, Int.cast_zero, zero_add]
    calc (j : ℝ) * t ≤ m * (((m : ℝ) + k) / ((m : ℝ) * ((m : ℝ) + k + 1))) :=
          mul_le_mul hjmr h2 ht0 hmr.le
      _ = 1 - 1 / ((m : ℝ) + k + 1) := by field_simp; ring

theorem jat_of_finOK {k m : ℕ} (hm : 0 < m) (h : FinOK k m) (w : Fin k → ℕ)
    (hw : ∀ i, 0 < w i) : J9.JAt k m w := by
  set v : Fin k → ℕ := fun i => if w i ≤ m then m + 1 else w i with hv
  obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := h (List.ofFn v) (by simp) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp only [hv]; split <;> omega)
  rw [window, List.mem_singleton] at hI
  subst hI
  obtain ⟨t1, t2⟩ := ht
  simp only [Iv.lo, Iv.hi] at t1 t2
  have a : 1 / ((m : ℝ) + k + 1) ≤ t := by
    have e : (((1 : ℕ)) : ℝ) / (((m + k + 1 : ℕ)) : ℝ) = 1 / ((m : ℝ) + k + 1) := by
      push_cast; ring
    rw [← e]; exact t1
  have b : t ≤ ((m : ℝ) + k) / ((m : ℝ) * ((m : ℝ) + k + 1)) := by
    have e : (((m + k : ℕ)) : ℝ) / (((m * (m + k + 1) : ℕ)) : ℝ)
        = ((m : ℝ) + k) / ((m : ℝ) * ((m : ℝ) + k + 1)) := by
      push_cast; ring
    rw [← e]; exact t2
  refine ⟨t, a, b, fun i => ?_⟩
  have g : Good (m + k + 1) ((w i : ℝ) * t) := by
    by_cases hi : w i ≤ m
    · exact low_speed hm (hw i) hi a b
    · have := hg (v i) (List.mem_ofFn.2 ⟨i, rfl⟩)
      simpa only [hv, if_neg hi] using this
  have := le_nid_of_good (N := m + k + 1) (by omega) g
  have e : ((m + k + 1 : ℕ) : ℝ) = (m : ℝ) + k + 1 := by push_cast; ring
  rwa [e] at this

end LRSpectrumFull.J56
