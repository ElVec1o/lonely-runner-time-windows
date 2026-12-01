/- J(8): the final theorem, in the terms of `J9.JAt`. -/
import LRSpectrumFull.J8.CertAll
import LRSpectrumFull.J8.Seven
import LRSpectrumFull.J9.AllK

set_option autoImplicit false

namespace J8

open Filter LRSpectrumFull

/-- Eventually in `N`, no set of at most eight positive speeds covers the window. -/
theorem J8_no_cover :
    ∀ᶠ N : ℕ in atTop, ∀ W : Finset ℕ, W.card ≤ 8 → (∀ w ∈ W, 0 < w) → ¬ Covers N W :=
  J8_of_certs certSA sevenSB

/-- **J(8, m) holds for every sufficiently large `m`.**  The threshold `m0` is not effective. -/
theorem J8_main :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ w : Fin 8 → ℕ, (∀ i, 0 < w i) →
      LRSpectrumFull.J9.JAt 8 m w := by
  obtain ⟨N0, h⟩ := eventually_atTop.1 J8_no_cover
  refine ⟨N0, fun m hm w hw => ?_⟩
  have nc := h (m + 9) (by omega) (Finset.univ.image w)
    (Finset.card_image_le.trans (by simp))
    (fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hw i)
  unfold Covers at nc
  push Not at nc
  obtain ⟨t, ht, good⟩ := nc
  have e1 : (((m + 9 : ℕ)) : ℝ) = (m : ℝ) + ((8 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : ((((m + 9 : ℕ)) : ℝ) - 1) / (((((m + 9 : ℕ)) : ℝ) - 9) * ((m + 9 : ℕ) : ℝ))
      = ((m : ℝ) + ((8 : ℕ) : ℝ)) / ((m : ℝ) * ((m : ℝ) + ((8 : ℕ) : ℝ) + 1)) := by
    congr 1
    · push_cast; ring
    · push_cast; ring
  refine ⟨t, ?_, ?_, fun i => ?_⟩
  · rw [← e1]; exact ht.1
  · rw [← e2]; exact ht.2
  · rw [← e1]
    have := good (w i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact not_lt.1 this

end J8
