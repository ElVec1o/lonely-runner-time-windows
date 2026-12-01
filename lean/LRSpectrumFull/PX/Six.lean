/- Two thresholds with the lower bound raised to 6, using `J(6)`. -/
import LRSpectrumFull.PX.Two
import LRSpectrumFull.J6.Main6

namespace LRSpectrumFull.PX

open LRSpectrumFull.J9

/-- **Corollary (Two thresholds)** with `6 ≤ K₊`. -/
theorem two_thresholds_six :
    ∃ Kp Km : ℕ, 6 ≤ Kp ∧ Kp ≤ 8 ∧ Kp < Km ∧ Km ≤ 35 ∧
      (∀ k : ℕ, 1 ≤ k →
        ((∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w) ↔ k ≤ Kp)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ((∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ¬ ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w) ↔ Km ≤ k)) := by
  obtain ⟨Kp, Km, _, p8, lt, m35, hp, hm⟩ := two_thresholds
  have p6 : 6 ≤ Kp :=
    (hp 6 (by norm_num)).1 ⟨6, fun m h w hw => J6.J6 m h w hw⟩
  exact ⟨Kp, Km, p6, p8, lt, m35, hp, hm⟩

end LRSpectrumFull.PX

#print axioms LRSpectrumFull.PX.two_thresholds_six
