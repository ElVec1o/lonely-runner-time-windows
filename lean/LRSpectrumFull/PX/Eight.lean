/- Two thresholds with `K₊ = 8`, using `J(8, m)` for all large `m` (J8.tex, Corollary
`cor:main`). -/
import LRSpectrumFull.PX.Six
import LRSpectrumFull.J8.Main

namespace LRSpectrumFull.PX

open LRSpectrumFull.J9

theorem evHolds_eight : EvHolds 8 := by
  obtain ⟨m0, h⟩ := J8.J8_main
  exact ⟨m0, h⟩

/-- **Corollary (Two thresholds)** with `K₊ = 8` and `9 ≤ K₋ ≤ 35`, written out. -/
theorem two_thresholds_eight :
    ∃ Kp Km : ℕ, Kp = 8 ∧ 9 ≤ Km ∧ Km ≤ 35 ∧
      (∀ k : ℕ, 1 ≤ k →
        ((∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w) ↔ k ≤ Kp)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ((∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ¬ ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w) ↔ Km ≤ k)) := by
  obtain ⟨Kp, Km, _, p8, lt, m35, hp, hm⟩ := two_thresholds_six
  have e : 8 ≤ Kp := (hp 8 (by norm_num)).1 evHolds_eight
  exact ⟨Kp, Km, by omega, by omega, m35, hp, hm⟩

/-- The same in the form of J8.tex, Corollary `cor:main`: the set `E` of `k ≥ 1` for which
`J(k, m)` holds for all large `m` is `{1, ..., 8}`, and the least element of the set `F` of
`k ≥ 1` for which `J(k, m)` fails for all large `m` lies in `[9, 35]`. -/
theorem thresholds_sets :
    {k : ℕ | 1 ≤ k ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w} = Set.Icc 1 8 ∧
    ∃ Km : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ¬ ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w} Km ∧ 9 ≤ Km ∧ Km ≤ 35 := by
  obtain ⟨Kp, Km, e, k9, k35, hp, hm⟩ := two_thresholds_eight
  refine ⟨?_, Km, ⟨⟨by omega, (hm Km (by omega)).2 le_rfl⟩, ?_⟩, k9, k35⟩
  · ext k
    constructor
    · rintro ⟨k1, h⟩
      exact ⟨k1, e ▸ (hp k k1).1 h⟩
    · rintro ⟨k1, k8⟩
      exact ⟨k1, (hp k k1).2 (e ▸ k8)⟩
  · rintro k ⟨k1, h⟩
    exact (hm k k1).1 h

end LRSpectrumFull.PX
