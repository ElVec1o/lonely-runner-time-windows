/- **J(k) windows fail for every large `m`**, `k ≥ 35`.

For `N ≥ 731`, `35 ≤ k`, `2k+2 ≤ N`, `m = N-k-1`, there are `k` distinct speeds `> m`
covering the closed window `[1/N, (N-1)/(mN)]`.  The case `k = 35` is the certificate
(`AllM.All`); larger `k` follows by the padding lemma `J9.cover_pad`. -/
import LRSpectrumFull.AllM.All
import LRSpectrumFull.J9.AllK

namespace LRSpectrumFull.AllM

open LRSpectrumFull.J3 LRSpectrumFull.J9

/-- Exactly 35 distinct speeds. -/
theorem cover35 (N : ℕ) (hN : 731 ≤ N) :
    ∃ W : Finset ℕ, W.card = 35 ∧ (∀ w ∈ W, N - 36 < w) ∧ Covers N (N - 36) W := by
  obtain ⟨W, hcard, hgt, hc⟩ := good35 N hN
  have hs : W ⊆ W ∪ Finset.Ioc (N - 36) (N - 36 + 35) := Finset.subset_union_left
  have hbig : 35 ≤ (W ∪ Finset.Ioc (N - 36) (N - 36 + 35)).card := by
    refine le_trans ?_ (Finset.card_le_card Finset.subset_union_right)
    rw [Nat.card_Ioc]; omega
  obtain ⟨V, hWV, hVt, hV⟩ := Finset.exists_subsuperset_card_eq hs hcard hbig
  refine ⟨V, hV, fun w hw => ?_, fun t h1 h2 => ?_⟩
  · rcases Finset.mem_union.1 (hVt hw) with h | h
    · exact hgt w h
    · exact (Finset.mem_Ioc.1 h).1
  · obtain ⟨w, hw, h⟩ := hc t h1 h2
    exact ⟨w, hWV hw, h⟩

/-- **Main theorem, cover form.** -/
theorem cover_allm (N k : ℕ) (hN : 731 ≤ N) (hk : 35 ≤ k) (h2 : 2 * k + 2 ≤ N) :
    ∃ W : Finset ℕ, W.card = k ∧ (∀ w ∈ W, N - k - 1 < w) ∧ Covers N (N - k - 1) W := by
  induction k, hk using Nat.le_induction with
  | base =>
    have e : N - 35 - 1 = N - 36 := by omega
    rw [e]; exact cover35 N hN
  | succ j hj ih =>
    obtain ⟨W, hcard, hgt, hc⟩ := ih (by omega)
    have eN : (N - j - 1) + j + 1 = N := by omega
    have eN' : (N - j - 1 - 1) + (j + 1) + 1 = N := by omega
    have em : N - (j + 1) - 1 = N - j - 1 - 1 := by omega
    have p := cover_pad (m := N - j - 1) (k := j) (by omega) hcard hgt (by rw [eN]; exact hc)
    rw [eN'] at p
    rw [em]
    exact ⟨_, p.1, p.2.1, p.2.2⟩

/-- **J(k) fails**: for `k ≥ 35` and every `m ≥ max(k+1, 730-k)` there are `k` distinct
speeds above `m` for which the J(k) conclusion is false. -/
theorem J_fails_all_large_m (k m : ℕ) (hk : 35 ≤ k) (h1 : k + 1 ≤ m) (h2 : 730 - k ≤ m) :
    ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, m < w i) ∧ ¬ JAt k m w := by
  obtain ⟨W, hcard, hgt, hc⟩ := cover_allm (m + k + 1) k (by omega) hk (by omega)
  have e : m + k + 1 - k - 1 = m := by omega
  rw [e] at hgt hc
  exact tuple_of_cover hcard hgt hc

/-- The same with the bound written as a maximum. -/
theorem J_fails_max (k : ℕ) (hk : 35 ≤ k) : ∀ m : ℕ, max (k + 1) (730 - k) ≤ m →
    ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, m < w i) ∧ ¬ JAt k m w :=
  fun m hm => J_fails_all_large_m k m hk (le_trans (le_max_left _ _) hm)
    (le_trans (le_max_right _ _) hm)

/-- `k = 35`: every `m ≥ 695`. -/
theorem J35_fails (m : ℕ) (hm : 695 ≤ m) :
    ∃ w : Fin 35 → ℕ, Function.Injective w ∧ (∀ i, m < w i) ∧ ¬ JAt 35 m w :=
  J_fails_all_large_m 35 m le_rfl (by omega) (by omega)

/-- `k ≥ 365`: every `m ≥ k+1` (all of the J(k) range `m ≥ k` except `m = k`). -/
theorem J_fails_every_m (k m : ℕ) (hk : 365 ≤ k) (hm : k + 1 ≤ m) :
    ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, m < w i) ∧ ¬ JAt k m w :=
  J_fails_all_large_m k m (by omega) hm (by omega)

end LRSpectrumFull.AllM
