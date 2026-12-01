/- **Padding**: adding the speed `m` turns a window cover for `(m, k)` into one for
`(m-1, k+1)` with the same `N = m + k + 1`, provided `m > k + 2`. -/
import LRSpectrumFull.J9.Family

namespace LRSpectrumFull.J9

/-- Raw form: the condition used is `N + 1 < 2 m`. -/
theorem cover_pad_raw {N m : ℕ} (hN : 2 ≤ N) (hm : 1 < m) (h2 : N + 1 < 2 * m) {W : Finset ℕ}
    (hc : Covers N m W) : Covers N (m - 1) (insert m W) := by
  intro t hlo hhi
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h2r : (N : ℝ) + 1 < 2 * m := by exact_mod_cast h2
  have em : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm.le, Nat.cast_one]
  rw [em] at hhi
  by_cases c : t ≤ ((N : ℝ) - 1) / ((m : ℝ) * (N : ℝ))
  · obtain ⟨w, hw, h⟩ := hc t hlo c
    exact ⟨w, Finset.mem_insert_of_mem hw, h⟩
  have c' : (N : ℝ) - 1 < t * ((m : ℝ) * N) :=
    (div_lt_iff₀ (mul_pos hm0 hN0)).1 (not_le.1 c)
  have hhi' : t * (((m : ℝ) - 1) * N) ≤ (N : ℝ) - 1 :=
    (le_div_iff₀ (mul_pos (by linarith) hN0)).1 hhi
  have a : (N : ℝ) * 1 - 1 < t * ((N : ℝ) * m) := by
    have e : t * ((N : ℝ) * m) = t * ((m : ℝ) * N) := by ring
    rw [e, mul_one]; exact c'
  have b : t * ((N : ℝ) * m) < (N : ℝ) * 1 + 1 := by
    refine lt_of_mul_lt_mul_right (a := (m : ℝ) - 1) ?_ (by linarith)
    have e : t * ((N : ℝ) * m) * ((m : ℝ) - 1) = t * (((m : ℝ) - 1) * N) * m := by ring
    rw [e]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hhi' hm0.le) ?_
    nlinarith
  exact bad_of hN m 1 (Finset.mem_insert_self m W) rfl (by norm_num) a b

/-- **Padding lemma.**  `k` distinct speeds above `m` covering the window of `(m, k)`, with
`m > k + 2`, give `k + 1` distinct speeds above `m - 1` covering the window of `(m-1, k+1)`,
with the same `N = m + k + 1`. -/
theorem cover_pad {m k : ℕ} (hmk : k + 2 < m) {W : Finset ℕ} (hcard : W.card = k)
    (hgt : ∀ w ∈ W, m < w) (hc : Covers (m + k + 1) m W) :
    (insert m W).card = k + 1 ∧ (∀ w ∈ insert m W, m - 1 < w) ∧
      Covers ((m - 1) + (k + 1) + 1) (m - 1) (insert m W) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => lt_irrefl m (hgt m h)), hcard]
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | h
    · omega
    · have := hgt w h; omega
  · have e : (m - 1) + (k + 1) + 1 = m + k + 1 := by omega
    rw [e]
    exact cover_pad_raw (by omega) (by omega) (by omega) hc

end LRSpectrumFull.J9
