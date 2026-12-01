/- "Late good times alone are elementary" and the equality case of the sharp one-speed bound. -/
import LRSpectrumFull.J56.Lemma5S
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace LRSpectrumFull.PX

open LRSpectrumFull.J3 MeasureTheory Set

theorem nid_le_abs_sub (x : ℝ) (z : ℤ) : nearestIntDist x ≤ |x - z| := by
  have e : nearestIntDist x = |x - round x| := by
    rw [abs_sub_round_eq_min]; rfl
  rw [e]; exact round_le x z

/-- If every speed of `[N] \ {r}` is good at `t` (level `1/N`), then `r` is bad at `t`. -/
theorem late_main {N r : ℕ} (hN : 3 ≤ N) (_hr2 : 2 ≤ r) (_hr : r ≤ N - 1) (t : ℝ)
    (h : ∀ v : ℕ, 1 ≤ v → v ≤ N → v ≠ r → 1 / (N : ℝ) ≤ nearestIntDist ((v : ℝ) * t)) :
    nearestIntDist ((r : ℝ) * t) < 1 / (N : ℝ) := by
  by_contra c
  have c' := not_lt.1 c
  obtain ⟨j, k, k0, kN, hk⟩ := Real.exists_int_int_abs_mul_sub_le t (n := N) (by omega)
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  have v1 : 1 ≤ v := by omega
  have vN : v ≤ N := by omega
  have g : 1 / (N : ℝ) ≤ nearestIntDist ((v : ℝ) * t) := by
    by_cases e : v = r
    · rw [e]; exact c'
    · exact h v v1 vN e
  have a := le_trans g (nid_le_abs_sub ((v : ℝ) * t) j)
  rw [Int.cast_natCast] at hk
  have b := le_trans a hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have : 1 / ((N : ℝ) + 1) < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hNr (by linarith)
  linarith

/-- Consequently no `t ∈ [0, (N-1)/(rN))` is good for `[N] \ {r}`. -/
theorem late_no_good {N r : ℕ} (hN : 3 ≤ N) (hr2 : 2 ≤ r) (hr : r ≤ N - 1) (t : ℝ)
    (t0 : 0 ≤ t) (t1 : t < ((N : ℝ) - 1) / ((r : ℝ) * N)) :
    ¬ ∀ v : ℕ, 1 ≤ v → v ≤ N → v ≠ r → 1 / (N : ℝ) ≤ nearestIntDist ((v : ℝ) * t) := by
  intro h
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hrr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  by_cases c : t < 1 / (N : ℝ)
  · have g := h 1 le_rfl (by omega) (by omega)
    rw [Nat.cast_one, one_mul] at g
    have a := nid_le_abs_sub t 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg t0] at a
    linarith
  have c' := not_lt.1 c
  have bad := late_main hN hr2 hr t h
  have gd : Good N ((r : ℝ) * t) := by
    refine ⟨0, ?_, ?_⟩
    · rw [Int.cast_zero, zero_add]
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      exact le_trans c' (le_mul_of_one_le_left t0 hr1)
    · rw [Int.cast_zero, zero_add]
      rw [lt_div_iff₀ (mul_pos hrr hNr)] at t1
      have e : (1 : ℝ) - 1 / N = ((N : ℝ) - 1) / N := by field_simp
      rw [e, le_div_iff₀ hNr]; nlinarith
  exact absurd (le_nid_of_good (by omega : 0 < N) gd) (not_le.2 bad)

/-- For `m ≥ k ≥ 1`, `N = m+k+1`, `m < r ≤ N-1`, the time `(N+1)/((r+1)N)` is in the window
and is good for all of `[N] \ {r}`. -/
theorem late_good_in_window {m k N r : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hN : N = m + k + 1)
    (hmr : m < r) (hr : r ≤ N - 1) (t : ℝ)
    (ht : t = ((N : ℝ) + 1) / (((r : ℝ) + 1) * N)) :
    1 / (N : ℝ) ≤ t ∧ t ≤ ((N : ℝ) - 1) / ((m : ℝ) * N) ∧
      ∀ v : ℕ, 1 ≤ v → v ≤ N → v ≠ r → 1 / (N : ℝ) ≤ nearestIntDist ((v : ℝ) * t) := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hrN : (r : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : r + 1 ≤ N)
  have hmr' : (m : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : m + 1 ≤ r)
  have eN : (N : ℝ) = (m : ℝ) + k + 1 := by rw [hN]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2r : (N : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (by omega : N + 1 ≤ 2 * r)
  have htN : t * (N : ℝ) = ((N : ℝ) + 1) / ((r : ℝ) + 1) := by rw [ht]; field_simp
  refine ⟨?_, ?_, fun v v1 vN vr => ?_⟩
  · rw [ht, div_le_div_iff₀ hNr (mul_pos hr1 hNr)]
    nlinarith
  · rw [ht, div_le_div_iff₀ (mul_pos hr1 hNr) (mul_pos hm0 hNr)]
    have a : ((N : ℝ) + 1) * m ≤ ((N : ℝ) - 1) * ((r : ℝ) + 1) := by
      have b : ((N : ℝ) - 1) * ((m : ℝ) + 2) ≤ ((N : ℝ) - 1) * ((r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by rw [eN]; linarith)
      refine le_trans ?_ b
      rw [eN]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right a hNr.le]
  have v1r : (1 : ℝ) ≤ v := by exact_mod_cast v1
  have vNr : (v : ℝ) ≤ N := by exact_mod_cast vN
  have e : (v : ℝ) * t * N = (v : ℝ) * ((N : ℝ) + 1) / ((r : ℝ) + 1) := by
    rw [mul_assoc, htN, mul_div_assoc]
  have key : ∀ z : ℤ, (z : ℝ) * N + 1 ≤ (v : ℝ) * t * N → (v : ℝ) * t * N ≤ z * N + N - 1 →
      Good N ((v : ℝ) * t) := by
    intro z a b
    refine ⟨z, ?_, ?_⟩
    · have e1 : (z : ℝ) + 1 / N = ((z : ℝ) * N + 1) / N := by field_simp
      rw [e1, div_le_iff₀ hNr]; exact a
    · have e1 : (z : ℝ) + 1 - 1 / N = ((z : ℝ) * N + N - 1) / N := by field_simp
      rw [e1, le_div_iff₀ hNr]; exact b
  apply le_nid_of_good hN0
  rcases lt_or_gt_of_ne vr with c | c
  · have cr : (v : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : v + 1 ≤ r)
    refine key 0 ?_ ?_
    · rw [Int.cast_zero, zero_mul, zero_add, e, le_div_iff₀ hr1]
      nlinarith [mul_le_mul_of_nonneg_right v1r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]
    · rw [Int.cast_zero, zero_mul, zero_add, e, div_le_iff₀ hr1]
      nlinarith [mul_le_mul_of_nonneg_right cr (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]
  · have cr : (r : ℝ) + 1 ≤ v := by exact_mod_cast (by omega : r + 1 ≤ v)
    refine key 1 ?_ ?_
    · rw [Int.cast_one, one_mul, e, le_div_iff₀ hr1]
      nlinarith [mul_le_mul_of_nonneg_right cr (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]
    · rw [Int.cast_one, one_mul, e, div_le_iff₀ hr1]
      have a : (v : ℝ) * ((N : ℝ) + 1) ≤ N * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right vNr (by positivity)
      have b : (N : ℝ) * ((N : ℝ) + 1) ≤ N * (2 * r) := mul_le_mul_of_nonneg_left h2r hNr.le
      have d : (1 : ℝ) ≤ N - r := by linarith
      nlinarith

/-- For `r = m+1` that time lies in the piece not excluded by the elementary argument. -/
theorem late_time_in_rest {m k N : ℕ} (_hk : 1 ≤ k) (hkm : k ≤ m) (hN : N = m + k + 1) :
    ((N : ℝ) - 1) / ((((m + 1 : ℕ)) : ℝ) * N)
      ≤ ((N : ℝ) + 1) / (((((m + 1 : ℕ)) : ℝ) + 1) * N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have eN : (N : ℝ) = (m : ℝ) + k + 1 := by rw [hN]; push_cast; ring
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a : ((N : ℝ) - 1) * ((m : ℝ) + 1 + 1) ≤ ((N : ℝ) + 1) * ((m : ℝ) + 1) := by
    rw [eN]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right a hNr.le]

/-! ### Equality case of the sharp one-speed bound -/

/-- If `J` runs from the left end of the component `E(w,z)` of the bad set to the right end of
the component `E(w,z+n)`, then `|B(w) ∩ J| = 2|J|/N + 2(N-2)/(N² w)`. -/
theorem sharp_equality {N w : ℕ} (hN : 2 ≤ N) (hw : 0 < w) (z : ℤ) (n : ℕ) (a b : ℝ)
    (ha : a = ((z : ℝ) * N - 1) / ((N : ℝ) * w))
    (hb : b = (((z : ℝ) + n) * N + 1) / ((N : ℝ) * w)) :
    volume ({t : ℝ | nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ)} ∩ Icc a b)
      = ENNReal.ofReal (2 * (b - a) / N + 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * w)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hNw : (0 : ℝ) < (N : ℝ) * w := mul_pos hNr hwr
  have hab : a ≤ b := by
    rw [ha, hb]
    refine div_le_div_of_nonneg_right ?_ hNw.le
    have : (0 : ℝ) ≤ (n : ℝ) * N := by positivity
    nlinarith
  have val : 2 * (b - a) / N + 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * w)
      = ((n + 1 : ℕ) : ℝ) * (2 / ((N : ℝ) * w)) := by
    rw [ha, hb]; push_cast; field_simp; ring
  set E : ℕ → Set ℝ := fun i => Ioo ((((z : ℝ) + i) * N - 1) / ((N : ℝ) * w))
    ((((z : ℝ) + i) * N + 1) / ((N : ℝ) * w)) with hE
  apply le_antisymm
  · obtain ⟨S, h1, h2⟩ := J56.lemma5S hN hw a (b - a) (by linarith)
    refine le_trans (measure_mono ?_) h1
    rintro t ⟨ht, hJ⟩
    refine h2 t ?_ ?_
    · rwa [add_sub_cancel]
    · intro g
      exact absurd (le_nid_of_good (by omega : 0 < N) g) (not_le.2 ht)
  have hsub : (⋃ i ∈ Finset.range (n + 1), E i)
      ⊆ {t : ℝ | nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ)} ∩ Icc a b := by
    intro t ht
    simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht
    obtain ⟨i, hi, t1, t2⟩ := ht
    have hin : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hNw] at t1
      rw [lt_div_iff₀ hNw] at t2
      have a1 : |(w : ℝ) * t - (((z + i : ℤ)) : ℝ)| < 1 / (N : ℝ) := by
        push_cast
        rw [abs_lt]
        constructor
        · rw [← sub_pos]
          have e : (w : ℝ) * t - ((z : ℝ) + i) - -(1 / (N : ℝ))
              = (t * ((N : ℝ) * w) - (((z : ℝ) + i) * N - 1)) / N := by field_simp; ring
          rw [e]; exact div_pos (by linarith) hNr
        · rw [← sub_pos]
          have e : 1 / (N : ℝ) - ((w : ℝ) * t - ((z : ℝ) + i))
              = ((((z : ℝ) + i) * N + 1) - t * ((N : ℝ) * w)) / N := by field_simp; ring
          rw [e]; exact div_pos (by linarith) hNr
      exact lt_of_le_of_lt (nid_le_abs_sub _ _) a1
    · refine le_trans ?_ t1.le
      rw [ha]
      refine div_le_div_of_nonneg_right ?_ hNw.le
      nlinarith [mul_nonneg hi0 hNr.le]
    · refine le_trans t2.le ?_
      rw [hb]
      refine div_le_div_of_nonneg_right ?_ hNw.le
      nlinarith [mul_le_mul_of_nonneg_right hin hNr.le]
  have mono : ∀ i j : ℕ, i < j → Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro t ⟨_, t2⟩ ⟨s1, _⟩
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have : (((z : ℝ) + i) * N + 1) / ((N : ℝ) * w) ≤ (((z : ℝ) + j) * N - 1) / ((N : ℝ) * w) := by
      refine div_le_div_of_nonneg_right ?_ hNw.le
      nlinarith [mul_le_mul_of_nonneg_right hij' hNr.le]
    linarith
  have hdis : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with c | c
    · exact mono i j c
    · exact (mono j i c).symm
  have vol : volume (⋃ i ∈ Finset.range (n + 1), E i)
      = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (2 / ((N : ℝ) * w))) := by
    rw [measure_biUnion_finset hdis (fun i _ => measurableSet_Ioo)]
    have each : ∀ i, volume (E i) = ENNReal.ofReal (2 / ((N : ℝ) * w)) := by
      intro i
      simp only [hE]
      rw [Real.volume_Ioo]
      congr 1; field_simp; ring
    simp only [each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [val, ← vol]
  exact measure_mono hsub

end LRSpectrumFull.PX
