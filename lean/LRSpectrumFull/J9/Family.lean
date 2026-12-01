/- **J(9) fails on the whole class `N = 315 s + 64`**, `m = N - 10 = 315 s + 54`.
`s = 0` is `m = 54`, `W = {56,57,58,59,61,63,384,496,660}`.  The window
`[1/N, (N-1)/(mN)]` is covered by a chain of twelve open bad intervals. -/
import LRSpectrumFull.J3.Basic

namespace LRSpectrumFull.J9

/-- Every `t ∈ [1/N, (N-1)/(mN)]` has a speed `w ∈ W` with `‖w t‖ < 1/N`. -/
def Covers (N m : ℕ) (W : Finset ℕ) : Prop :=
  ∀ t : ℝ, 1 / (N : ℝ) ≤ t → t ≤ ((N : ℝ) - 1) / ((m : ℝ) * (N : ℝ)) →
    ∃ w ∈ W, nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ)

/-- The nine speeds, `N = 315 s + 64`. -/
def Wfam (s : ℕ) : Finset ℕ :=
  {315 * s + 63, 315 * s + 61, 315 * s + 59, 315 * s + 58, 315 * s + 57, 315 * s + 56,
    (63 * s + 12) * (315 * s + 55), (45 * s + 8) * (315 * s + 62),
    (35 * s + 6) * (315 * s + 64)}

/-- The three non-linear speeds are larger than the linear ones and distinct. -/
theorem fam_order (s : ℕ) :
    315 * s + 63 < (35 * s + 6) * (315 * s + 64) ∧
    (35 * s + 6) * (315 * s + 64) < (45 * s + 8) * (315 * s + 62) ∧
    (45 * s + 8) * (315 * s + 62) < (63 * s + 12) * (315 * s + 55) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le s, Nat.zero_le (s * s)]

theorem Wfam_card (s : ℕ) : (Wfam s).card = 9 := by
  obtain ⟨h1, h2, h3⟩ := fam_order s
  unfold Wfam
  generalize (63 * s + 12) * (315 * s + 55) = P at *
  generalize (45 * s + 8) * (315 * s + 62) = X at *
  generalize (35 * s + 6) * (315 * s + 64) = Y at *
  repeat rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem Wfam_gt (s : ℕ) : ∀ w ∈ Wfam s, 315 * s + 54 < w := by
  obtain ⟨h1, h2, h3⟩ := fam_order s
  intro w hw
  unfold Wfam at hw
  generalize (63 * s + 12) * (315 * s + 55) = P at *
  generalize (45 * s + 8) * (315 * s + 62) = X at *
  generalize (35 * s + 6) * (315 * s + 64) = Y at *
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  omega

/-- General form of `nid_lt_of_near`. -/
theorem nid_lt_near {x e : ℝ} (a : ℤ) (he : e ≤ 1 / 2) (h1 : (a : ℝ) - e < x)
    (h2 : x < (a : ℝ) + e) : nearestIntDist x < e := by
  have e' : nearestIntDist x = nearestIntDist (x - a) := by
    have := nearestIntDist_add_int (x - a) a
    rwa [sub_add_cancel] at this
  rw [e']
  unfold nearestIntDist
  rcases le_or_gt 0 (x - a) with h | h
  · have hf : Int.fract (x - a) = x - a := Int.fract_eq_self.2 ⟨h, by linarith⟩
    rw [hf]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have hf : Int.fract (x - a) = x - a + 1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [hf]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- Speed `w` is bad on the open interval `((N z - 1)/(N w), (N z + 1)/(N w))`. -/
theorem bad_of {N : ℕ} (hN : 2 ≤ N) {W : Finset ℕ} (w z : ℕ) (hw : w ∈ W) {t w' z' : ℝ}
    (ew : (w : ℝ) = w') (ez : (z : ℝ) = z')
    (h1 : (N : ℝ) * z' - 1 < t * ((N : ℝ) * w')) (h2 : t * ((N : ℝ) * w') < (N : ℝ) * z' + 1) :
    ∃ w ∈ W, nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  subst ew ez
  refine ⟨w, hw, nid_lt_near (z : ℤ) (one_div_le_one_div_of_le two_pos hN2) ?_ ?_⟩
  · have e : ((z : ℤ) : ℝ) - 1 / (N : ℝ) = ((N : ℝ) * z - 1) / N := by
      rw [Int.cast_natCast]; field_simp
    rw [e, div_lt_iff₀ hN0]; linarith
  · have e : ((z : ℤ) : ℝ) + 1 / (N : ℝ) = ((N : ℝ) * z + 1) / N := by
      rw [Int.cast_natCast]; field_simp
    rw [e, lt_div_iff₀ hN0]; linarith

/-- Chain step: past the right end of interval `(zp, wp)` one is past the left end of
`(z, w)`, provided `(N z - 1) wp < (N zp + 1) w`. -/
theorem step {N t wp zp w z : ℝ} (hwp : 0 < wp) (hw : 0 ≤ w)
    (h : N * zp + 1 ≤ t * (N * wp)) (slack : (N * z - 1) * wp < (N * zp + 1) * w) :
    N * z - 1 < t * (N * w) := by
  have h' : (N * zp + 1) * w ≤ t * (N * wp) * w := mul_le_mul_of_nonneg_right h hw
  have e : t * (N * wp) * w = t * (N * w) * wp := by ring
  rw [e] at h'
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le slack h') hwp.le

/-- **J(9) window failure on the class `N = 315 s + 64`, `m = N - 10`.** -/
theorem cover_fam (s : ℕ) : Covers (315 * s + 64) (315 * s + 54) (Wfam s) := by
  intro t hlo hhi
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = 315 * s + 64 := ⟨_, rfl⟩
  rw [← hNdef] at hlo hhi ⊢
  have hN : 2 ≤ N := by omega
  have eN : (N : ℝ) = 315 * (s : ℝ) + 64 := by rw [hNdef]; push_cast; ring
  have em : ((315 * s + 54 : ℕ) : ℝ) = 315 * (s : ℝ) + 54 := by push_cast; ring
  rw [em] at hhi
  have hS : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hS2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  have hS3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
  have hS4 : (0 : ℝ) ≤ (s : ℝ) ^ 4 := by positivity
  have hS5 : (0 : ℝ) ≤ (s : ℝ) ^ 5 := by positivity
  have hN0 : (0 : ℝ) < (N : ℝ) := by rw [eN]; linarith
  have htN : 1 ≤ t * (N : ℝ) := (div_le_iff₀ hN0).1 hlo
  have hwin : t * ((315 * (s : ℝ) + 54) * (N : ℝ)) ≤ (N : ℝ) - 1 :=
    (le_div_iff₀ (mul_pos (by linarith) hN0)).1 hhi
  have mY : (35 * s + 6) * (315 * s + 64) ∈ Wfam s := by simp [Wfam]
  have mX : (45 * s + 8) * (315 * s + 62) ∈ Wfam s := by simp [Wfam]
  have mP : (63 * s + 12) * (315 * s + 55) ∈ Wfam s := by simp [Wfam]
  have m1 : 315 * s + 63 ∈ Wfam s := by simp [Wfam]
  have m3 : 315 * s + 61 ∈ Wfam s := by simp [Wfam]
  have m5 : 315 * s + 59 ∈ Wfam s := by simp [Wfam]
  have m6 : 315 * s + 58 ∈ Wfam s := by simp [Wfam]
  have m7 : 315 * s + 57 ∈ Wfam s := by simp [Wfam]
  have m8 : 315 * s + 56 ∈ Wfam s := by simp [Wfam]
  -- 1: Y, z = 35s+6
  have a1 : (N : ℝ) * (35 * s + 6) - 1 < t * (N * ((35 * s + 6) * (315 * s + 64))) := by
    have e : t * (N * ((35 * (s : ℝ) + 6) * (315 * s + 64)))
        = t * N * ((35 * s + 6) * (315 * s + 64)) := by ring
    have h : 1 * ((35 * (s : ℝ) + 6) * (315 * s + 64))
        ≤ t * N * ((35 * s + 6) * (315 * s + 64)) :=
      mul_le_mul_of_nonneg_right htN (by positivity)
    rw [e]
    refine lt_of_lt_of_le ?_ h
    rw [eN]
    nlinarith only [hS, hS2, hS3]
  by_cases c1 : t * (N * ((35 * (s : ℝ) + 6) * (315 * s + 64))) < N * (35 * s + 6) + 1
  · exact bad_of hN _ (35 * s + 6) mY (by push_cast; ring) (by push_cast; ring) a1 c1
  replace c1 := not_lt.1 c1
  -- 2: N-1
  have a2 : (N : ℝ) * 1 - 1 < t * (N * (315 * s + 63)) :=
    step (by positivity) (by positivity) c1 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c2 : t * (N * (315 * (s : ℝ) + 63)) < N * 1 + 1
  · exact bad_of hN _ 1 m1 (by push_cast; ring) (by norm_num) a2 c2
  replace c2 := not_lt.1 c2
  -- 3: X, z = 45s+8
  have a3 : (N : ℝ) * (45 * s + 8) - 1 < t * (N * ((45 * s + 8) * (315 * s + 62))) :=
    step (by positivity) (by positivity) c2 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c3 : t * (N * ((45 * (s : ℝ) + 8) * (315 * s + 62))) < N * (45 * s + 8) + 1
  · exact bad_of hN _ (45 * s + 8) mX (by push_cast; ring) (by push_cast; ring) a3 c3
  replace c3 := not_lt.1 c3
  -- 4: N-3
  have a4 : (N : ℝ) * 1 - 1 < t * (N * (315 * s + 61)) :=
    step (by positivity) (by positivity) c3 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c4 : t * (N * (315 * (s : ℝ) + 61)) < N * 1 + 1
  · exact bad_of hN _ 1 m3 (by push_cast; ring) (by norm_num) a4 c4
  replace c4 := not_lt.1 c4
  -- 5: P, z = 63s+11
  have a5 : (N : ℝ) * (63 * s + 11) - 1 < t * (N * ((63 * s + 12) * (315 * s + 55))) :=
    step (by positivity) (by positivity) c4 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c5 : t * (N * ((63 * (s : ℝ) + 12) * (315 * s + 55))) < N * (63 * s + 11) + 1
  · exact bad_of hN _ (63 * s + 11) mP (by push_cast; ring) (by push_cast; ring) a5 c5
  replace c5 := not_lt.1 c5
  -- 6: N-5
  have a6 : (N : ℝ) * 1 - 1 < t * (N * (315 * s + 59)) :=
    step (by positivity) (by positivity) c5 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c6 : t * (N * (315 * (s : ℝ) + 59)) < N * 1 + 1
  · exact bad_of hN _ 1 m5 (by push_cast; ring) (by norm_num) a6 c6
  replace c6 := not_lt.1 c6
  -- 7: N-6
  have a7 : (N : ℝ) * 1 - 1 < t * (N * (315 * s + 58)) :=
    step (by positivity) (by positivity) c6 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c7 : t * (N * (315 * (s : ℝ) + 58)) < N * 1 + 1
  · exact bad_of hN _ 1 m6 (by push_cast; ring) (by norm_num) a7 c7
  replace c7 := not_lt.1 c7
  -- 8: N-7
  have a8 : (N : ℝ) * 1 - 1 < t * (N * (315 * s + 57)) :=
    step (by positivity) (by positivity) c7 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c8 : t * (N * (315 * (s : ℝ) + 57)) < N * 1 + 1
  · exact bad_of hN _ 1 m7 (by push_cast; ring) (by norm_num) a8 c8
  replace c8 := not_lt.1 c8
  -- 9: N-8
  have a9 : (N : ℝ) * 1 - 1 < t * (N * (315 * s + 56)) :=
    step (by positivity) (by positivity) c8 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c9 : t * (N * (315 * (s : ℝ) + 56)) < N * 1 + 1
  · exact bad_of hN _ 1 m8 (by push_cast; ring) (by norm_num) a9 c9
  replace c9 := not_lt.1 c9
  -- 10: X, z = 45s+9
  have a10 : (N : ℝ) * (45 * s + 9) - 1 < t * (N * ((45 * s + 8) * (315 * s + 62))) :=
    step (by positivity) (by positivity) c9 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c10 : t * (N * ((45 * (s : ℝ) + 8) * (315 * s + 62))) < N * (45 * s + 9) + 1
  · exact bad_of hN _ (45 * s + 9) mX (by push_cast; ring) (by push_cast; ring) a10 c10
  replace c10 := not_lt.1 c10
  -- 11: P, z = 63s+12
  have a11 : (N : ℝ) * (63 * s + 12) - 1 < t * (N * ((63 * s + 12) * (315 * s + 55))) :=
    step (by positivity) (by positivity) c10 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  by_cases c11 : t * (N * ((63 * (s : ℝ) + 12) * (315 * s + 55))) < N * (63 * s + 12) + 1
  · exact bad_of hN _ (63 * s + 12) mP (by push_cast; ring) (by push_cast; ring) a11 c11
  replace c11 := not_lt.1 c11
  -- 12: Y, z = 35s+7, reaches the right end of the window
  have a12 : (N : ℝ) * (35 * s + 7) - 1 < t * (N * ((35 * s + 6) * (315 * s + 64))) :=
    step (by positivity) (by positivity) c11 (by rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5])
  have b12 : t * (N * ((35 * (s : ℝ) + 6) * (315 * s + 64))) < N * (35 * s + 7) + 1 := by
    have hm : (0 : ℝ) < 315 * (s : ℝ) + 54 := by linarith
    refine lt_of_mul_lt_mul_right ?_ hm.le
    have e : t * (N * ((35 * (s : ℝ) + 6) * (315 * s + 64))) * (315 * s + 54)
        = t * ((315 * s + 54) * N) * ((35 * s + 6) * (315 * s + 64)) := by ring
    have h : t * ((315 * (s : ℝ) + 54) * N) * ((35 * s + 6) * (315 * s + 64))
        ≤ ((N : ℝ) - 1) * ((35 * s + 6) * (315 * s + 64)) :=
      mul_le_mul_of_nonneg_right hwin (by positivity)
    rw [e]
    refine lt_of_le_of_lt h ?_
    rw [eN]; nlinarith only [hS, hS2, hS3, hS4, hS5]
  exact bad_of hN _ (35 * s + 7) mY (by push_cast; ring) (by push_cast; ring) a12 b12

end LRSpectrumFull.J9
