/- J(5), hand part: two big speeds, three simple speeds. -/
import LRSpectrumFull.J56.Hand5A

namespace LRSpectrumFull.J56

open LRSpectrumFull.J3 MeasureTheory Set

/-! ### Speeds which are good on the whole window -/

theorem harmless5 {m s z : ℕ} (hm : 0 < m) (h1 : z * (m + 6) + 1 ≤ s)
    (h2 : s * (m + 5) ≤ ((z + 1) * (m + 6) - 1) * m) {t : ℝ} (ht : InW m t) :
    Good (m + 6) ((s : ℝ) * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have N0 : (0 : ℝ) < (m : ℝ) + 6 := by positivity
  have a : (z : ℝ) * ((m : ℝ) + 6) + 1 ≤ s := by exact_mod_cast h1
  have h1N : 1 ≤ (z + 1) * (m + 6) := Nat.mul_pos (by omega) (by omega)
  have b : (s : ℝ) * ((m : ℝ) + 5) ≤ (((z : ℝ) + 1) * ((m : ℝ) + 6) - 1) * m := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.cast_sub h1N] at this
    exact this
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [cast6, Int.cast_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.1 hs0)
    have e : (z : ℝ) + 1 / ((m : ℝ) + 6) = (z * ((m : ℝ) + 6) + 1) / ((m : ℝ) + 6) := by
      field_simp
    rw [e, mul_one_div]
    exact div_le_div_of_nonneg_right a N0.le
  · rw [cast6, Int.cast_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left ht.2 hs0) ?_
    have e : (z : ℝ) + 1 - 1 / ((m : ℝ) + 6)
        = (((z : ℝ) + 1) * ((m : ℝ) + 6) - 1) * m / ((m : ℝ) * ((m : ℝ) + 6)) := by
      field_simp
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right b (by positivity)

/-! ### Shape of the three simple speeds -/

theorem two_simple_absurd {m a b x y : ℕ} (hm : 104 ≤ m) (hx : 0 < x ∧ 5 * x ≤ m * (m + 4))
    (hy : 0 < y ∧ 5 * y ≤ m * (m + 4)) (ha : m * (m + 4) < 5 * a) (hb : m * (m + 4) < 5 * b)
    (bx : 2 * (m : ℝ) / x ≤ 2) (by' : 2 * (m : ℝ) / y ≤ 2)
    (hno : ¬ Wit5 m ([x, y] ++ [a, b])) : False := by
  have h := measure5 (by omega) [x, y] [a, b]
    (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [hx, hy])
    (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [ha, hb]) hno
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at h
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have : 20 * (((0 + 1 + 1 : ℕ)) : ℝ) / ((m : ℝ) + 6) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith
  linarith

theorem ratio2 {m s : ℕ} (hs : 0 < s) (h : m ≤ s) : 2 * (m : ℝ) / s ≤ 2 := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ this]
  have : (m : ℝ) ≤ s := by exact_mod_cast h
  linarith

theorem ratio1 {m s : ℕ} (hs : 0 < s) (h : 2 * m ≤ s) : 2 * (m : ℝ) / s ≤ 1 := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_one this]
  exact_mod_cast h

/-- With two big speeds, each simple speed `x` (the other two being `y`, `z`) has one of the
two shapes `m+1 .. m+6`, `2m+1 .. 2m+12`, and differs from `y`. -/
theorem shape {m a b x y z : ℕ} (hm : 104 ≤ m) (hx : m + 1 ≤ x ∧ 5 * x ≤ m * (m + 4))
    (hy : m + 1 ≤ y ∧ 5 * y ≤ m * (m + 4)) (hz : m + 1 ≤ z ∧ 5 * z ≤ m * (m + 4))
    (ha : m * (m + 4) < 5 * a) (hb : m * (m + 4) < 5 * b)
    (hno : ¬ Wit5 m ([x, y, z] ++ [a, b])) :
    (x ≤ m + 6 ∨ (2 * m + 1 ≤ x ∧ x ≤ 2 * m + 12)) ∧ x ≠ y ∧
      ¬ (2 * m + 1 ≤ x ∧ 2 * m + 1 ≤ y) := by
  have hm0 : 0 < m := by omega
  have px : 0 < x ∧ 5 * x ≤ m * (m + 4) := ⟨by omega, hx.2⟩
  have py : 0 < y ∧ 5 * y ≤ m * (m + 4) := ⟨by omega, hy.2⟩
  have pz : 0 < z ∧ 5 * z ≤ m * (m + 4) := ⟨by omega, hz.2⟩
  -- a witness for `y, z, a, b` which is automatically good for `x` is impossible
  have drop : (∀ t, InW m t → Good (m + 6) ((y : ℝ) * t) → Good (m + 6) ((z : ℝ) * t) →
      Good (m + 6) ((x : ℝ) * t)) → False := by
    intro h
    refine two_simple_absurd (x := y) (y := z) hm py pz ha hb (ratio2 py.1 (by omega))
      (ratio2 pz.1 (by omega)) ?_
    rintro ⟨t, hI, hg⟩
    refine hno ⟨t, hI, fun w hw => ?_⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw hg
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact h t hI (hg y (Or.inl rfl)) (hg z (Or.inr (Or.inl rfl)))
    · exact hg _ (Or.inl rfl)
    · exact hg _ (Or.inr (Or.inl rfl))
    · exact hg _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hg _ (Or.inr (Or.inr (Or.inr rfl)))
  have hxy : x ≠ y := by
    intro e
    exact drop (fun t _ g _ => e ▸ g)
  have meas := measure5 hm0 [x, y, z] [a, b]
    (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      exacts [px, py, pz])
    (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [ha, hb]) hno
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, add_zero] at meas
  have e40 : 20 * (((0 + 1 + 1 : ℕ)) : ℝ) / ((m : ℝ) + 6) = 40 / ((m : ℝ) + 6) := by
    norm_num
  rw [e40] at meas
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have h40 : 40 / ((m : ℝ) + 6) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have two : ¬ (2 * m + 1 ≤ x ∧ 2 * m + 1 ≤ y) := by
    rintro ⟨u, v⟩
    have := ratio1 (m := m) px.1 (by omega)
    have := ratio1 (m := m) py.1 (by omega)
    have := ratio2 (m := m) pz.1 (by omega)
    linarith
  refine ⟨?_, hxy, two⟩
  by_contra hc
  rw [not_or] at hc
  obtain ⟨c1, c2⟩ := hc
  rcases le_or_gt x (2 * m) with h | h
  · refine drop (fun t ht _ _ => harmless5 (z := 1) hm0 (by omega) ?_ ht)
    have e : (1 + 1) * (m + 6) - 1 = 2 * m + 11 := by omega
    rw [e]
    calc x * (m + 5) ≤ (2 * m) * (m + 5) := Nat.mul_le_mul_right _ h
      _ = (2 * m + 10) * m := by ring
      _ ≤ (2 * m + 11) * m := Nat.mul_le_mul_right _ (by omega)
  have h' : 2 * m + 13 ≤ x := by omega
  rcases le_or_gt x (3 * m + 1) with h2 | h2
  · refine drop (fun t ht _ _ => harmless5 (z := 2) hm0 (by omega) ?_ ht)
    have e : (2 + 1) * (m + 6) - 1 = 3 * m + 17 := by omega
    rw [e]
    calc x * (m + 5) ≤ (3 * m + 1) * (m + 5) := Nat.mul_le_mul_right _ h2
      _ = 3 * m * m + 16 * m + 5 := by ring
      _ ≤ 3 * m * m + 17 * m := by omega
      _ = (3 * m + 17) * m := by ring
  -- `x ≥ 3m+2`: the measure bound fails
  have yr : y ≤ 2 * m := by
    by_contra g
    exact two ⟨by omega, by omega⟩
  have zr : z ≤ 2 * m ∨ 2 * m + 1 ≤ z := by omega
  have hx3 : 2 * (m : ℝ) / x ≤ 2 * m / (3 * m + 2) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast (show 3 * m + 2 ≤ x by omega)
  have small : ∀ s : ℕ, m + 1 ≤ s → 2 * (m : ℝ) / s ≤ 2 * m / (m + 1) := by
    intro s hs
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast hs
  have hy3 := small y hy.1
  have hz3 := small z hz.1
  have key : 2 * (m : ℝ) / (m + 1) + 2 * m / (m + 1) + 2 * m / (3 * m + 2)
      < 5 - 40 / ((m : ℝ) + 6) := by
    have e : 5 - 40 / ((m : ℝ) + 6) - (2 * (m : ℝ) / (m + 1) + 2 * m / (m + 1)
          + 2 * m / (3 * m + 2))
        = ((m : ℝ) ^ 3 - 99 * m ^ 2 - 100 * m - 20)
          / (((m : ℝ) + 1) * (3 * m + 2) * (m + 6)) := by
      field_simp; ring
    have num : 0 < (m : ℝ) ^ 3 - 99 * m ^ 2 - 100 * m - 20 := by
      have h1 : 0 ≤ (m : ℝ) - 104 := by linarith
      nlinarith [mul_nonneg h1 (show (0:ℝ) ≤ m by positivity),
        mul_nonneg (mul_nonneg h1 (show (0:ℝ) ≤ m by positivity)) (show (0:ℝ) ≤ m by positivity)]
    have : 0 < 5 - 40 / ((m : ℝ) + 6) - (2 * (m : ℝ) / (m + 1) + 2 * m / (m + 1)
          + 2 * m / (3 * m + 2)) := by
      rw [e]; exact div_pos num (by positivity)
    linarith
  linarith

/-! ### Goodness near a pivot -/

/-- `s = κ m + o`, `κ ∈ {1,2}`, does not cover pivot `j`; if it blocks a side then it is not
above the declared blocker of that side. -/
def Blk (m j sm sp s : ℕ) : Prop :=
  ∃ κ o : ℕ, s = κ * m + o ∧ (κ = 1 ∨ κ = 2) ∧ 1 ≤ o ∧ o ≤ 12 ∧ o ≠ κ * j ∧
    (o = κ * j + 1 → s ≤ sm) ∧ (o + 1 = κ * j → s ≤ sp)

theorem side_good {m j sm sp s : ℕ} (hm : 104 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6)
    (h : Blk m j sm sp s) (dm dp δ : ℝ) (h1 : -dm ≤ δ) (h2 : δ ≤ dp)
    (am : (s : ℝ) * dm ≤ 1 / ((m : ℝ) + j)) (ap : (s : ℝ) * dp ≤ 1 / ((m : ℝ) + j))
    (bm : s ≤ sm → (s : ℝ) * dm ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6))
    (bp : s ≤ sp → (s : ℝ) * dp ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6)) :
    Good (m + 6) ((s : ℝ) * (1 / ((m : ℝ) + j) + δ)) := by
  obtain ⟨κ, o, hs, hκ, o1, o12, onc, cm, cp⟩ := h
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  set q : ℝ := (m : ℝ) + j with hq
  have q0 : 0 < q := by positivity
  set e : ℝ := 1 / ((m : ℝ) + 6) with he
  have e0 : 0 < e := by positivity
  have eq' : e ≤ 1 / q := one_div_le_one_div_of_le q0 (by rw [hq]; linarith)
  have h13 : 13 / q + e ≤ 1 := by
    have a : 13 / q ≤ 13 / 105 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by rw [hq]; linarith)
    have b : e ≤ 1 / 110 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have lo : -((s : ℝ) * dm) ≤ s * δ := by
    have := mul_le_mul_of_nonneg_left h1 hs0
    linarith
  have hi : (s : ℝ) * δ ≤ s * dp := mul_le_mul_of_nonneg_left h2 hs0
  set r : ℝ := (o : ℝ) - κ * j with hr
  have base : (s : ℝ) * (1 / q + δ) = κ + r / q + s * δ := by
    have : (s : ℝ) = κ * q + r := by
      rw [hs, hr, hq]; push_cast; ring
    rw [mul_add]
    congr 1
    rw [this]; field_simp
  rw [base]
  have hr11 : r ≤ 11 ∧ -11 ≤ r := by
    have a : (o : ℝ) ≤ 12 := by exact_mod_cast o12
    have b : (1 : ℝ) ≤ o := by exact_mod_cast o1
    have c1 : 1 ≤ κ * j := Nat.mul_pos (by omega) (by omega)
    have c2 : κ * j ≤ 12 := le_trans (Nat.mul_le_mul (show κ ≤ 2 by omega) hj6) le_rfl
    have c1r : (1 : ℝ) ≤ κ * j := by exact_mod_cast c1
    have c2r : (κ : ℝ) * j ≤ 12 := by exact_mod_cast c2
    rw [hr]; constructor <;> linarith
  rcases Nat.lt_or_ge (κ * j) o with hpos | hneg
  · -- `r ≥ 1`, window `κ`
    have r1 : (1 : ℝ) ≤ r := by
      have : ((κ * j : ℕ) : ℝ) + 1 ≤ o := by exact_mod_cast hpos
      push_cast at this; rw [hr]; linarith
    have low : e ≤ r / q + s * δ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with g | g
      · have := bm (cm (by omega))
        have : 1 / q ≤ r / q := div_le_div_of_nonneg_right r1 q0.le
        linarith
      · have : (2 : ℝ) ≤ r := by
          have : ((κ * j : ℕ) : ℝ) + 2 ≤ o := by
            exact_mod_cast (show κ * j + 2 ≤ o by omega)
          push_cast at this; rw [hr]; linarith
        have : 2 / q ≤ r / q := div_le_div_of_nonneg_right this q0.le
        have e2 : 2 / q = 1 / q + 1 / q := by ring
        linarith
    have upp : r / q + s * δ ≤ 1 - e := by
      have : r / q ≤ 11 / q := div_le_div_of_nonneg_right hr11.1 q0.le
      have e12 : 13 / q = 11 / q + 1 / q + 1 / q := by ring
      have : 0 ≤ 1 / q := by positivity
      linarith
    refine ⟨(κ : ℤ), ?_, ?_⟩
    · rw [cast6, ← he, Int.cast_natCast]; linarith
    · rw [cast6, ← he, Int.cast_natCast]; linarith
  · -- `r ≤ -1`, window `κ - 1`
    have hlt : o + 1 ≤ κ * j := by omega
    have r1 : r ≤ -1 := by
      have : (o : ℝ) + 1 ≤ ((κ * j : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; rw [hr]; linarith
    have upp : r / q + s * δ ≤ -e := by
      rcases eq_or_lt_of_le hlt with g | g
      · have := bp (cp g)
        have : r / q ≤ -1 / q := div_le_div_of_nonneg_right r1 q0.le
        have en : -1 / q = -(1 / q) := by ring
        linarith
      · have : r ≤ -2 := by
          have : (o : ℝ) + 2 ≤ ((κ * j : ℕ) : ℝ) := by
            exact_mod_cast (show o + 2 ≤ κ * j by omega)
          push_cast at this; rw [hr]; linarith
        have : r / q ≤ -2 / q := div_le_div_of_nonneg_right this q0.le
        have e2 : -2 / q = -(1 / q) - 1 / q := by ring
        linarith
    have low : -1 + e ≤ r / q + s * δ := by
      have : -11 / q ≤ r / q := div_le_div_of_nonneg_right hr11.2 q0.le
      have e12 : -11 / q = -(13 / q) + 1 / q + 1 / q := by ring
      have : 0 ≤ 1 / q := by positivity
      linarith
    refine ⟨(κ : ℤ) - 1, ?_, ?_⟩
    · rw [cast6, ← he]; push_cast; linarith
    · rw [cast6, ← he]; push_cast; linarith

theorem blk_bounds {m j sm sp s : ℕ} (h : Blk m j sm sp s) : s ≤ 2 * m + 12 := by
  obtain ⟨κ, o, hs, hκ, _, o12, _⟩ := h
  rcases hκ with rfl | rfl <;> omega

/-! ### One-sided intervals: an unblocked side is impossible -/

/-- Two big speeds cannot cover an interval of length `1/((m+6)(2m+12))`. -/
theorem short_two {m a b : ℕ} (hm : 104 ≤ m) (ha : m * (m + 4) < 5 * a)
    (hb : m * (m + 4) < 5 * b) (p : ℝ)
    (cov : ∀ t, p ≤ t → t ≤ p + 1 / (((m : ℝ) + 6) * (2 * m + 12)) →
      ¬ (Good (m + 6) ((a : ℝ) * t) ∧ Good (m + 6) ((b : ℝ) * t))) : False := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set l : ℝ := 1 / (((m : ℝ) + 6) * (2 * m + 12)) with hl
  have hl0 : 0 < l := by positivity
  have key : ∀ w : ℕ, m * (m + 4) < 5 * w →
      BndS (m + 6) w l ≤ 2 * l / ((m : ℝ) + 6) + 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by
    intro w hw
    have hwr : (m : ℝ) * ((m : ℝ) + 4) ≤ 5 * w := by exact_mod_cast hw.le
    have w0 : (0 : ℝ) < w := by
      have : (0 : ℝ) < m * ((m : ℝ) + 4) := by positivity
      linarith
    unfold BndS
    rw [cast6]
    have e : 2 * ((m : ℝ) + 6 - 2) / (((m : ℝ) + 6) ^ 2 * w)
        = 10 * ((m : ℝ) + 4) / (((m : ℝ) + 6) ^ 2 * (5 * w)) := by field_simp; ring
    have e2 : 10 * ((m : ℝ) + 4) / (((m : ℝ) + 6) ^ 2 * (m * ((m : ℝ) + 4)))
        = 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by field_simp
    have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 10 * ((m : ℝ) + 4) by positivity)
      (show (0:ℝ) < ((m : ℝ) + 6) ^ 2 * (m * ((m : ℝ) + 4)) by positivity)
      (mul_le_mul_of_nonneg_left hwr (sq_nonneg ((m : ℝ) + 6)))
    rw [e2] at h; rw [e]; linarith
  have h := le_sum_of_coveredS (N := m + 6) (by omega) p l hl0.le [a, b]
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega)
    (by
      intro t ht
      have := cov t ht.1 ht.2
      by_contra hc
      push Not at hc
      exact this ⟨hc a (by simp), hc b (by simp)⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have A := key a ha
  have B := key b hb
  have fin : 4 * l / ((m : ℝ) + 6) + 20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) < l := by
    have e : l - (4 * l / ((m : ℝ) + 6) + 20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2))
        = ((m : ℝ) * (m + 2) - 20 * (2 * m + 12))
          / ((m : ℝ) * ((m : ℝ) + 6) ^ 2 * (2 * m + 12)) := by
      rw [hl]; field_simp; ring
    have num : 0 < (m : ℝ) * (m + 2) - 20 * (2 * m + 12) := by nlinarith
    have : 0 < l - (4 * l / ((m : ℝ) + 6) + 20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2)) := by
      rw [e]; exact div_pos num (by positivity)
    linarith
  have e4 : 4 * l / ((m : ℝ) + 6) = 2 * l / ((m : ℝ) + 6) + 2 * l / ((m : ℝ) + 6) := by ring
  have e20 : 20 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) = 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2)
      + 10 / ((m : ℝ) * ((m : ℝ) + 6) ^ 2) := by ring
  linarith

theorem wit_of_five {m a b : ℕ} {S : List ℕ} (hno : ¬ Wit5 m (S ++ [a, b])) {t : ℝ}
    (hI : InW m t) (hS : ∀ s ∈ S, Good (m + 6) ((s : ℝ) * t)) :
    ¬ (Good (m + 6) ((a : ℝ) * t) ∧ Good (m + 6) ((b : ℝ) * t)) := by
  intro g
  refine hno ⟨t, hI, fun w hw => ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact hS w hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [g.1, g.2]

/-- The right side of pivot `j ≥ 2` cannot be free of blockers. -/
theorem open_right {m j a b : ℕ} (hm : 104 ≤ m) (hj : 2 ≤ j) (hj6 : j ≤ 6)
    (ha : m * (m + 4) < 5 * a) (hb : m * (m + 4) < 5 * b) (S : List ℕ)
    (hS : ∀ s ∈ S, Blk m j (2 * m + 12) 0 s) (hno : ¬ Wit5 m (S ++ [a, b])) : False := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  set ρ : ℝ := 1 / (((m : ℝ) + 6) * (2 * m + 12)) with hρ
  have ρ0 : 0 < ρ := by positivity
  have hρw : ρ ≤ ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) - 1 / ((m : ℝ) + j) := by
    have h1 : 1 / ((m : ℝ) + j) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have e : ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) - 1 / ((m : ℝ) + 2)
        = ((m : ℝ) + 10) / (((m : ℝ) + 6) * (m * (m + 2))) := by field_simp; ring
    have h2 : ρ ≤ ((m : ℝ) + 10) / (((m : ℝ) + 6) * (m * (m + 2))) := by
      rw [hρ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : (m : ℝ) * (m + 2) ≤ (m + 10) * (2 * m + 12) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ (m:ℝ) + 6 by positivity)
      linear_combination this
    linarith
  have hpin := pivot_inW (m := m) (j := j) (by omega) (by omega) hj6
  refine short_two hm ha hb (1 / ((m : ℝ) + j)) (fun t t1 t2 => ?_)
  rw [← hρ] at t2
  refine wit_of_five hno ⟨le_trans hpin.1 t1, by linarith⟩ (fun s hs => ?_)
  have hb' := blk_bounds (hS s hs)
  have hsr : (s : ℝ) ≤ 2 * m + 12 := by exact_mod_cast hb'
  have hsρ : (s : ℝ) * ρ ≤ 1 / ((m : ℝ) + 6) := by
    refine le_trans (mul_le_mul_of_nonneg_right hsr ρ0.le) (le_of_eq ?_)
    rw [hρ]; field_simp
  have hj1 : 1 / ((m : ℝ) + 6) ≤ 1 / ((m : ℝ) + j) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have z : (s : ℝ) * 0 = 0 := mul_zero _
  have e : t = 1 / ((m : ℝ) + j) + (t - 1 / ((m : ℝ) + j)) := by ring
  rw [e]
  refine side_good hm (by omega) hj6 (hS s hs) 0 ρ _ (by linarith) (by linarith)
    (by rw [z]; positivity) (le_trans hsρ hj1) (fun _ => ?_) (fun h => ?_)
  · rw [z, sub_nonneg]; exact hj1
  · have : s = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul, sub_nonneg]; exact hj1

/-- The left side of pivot `j ≤ 5` cannot be free of blockers. -/
theorem open_left {m j a b : ℕ} (hm : 104 ≤ m) (hj : 1 ≤ j) (hj5 : j ≤ 5)
    (ha : m * (m + 4) < 5 * a) (hb : m * (m + 4) < 5 * b) (S : List ℕ)
    (hS : ∀ s ∈ S, Blk m j 0 (2 * m + 12) s) (hno : ¬ Wit5 m (S ++ [a, b])) : False := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  set ρ : ℝ := 1 / (((m : ℝ) + 6) * (2 * m + 12)) with hρ
  have ρ0 : 0 < ρ := by positivity
  have hρw : ρ ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6) := by
    have e : 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6)
        = (6 - j) / (((m : ℝ) + 6) * (m + j)) := by field_simp; ring
    rw [e, hρ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 : (m : ℝ) + j ≤ 1 * (2 * m + 12) := by linarith
    have h2 : 1 * (2 * (m : ℝ) + 12) ≤ (6 - j) * (2 * m + 12) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_left (le_trans h1 h2)
      (show (0:ℝ) ≤ (m:ℝ) + 6 by positivity)
    linear_combination this
  have hpin := pivot_inW (m := m) (j := j) (by omega) hj (by omega)
  refine short_two hm ha hb (1 / ((m : ℝ) + j) - ρ) (fun t t1 t2 => ?_)
  rw [← hρ] at t2
  rw [sub_add_cancel] at t2
  refine wit_of_five hno ⟨by linarith, le_trans t2 hpin.2⟩ (fun s hs => ?_)
  have hb' := blk_bounds (hS s hs)
  have hsr : (s : ℝ) ≤ 2 * m + 12 := by exact_mod_cast hb'
  have hsρ : (s : ℝ) * ρ ≤ 1 / ((m : ℝ) + 6) := by
    refine le_trans (mul_le_mul_of_nonneg_right hsr ρ0.le) (le_of_eq ?_)
    rw [hρ]; field_simp
  have hj1 : 1 / ((m : ℝ) + 6) ≤ 1 / ((m : ℝ) + j) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have z : (s : ℝ) * 0 = 0 := mul_zero _
  have e : t = 1 / ((m : ℝ) + j) + (t - 1 / ((m : ℝ) + j)) := by ring
  rw [e]
  refine side_good hm hj (by omega) (hS s hs) ρ 0 _ (by linarith) (by linarith)
    (le_trans hsρ hj1) (by rw [z]; positivity) (fun h => ?_) (fun _ => ?_)
  · have : s = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul, sub_nonneg]; exact hj1
  · rw [z, sub_nonneg]; exact hj1

/-! ### Blocked pivots -/

noncomputable def hw5 (m j s : ℕ) : ℝ := (6 - j) / (((m : ℝ) + j) * ((m : ℝ) + 6) * s)

/-- The data of a blocked pivot `j ≤ 5`: both half widths come from blockers. -/
structure Piv (m j sm sp a b : ℕ) : Prop where
  hj : 1 ≤ j
  hj5 : j ≤ 5
  sm_lo : m ≤ sm
  sm_hi : sm ≤ 2 * m + 12
  sp_lo : m ≤ sp
  sp_hi : sp ≤ 2 * m + 12
  cover : Cover (m + 6) a b (1 / ((m : ℝ) + j)) (hw5 m j sm) (hw5 m j sp)

theorem mk_piv {m j sm sp a b : ℕ} (hm : 104 ≤ m) (hj : 1 ≤ j) (hj5 : j ≤ 5)
    (l1 : m ≤ sm) (u1 : sm ≤ 2 * m + 12) (l2 : m ≤ sp) (u2 : sp ≤ 2 * m + 12)
    (hsp : j = 1 → sp = m)
    (ha : m * (m + 4) < 5 * a) (hb : m * (m + 4) < 5 * b) (S : List ℕ)
    (hS : ∀ s ∈ S, Blk m j sm sp s) (hno : ¬ Wit5 m (S ++ [a, b])) :
    Piv m j sm sp a b := by
  refine ⟨hj, hj5, l1, u1, l2, u2, ?_⟩
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have pos : ∀ s : ℕ, m ≤ s → 0 < hw5 m j s := by
    intro s hs
    have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    unfold hw5
    exact div_pos (by linarith) (by positivity)
  have anti : ∀ s : ℕ, m ≤ s → hw5 m j s ≤ hw5 m j m := by
    intro s hs
    have : (m : ℝ) ≤ s := by exact_mod_cast hs
    unfold hw5
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left this (by positivity))
  have hlo : hw5 m j sm ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6) := by
    refine le_trans (anti sm l1) ?_
    have e : 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6)
        = (6 - j) / (((m : ℝ) + j) * ((m : ℝ) + 6)) := by field_simp; ring
    rw [e]; unfold hw5
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hhi : 1 / ((m : ℝ) + j) + hw5 m j sp
      ≤ ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6)) := by
    rcases eq_or_lt_of_le hj with h1 | h1
    · rw [hsp h1.symm]
      apply le_of_eq
      unfold hw5
      rw [← h1]; push_cast; field_simp; ring
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast h1
    have h2 : 1 / ((m : ℝ) + j) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : hw5 m j sp ≤ 5 / (((m : ℝ) + 2) * ((m : ℝ) + 6) * m) := by
      refine le_trans (anti sp l2) ?_
      unfold hw5
      refine le_trans (div_le_div_of_nonneg_right (show (6:ℝ) - j ≤ 5 by linarith)
        (by positivity)) ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hm0.le)
    have e : ((m : ℝ) + 5) / ((m : ℝ) * ((m : ℝ) + 6))
        - (1 / ((m : ℝ) + 2) + 5 / (((m : ℝ) + 2) * ((m : ℝ) + 6) * m))
        = ((m : ℝ) + 5) / (((m : ℝ) + 2) * ((m : ℝ) + 6) * m) := by field_simp; ring
    have : 0 ≤ ((m : ℝ) + 5) / (((m : ℝ) + 2) * ((m : ℝ) + 6) * m) := by positivity
    linarith
  have hpin := pivot_inW (m := m) (j := j) (by omega) hj (by omega)
  refine ⟨by omega, a0, b0, pos sm l1, pos sp l2, fun t t1 t2 => ?_⟩
  refine wit_of_five hno ⟨by linarith, le_trans t2 hhi⟩ (fun s hs => ?_)
  have hb' := blk_bounds (hS s hs)
  have hsr : (s : ℝ) ≤ 2 * m + 12 := by exact_mod_cast hb'
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  -- `s · half width ≤ 1/(m+j)`, with the margin when `s` is not above the blocker
  have wide : ∀ u : ℕ, m ≤ u → (s : ℝ) * hw5 m j u ≤ 1 / ((m : ℝ) + j) := by
    intro u hu
    refine le_trans (mul_le_mul_of_nonneg_left (anti u hu) hs0) ?_
    have e : (s : ℝ) * hw5 m j m
        = (s * (6 - j)) / (((m : ℝ) + 6) * m) / (m + j) := by
      unfold hw5; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_one (by positivity)]
    have h1 : (s : ℝ) * (6 - j) ≤ (2 * m + 12) * 5 :=
      mul_le_mul hsr (by linarith) (by linarith) (by positivity)
    nlinarith
  have tight : ∀ u : ℕ, m ≤ u → s ≤ u →
      (s : ℝ) * hw5 m j u ≤ 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6) := by
    intro u hu hsu
    have u0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
    have e : 1 / ((m : ℝ) + j) - 1 / ((m : ℝ) + 6) = u * hw5 m j u := by
      unfold hw5; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hsu' (pos u hu).le
  have e : t = 1 / ((m : ℝ) + j) + (t - 1 / ((m : ℝ) + j)) := by ring
  rw [e]
  exact side_good hm hj (by omega) (hS s hs) (hw5 m j sm) (hw5 m j sp) _ (by linarith)
    (by linarith) (wide sm l1) (wide sp l2) (tight sm l1) (tight sp l2)

/-- The two half widths are within a factor `3`, and bounded. -/
theorem hw_facts {m j sm sp a b : ℕ} (hm : 104 ≤ m) (P : Piv m j sm sp a b) :
    hw5 m j sm + hw5 m j sp ≤ (((m + 6 : ℕ) : ℝ) - 2) * hw5 m j sm ∧
    hw5 m j sm + hw5 m j sp ≤ (((m + 6 : ℕ) : ℝ) - 2) * hw5 m j sp ∧
    hw5 m j sm + hw5 m j sp ≤ 10 / ((m : ℝ) ^ 3) := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast P.hj
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast P.hj5
  have ratio : ∀ u v : ℕ, m ≤ u → u ≤ 2 * m + 12 → m ≤ v → v ≤ 2 * m + 12 →
      hw5 m j v ≤ 3 * hw5 m j u := by
    intro u v lu uu lv uv
    have u0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have v0 : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    have h3 : (u : ℝ) ≤ 3 * v := by exact_mod_cast (show u ≤ 3 * v by omega)
    unfold hw5
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h3
      (show (0:ℝ) ≤ (6 - j) * (((m : ℝ) + j) * ((m : ℝ) + 6)) from
        mul_nonneg (by linarith) (by positivity))
    linear_combination this
  have pm := P.cover.hm
  have pp := P.cover.hp
  have r1 := ratio sm sp P.sm_lo P.sm_hi P.sp_lo P.sp_hi
  have r2 := ratio sp sm P.sp_lo P.sp_hi P.sm_lo P.sm_hi
  have hN : (108 : ℝ) ≤ ((m + 6 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have b1 := mul_le_mul_of_nonneg_right hN pm.le
  have b2 := mul_le_mul_of_nonneg_right hN pp.le
  refine ⟨by linarith, by linarith, ?_⟩
  have one : ∀ u : ℕ, m ≤ u → hw5 m j u ≤ 5 / ((m : ℝ) ^ 3) := by
    intro u lu
    have h : (m : ℝ) ≤ u := by exact_mod_cast lu
    unfold hw5
    refine le_trans (div_le_div_of_nonneg_right (show (6:ℝ) - j ≤ 5 by linarith)
      (by positivity)) ?_
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have : (m : ℝ) ^ 3 = m * m * m := by ring
    rw [this]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hm0.le (by positivity)) h
      hm0.le (by positivity)
  have e : (10 : ℝ) / (m : ℝ) ^ 3 = 5 / (m : ℝ) ^ 3 + 5 / (m : ℝ) ^ 3 := by ring
  have := one sm P.sm_lo
  have := one sp P.sp_lo
  linarith

/-- Both small: a witness with the direct bound. -/
theorem piv_direct {m j sm sp a b B x : ℕ} (P : Piv m j sm sp a b) (hm : 104 ≤ m)
    (hB1 : sm ≤ B) (hB2 : sp ≤ B)
    (h : (x : ℝ) * (((m + 6 : ℕ) : ℝ) * min (hw5 m j sm) (hw5 m j sp)) ≤ 1) :
    x * (6 - j) ≤ (m + j) * B := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast P.hj5
  have hB0 : (0 : ℝ) < B := by
    have := P.sm_lo
    exact_mod_cast (show 0 < B by omega)
  have low : ∀ u : ℕ, m ≤ u → u ≤ B → hw5 m j B ≤ hw5 m j u := by
    intro u lu uB
    have u0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have : (u : ℝ) ≤ B := by exact_mod_cast uB
    unfold hw5
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left this (by positivity))
  have hmin : hw5 m j B ≤ min (hw5 m j sm) (hw5 m j sp) :=
    le_min (low sm P.sm_lo hB1) (low sp P.sp_lo hB2)
  have h2 := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (m + 6))) (Nat.cast_nonneg x)) h
  have e : (x : ℝ) * (((m + 6 : ℕ) : ℝ) * hw5 m j B)
      = (x * (6 - j)) / (((m : ℝ) + j) * B) := by
    unfold hw5; push_cast; field_simp
  rw [e, div_le_one (by positivity)] at h2
  have e6 : ((6 - j : ℕ) : ℝ) = 6 - j := by
    rw [Nat.cast_sub (by have := P.hj5; omega)]; norm_num
  have : ((x * (6 - j) : ℕ) : ℝ) ≤ (((m + j) * B : ℕ) : ℝ) := by
    rw [Nat.cast_mul, e6, Nat.cast_mul, Nat.cast_add]; exact h2
  exact_mod_cast this

/-- A witness is never big at any pivot. -/
theorem wit_not_big {m i j sm sp sm' sp' a b x : ℕ} (hm : 104 ≤ m)
    (P : Piv m i sm sp a b) (Q : Piv m j sm' sp' a b)
    (big : ¬ Small (m + 6) x (hw5 m i sm) (hw5 m i sp))
    (w : IsWit (m + 6) (m + j) x (hw5 m j sm') (hw5 m j sp')) : False := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have f := hw_facts hm Q
  have pm := Q.cover.hm
  have pp := Q.cover.hp
  -- every witness satisfies `x N min ≤ 2`
  have two : (x : ℝ) * (((m + 6 : ℕ) : ℝ) * min (hw5 m j sm') (hw5 m j sp')) ≤ 2 := by
    rcases w.2 with h | h
    · linarith
    have hN : (((m + 6 : ℕ) : ℝ) - 2) = m + 4 := by push_cast; ring
    rw [hN] at h
    have mm : min (hw5 m j sm') (hw5 m j sp') ≤ max (hw5 m j sm') (hw5 m j sp') :=
      min_le_max
    have sum : hw5 m j sm' + hw5 m j sp' ≤ 2 * max (hw5 m j sm') (hw5 m j sp') := by
      have := le_max_left (hw5 m j sm') (hw5 m j sp')
      have := le_max_right (hw5 m j sm') (hw5 m j sp')
      linarith
    have mx0 : 0 ≤ max (hw5 m j sm') (hw5 m j sp') := le_trans pm.le (le_max_left _ _)
    have half : max (hw5 m j sm') (hw5 m j sp') / 2 ≤ max (hw5 m j sm') (hw5 m j sp')
        - 2 * (hw5 m j sm' + hw5 m j sp') / ((m : ℝ) + 4) := by
      have : 2 * (hw5 m j sm' + hw5 m j sp') / ((m : ℝ) + 4)
          ≤ max (hw5 m j sm') (hw5 m j sp') / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ m + 4 by linarith) mx0
        nlinarith
      linarith
    have : min (hw5 m j sm') (hw5 m j sp') / 2 ≤ max (hw5 m j sm') (hw5 m j sp')
        - 2 * (hw5 m j sm' + hw5 m j sp') / ((m : ℝ) + 4) :=
      le_trans (by linarith) half
    have := le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (m + 6))) hx0) h
    linear_combination 2 * this
  have bound : x * (6 - j) ≤ (m + j) * (2 * (2 * m + 12)) := by
    -- same computation as `piv_direct`, with right side `2`
    have low : ∀ u : ℕ, m ≤ u → u ≤ 2 * m + 12 → hw5 m j (2 * m + 12) ≤ hw5 m j u := by
      intro u lu uB
      have u0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have hu : (u : ℝ) ≤ ((2 * m + 12 : ℕ) : ℝ) := by exact_mod_cast uB
      have : (j : ℝ) ≤ 5 := by exact_mod_cast Q.hj5
      unfold hw5
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left hu (by positivity))
    have hmin : hw5 m j (2 * m + 12) ≤ min (hw5 m j sm') (hw5 m j sp') :=
      le_min (low sm' Q.sm_lo Q.sm_hi) (low sp' Q.sp_lo Q.sp_hi)
    have h2 := le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (m + 6))) hx0) two
    have e : (x : ℝ) * (((m + 6 : ℕ) : ℝ) * hw5 m j (2 * m + 12))
        = (x * (6 - j)) / (((m : ℝ) + j) * (2 * m + 12)) := by
      unfold hw5; push_cast; field_simp
    have hd : (0 : ℝ) < ((m : ℝ) + j) * (2 * m + 12) := by positivity
    rw [e, div_le_iff₀ hd] at h2
    have e6 : ((6 - j : ℕ) : ℝ) = 6 - j := by
      rw [Nat.cast_sub (by have := Q.hj5; omega)]; norm_num
    have : ((x * (6 - j) : ℕ) : ℝ) ≤ (((m + j) * (2 * (2 * m + 12)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, e6]; push_cast
      linear_combination h2
    exact_mod_cast this
  have xb : (x : ℝ) ≤ 4 * ((m : ℝ) + 6) ^ 2 := by
    have h1 : x ≤ x * (6 - j) := Nat.le_mul_of_pos_right _ (by have := Q.hj5; omega)
    have h2 : (m + j) * (2 * (2 * m + 12)) ≤ (m + 6) * (2 * (2 * m + 12)) :=
      Nat.mul_le_mul_right _ (by have := Q.hj5; omega)
    have h3 : x ≤ 4 * (m + 6) ^ 2 := by
      have e : (m + 6) * (2 * (2 * m + 12)) = 4 * (m + 6) ^ 2 := by ring
      omega
    exact_mod_cast h3
  -- but a big speed is of size `m³/11`
  have g := hw_facts hm P
  unfold Small at big
  have h1 := not_lt.1 big
  have h2 : (x : ℝ) * (hw5 m i sm + hw5 m i sp) ≤ x * (10 / (m : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left g.2.2 hx0
  have h3 : 2 / ((m + 6 : ℕ) : ℝ) ≤ 1 / 50 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have h4 : 49 / 50 ≤ (x : ℝ) * (10 / (m : ℝ) ^ 3) := by linarith
  have h5 : 49 * (m : ℝ) ^ 3 ≤ 500 * x := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h4
    linarith
  have h6 : 500 * (4 * ((m : ℝ) + 6) ^ 2) < 49 * (m : ℝ) ^ 3 := by
    have a : ((m : ℝ) + 6) ^ 2 ≤ (53 / 50) ^ 2 * m ^ 2 := by
      have : (m : ℝ) + 6 ≤ 53 / 50 * m + 0 := by linarith
      nlinarith
    have b : 104 * (m : ℝ) ^ 2 ≤ m ^ 3 := by
      have := mul_le_mul_of_nonneg_right hmr (sq_nonneg (m : ℝ))
      linear_combination this
    have : (0 : ℝ) < m ^ 2 := by positivity
    nlinarith
  linarith

theorem piv_wit {m j sm sp a b : ℕ} (hm : 104 ≤ m) (P : Piv m j sm sp a b) :
    IsWit (m + 6) (m + j) a (hw5 m j sm) (hw5 m j sp) ∨
      IsWit (m + 6) (m + j) b (hw5 m j sm) (hw5 m j sp) := by
  have f := hw_facts hm P
  exact witness (q := m + j) ⟨by have := P.hj; omega, by have := P.hj5; omega,
    by push_cast; ring⟩ P.cover f.1 f.2.1

/-- Either some speed is big at one of the two pivots, or both are small at the first. -/
theorem piv_both {m j sm sp a b : ℕ} (P : Piv m j sm sp a b)
    (sa : Small (m + 6) a (hw5 m j sm) (hw5 m j sp))
    (sb : Small (m + 6) b (hw5 m j sm) (hw5 m j sp)) :
    ((m + j) ∣ a ∧ (a : ℝ) * (((m + 6 : ℕ) : ℝ) * min (hw5 m j sm) (hw5 m j sp)) ≤ 1) ∨
    ((m + j) ∣ b ∧ (b : ℝ) * (((m + 6 : ℕ) : ℝ) * min (hw5 m j sm) (hw5 m j sp)) ≤ 1) :=
  both_small (q := m + j) ⟨by have := P.hj; omega, by have := P.hj5; omega,
    by push_cast; ring⟩ P.cover sa sb

theorem Piv.swap {m j sm sp a b : ℕ} (P : Piv m j sm sp a b) : Piv m j sm sp b a :=
  ⟨P.hj, P.hj5, P.sm_lo, P.sm_hi, P.sp_lo, P.sp_hi, P.cover.swap⟩

/-- If `x` is big at some pivot, then `y` is a witness at every pivot. -/
theorem other_wit {m i j sm sp sm' sp' x y : ℕ} (hm : 104 ≤ m)
    (P : Piv m i sm sp x y) (Q : Piv m j sm' sp' x y)
    (big : ¬ Small (m + 6) x (hw5 m i sm) (hw5 m i sp)) :
    IsWit (m + 6) (m + j) y (hw5 m j sm') (hw5 m j sp') := by
  rcases piv_wit hm Q with w | w
  · exact (wit_not_big hm P Q big w).elim
  · exact w

/-- Mixed bound when the right side is the wider one and the widths allow `1/(m+B)`. -/
theorem piv_mixed {m j sm sp a b B x : ℕ} (P : Piv m j sm sp a b) (hm : 104 ≤ m)
    (hord : sp ≤ sm) (hBm : sm ≤ B)
    (he : hw5 m j B ≤ hw5 m j sp - 2 * (hw5 m j sm + hw5 m j sp) / ((m : ℝ) + 4))
    (w : IsWit (m + 6) (m + j) x (hw5 m j sm) (hw5 m j sp)) :
    x * (6 - j) ≤ (m + j) * B := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast P.hj5
  have sp0 : (0 : ℝ) < sp := by
    have := P.sp_lo
    exact_mod_cast (show 0 < sp by omega)
  have le : hw5 m j sm ≤ hw5 m j sp := by
    have : (sp : ℝ) ≤ sm := by exact_mod_cast hord
    unfold hw5
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left this (by positivity))
  rcases w.2 with h | h
  · exact piv_direct P hm hBm (le_trans hord hBm) h
  have hN : (((m + 6 : ℕ) : ℝ) - 2) = m + 4 := by push_cast; ring
  rw [hN, max_eq_right le] at h
  have h2 := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (m + 6))) (Nat.cast_nonneg x)) h
  have hB0 : (0 : ℝ) < B := by
    have := P.sm_lo
    exact_mod_cast (show 0 < B by omega)
  have e : (x : ℝ) * (((m + 6 : ℕ) : ℝ) * hw5 m j B)
      = (x * (6 - j)) / (((m : ℝ) + j) * B) := by
    unfold hw5; push_cast; field_simp
  rw [e, div_le_one (by positivity)] at h2
  have e6 : ((6 - j : ℕ) : ℝ) = 6 - j := by
    rw [Nat.cast_sub (by have := P.hj5; omega)]; norm_num
  have : ((x * (6 - j) : ℕ) : ℝ) ≤ (((m + j) * B : ℕ) : ℝ) := by
    rw [Nat.cast_mul, e6, Nat.cast_mul, Nat.cast_add]; exact h2
  exact_mod_cast this

/-- Pivot `1` (right side = end of the window): every witness has `5x ≤ (m+1) max(sm, m+4)`. -/
theorem bound_one {m sm a b x : ℕ} (hm : 104 ≤ m) (P : Piv m 1 sm m a b)
    (w : IsWit (m + 6) (m + 1) x (hw5 m 1 sm) (hw5 m 1 m)) :
    x * 5 ≤ (m + 1) * max sm (m + 4) := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have sm0 : (0 : ℝ) < sm := by
    have := P.sm_lo
    exact_mod_cast (show 0 < sm by omega)
  have lo := P.sm_lo
  have le : hw5 m 1 sm ≤ hw5 m 1 m := by
    have : (m : ℝ) ≤ sm := by exact_mod_cast lo
    unfold hw5
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left this (by positivity))
  rcases w.2 with h | h
  · exact piv_direct P hm (le_max_left _ _) (le_trans lo (le_max_left _ _)) h
  refine le_trans ?_ (Nat.mul_le_mul_left _ (le_max_right sm (m + 4)))
  have hN : (((m + 6 : ℕ) : ℝ) - 2) = m + 4 := by push_cast; ring
  rw [hN, max_eq_right le] at h
  have he : hw5 m 1 (m + 4) ≤ hw5 m 1 m
      - 2 * (hw5 m 1 sm + hw5 m 1 m) / ((m : ℝ) + 4) := by
    have a1 : 2 * (hw5 m 1 sm + hw5 m 1 m) / ((m : ℝ) + 4)
        ≤ 4 * hw5 m 1 m / ((m : ℝ) + 4) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have a2 : hw5 m 1 m - 4 * hw5 m 1 m / ((m : ℝ) + 4) = hw5 m 1 (m + 4) := by
      unfold hw5; push_cast; field_simp; ring
    linarith
  have h2 := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (m + 6))) (Nat.cast_nonneg x)) h
  have e : (x : ℝ) * (((m + 6 : ℕ) : ℝ) * hw5 m 1 (m + 4))
      = (x * 5) / (((m : ℝ) + 1) * (m + 4)) := by
    unfold hw5; push_cast; field_simp; ring
  rw [e, div_le_one (by positivity)] at h2
  have : ((x * 5 : ℕ) : ℝ) ≤ (((m + 1) * (m + 4) : ℕ) : ℝ) := by
    push_cast; exact h2
  exact_mod_cast this

theorem lcm_le {m i j x g : ℕ} (hij : i < j) (hx : 0 < x) (hg : j - i ≤ g)
    (h1 : (m + i) ∣ x) (h2 : (m + j) ∣ x) : (m + i) * (m + j) ≤ g * x := by
  have h := pair_lcm (show m + i < m + j by omega) hx h1 h2
  exact le_trans h (Nat.mul_le_mul_right _ (by omega))

/-! ### The configurations -/

/-- Configurations with `m+2` blocking the left side of pivot `1` (B, C, D, E, F). -/
theorem cfg_two {m j sm' sp' a b : ℕ} (hm : 104 ≤ m) (ha : m * (m + 4) < 5 * a)
    (hb : m * (m + 4) < 5 * b) (P : Piv m 1 (m + 2) m a b) (Q : Piv m j sm' sp' a b)
    (hj : j = 3 ∨ j = 4) : False := by
  have big : ∀ x y : ℕ, m * (m + 4) < 5 * y → 0 < y → Piv m 1 (m + 2) m x y →
      Piv m j sm' sp' x y →
      ¬ Small (m + 6) x (hw5 m 1 (m + 2)) (hw5 m 1 m) → False := by
    intro x y hy y0 P Q hx
    have w1 := other_wit hm P P hx
    have wj := other_wit hm P Q hx
    have b1 := bound_one hm P w1
    rw [max_eq_right (show m + 2 ≤ m + 4 by omega)] at b1
    have hl := lcm_le (m := m) (i := 1) (j := j) (g := j - 1) (by omega) y0 le_rfl w1.1 wj.1
    have h3 : (j - 1) * y ≤ 3 * y := Nat.mul_le_mul_right _ (by omega)
    have h4 : (m + 1) * (m + 3) ≤ (m + 1) * (m + j) := Nat.mul_le_mul_left _ (by omega)
    have h5 : (m + 1) * (m + 4) < (m + 1) * (m + 3) + (m + 1) * (m + 3) := by
      rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rcases hj with rfl | rfl
    · omega
    · have h6 : (m + 1) * (m + 3) ≤ (m + 1) * (m + 4) := Nat.mul_le_mul_left _ (by omega)
      omega
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  by_cases sa : Small (m + 6) a (hw5 m 1 (m + 2)) (hw5 m 1 m)
  swap
  · exact big a b hb b0 P Q sa
  by_cases sb : Small (m + 6) b (hw5 m 1 (m + 2)) (hw5 m 1 m)
  swap
  · exact big b a ha a0 P.swap Q.swap sb
  have key : ∀ x : ℕ, m * (m + 4) < 5 * x →
      (x : ℝ) * (((m + 6 : ℕ) : ℝ) * min (hw5 m 1 (m + 2)) (hw5 m 1 m)) ≤ 1 → False := by
    intro x hx h
    have := piv_direct P hm (B := m + 2) le_rfl (by omega) h
    have e : (m + 1) * (m + 2) + m = m * (m + 4) + 2 := by ring
    omega
  rcases piv_both P sa sb with ⟨_, h⟩ | ⟨_, h⟩
  · exact key a ha h
  · exact key b hb h

/-- Configuration A: `{m+1, m+3, m+5}`. -/
theorem cfg_A {m a b : ℕ} (hm : 104 ≤ m) (ha : m * (m + 4) < 5 * a)
    (hb : m * (m + 4) < 5 * b) (P : Piv m 2 (m + 3) (m + 1) a b)
    (Q : Piv m 4 (m + 5) (m + 3) a b) (hN : (m + 6) ∣ a ∨ (m + 6) ∣ b) : False := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  -- a speed divisible by two of the moduli is too large
  have p24 : ∀ x : ℕ, 0 < x → (m + 2) ∣ x → (m + 4) ∣ x → x * 4 ≤ (m + 2) * (m + 5) →
      False := by
    intro x x0 h1 h2 h
    have := lcm_le (m := m) (i := 2) (j := 4) (g := 2) (by omega) x0 (by omega) h1 h2
    have : (m + 2) * (m + 5) < (m + 2) * (m + 4) + (m + 2) * (m + 4) := by
      rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have big : ∀ x y : ℕ, 0 < y → Piv m 2 (m + 3) (m + 1) x y → Piv m 4 (m + 5) (m + 3) x y →
      ∀ i sm sp, Piv m i sm sp x y →
      ¬ Small (m + 6) x (hw5 m i sm) (hw5 m i sp) → False := by
    intro x y y0 P Q i sm sp R hx
    have w2 := other_wit hm R P hx
    have w4 := other_wit hm R Q hx
    refine p24 y y0 w2.1 w4.1 (piv_mixed P hm (by omega) (by omega) (B := m + 5) ?_ w2)
    have m0 : (0 : ℝ) < m := by linarith
    have e : hw5 m 2 (m + 1) - 2 * (hw5 m 2 (m + 3) + hw5 m 2 (m + 1)) / ((m : ℝ) + 4)
        - hw5 m 2 (m + 5)
        = 4 / (((m : ℝ) + 2) * (m + 6))
          * (8 / (((m : ℝ) + 1) * (m + 3) * (m + 4) * (m + 5))) := by
      unfold hw5; push_cast; field_simp; ring
    have : 0 ≤ 4 / (((m : ℝ) + 2) * (m + 6))
          * (8 / (((m : ℝ) + 1) * (m + 3) * (m + 4) * (m + 5))) := by positivity
    linarith
  by_cases sa : Small (m + 6) a (hw5 m 2 (m + 3)) (hw5 m 2 (m + 1))
  swap
  · exact big a b b0 P Q _ _ _ P sa
  by_cases sb : Small (m + 6) b (hw5 m 2 (m + 3)) (hw5 m 2 (m + 1))
  swap
  · exact big b a a0 P.swap Q.swap _ _ _ P.swap sb
  by_cases ta : Small (m + 6) a (hw5 m 4 (m + 5)) (hw5 m 4 (m + 3))
  swap
  · exact big a b b0 P Q _ _ _ Q ta
  by_cases tb : Small (m + 6) b (hw5 m 4 (m + 5)) (hw5 m 4 (m + 3))
  swap
  · exact big b a a0 P.swap Q.swap _ _ _ Q.swap tb
  have d2 : ∀ x : ℕ, (x : ℝ) * (((m + 6 : ℕ) : ℝ)
      * min (hw5 m 2 (m + 3)) (hw5 m 2 (m + 1))) ≤ 1 → x * 4 ≤ (m + 2) * (m + 3) :=
    fun x h => piv_direct P hm (B := m + 3) le_rfl (by omega) h
  have d4 : ∀ x : ℕ, (x : ℝ) * (((m + 6 : ℕ) : ℝ)
      * min (hw5 m 4 (m + 5)) (hw5 m 4 (m + 3))) ≤ 1 → x * 2 ≤ (m + 4) * (m + 5) :=
    fun x h => piv_direct Q hm (B := m + 5) le_rfl (by omega) h
  have p2N : ∀ x : ℕ, 0 < x → (m + 2) ∣ x → (m + 6) ∣ x → x * 4 ≤ (m + 2) * (m + 3) →
      False := by
    intro x x0 h1 h2 h
    have := lcm_le (m := m) (i := 2) (j := 6) (g := 4) (by omega) x0 (by omega) h1 h2
    have : (m + 2) * (m + 3) < (m + 2) * (m + 6) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have p4N : ∀ x : ℕ, 0 < x → (m + 4) ∣ x → (m + 6) ∣ x → x * 2 ≤ (m + 4) * (m + 5) →
      False := by
    intro x x0 h1 h2 h
    have := lcm_le (m := m) (i := 4) (j := 6) (g := 2) (by omega) x0 (by omega) h1 h2
    have : (m + 4) * (m + 5) < (m + 4) * (m + 6) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have up : ∀ x : ℕ, x * 4 ≤ (m + 2) * (m + 3) → x * 4 ≤ (m + 2) * (m + 5) :=
    fun x h => le_trans h (Nat.mul_le_mul_left _ (by omega))
  rcases piv_both P sa sb with ⟨u, h⟩ | ⟨u, h⟩ <;>
    rcases piv_both Q ta tb with ⟨v, k⟩ | ⟨v, k⟩
  · rcases hN with n | n
    · exact p2N a a0 u n (d2 a h)
    · exact p24 a a0 u v (up a (d2 a h))
  · rcases hN with n | n
    · exact p2N a a0 u n (d2 a h)
    · exact p4N b b0 v n (d4 b k)
  · rcases hN with n | n
    · exact p4N a a0 v n (d4 a k)
    · exact p2N b b0 u n (d2 b h)
  · rcases hN with n | n
    · exact p24 b b0 u v (up b (d2 b h))
    · exact p2N b b0 u n (d2 b h)

/-- Configuration G: `{m+3, m+5, 2m+3}`. -/
theorem cfg_G {m a b : ℕ} (hm : 104 ≤ m) (ha : m * (m + 4) < 5 * a)
    (hb : m * (m + 4) < 5 * b) (P : Piv m 1 (2 * m + 3) m a b)
    (Q : Piv m 2 (m + 3) (2 * m + 3) a b) (R : Piv m 4 (m + 5) (m + 3) a b)
    (hN : (m + 6) ∣ a ∨ (m + 6) ∣ b) : False := by
  have hmr : (104 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have p12 : ∀ x : ℕ, 0 < x → (m + 1) ∣ x → (m + 2) ∣ x →
      x * 5 ≤ (m + 1) * (2 * m + 3) → False := by
    intro x x0 h1 h2 h
    have := lcm_le (m := m) (i := 1) (j := 2) (g := 1) (by omega) x0 (by omega) h1 h2
    have : (m + 1) * (2 * m + 3) < (m + 1) * (m + 2) + (m + 1) * (m + 2) := by
      rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have big : ∀ x y : ℕ, 0 < y → Piv m 1 (2 * m + 3) m x y →
      Piv m 2 (m + 3) (2 * m + 3) x y → ∀ i sm sp, Piv m i sm sp x y →
      ¬ Small (m + 6) x (hw5 m i sm) (hw5 m i sp) → False := by
    intro x y y0 P Q i sm sp S hx
    have w1 := other_wit hm S P hx
    have w2 := other_wit hm S Q hx
    have b1 := bound_one hm P w1
    rw [max_eq_left (show m + 4 ≤ 2 * m + 3 by omega)] at b1
    exact p12 y y0 w1.1 w2.1 b1
  by_cases sa : Small (m + 6) a (hw5 m 1 (2 * m + 3)) (hw5 m 1 m)
  swap
  · exact big a b b0 P Q _ _ _ P sa
  by_cases sb : Small (m + 6) b (hw5 m 1 (2 * m + 3)) (hw5 m 1 m)
  swap
  · exact big b a a0 P.swap Q.swap _ _ _ P.swap sb
  by_cases ta : Small (m + 6) a (hw5 m 2 (m + 3)) (hw5 m 2 (2 * m + 3))
  swap
  · exact big a b b0 P Q _ _ _ Q ta
  by_cases tb : Small (m + 6) b (hw5 m 2 (m + 3)) (hw5 m 2 (2 * m + 3))
  swap
  · exact big b a a0 P.swap Q.swap _ _ _ Q.swap tb
  by_cases ua : Small (m + 6) a (hw5 m 4 (m + 5)) (hw5 m 4 (m + 3))
  swap
  · exact big a b b0 P Q _ _ _ R ua
  by_cases ub : Small (m + 6) b (hw5 m 4 (m + 5)) (hw5 m 4 (m + 3))
  swap
  · exact big b a a0 P.swap Q.swap _ _ _ R.swap ub
  -- all small: direct bounds at the three pivots
  have key : ∀ y z : ℕ, 0 < y → 0 < z → (m + 1) ∣ y → y * 5 ≤ (m + 1) * (2 * m + 3) →
      (m + 2) ∣ z → z * 4 ≤ (m + 2) * (2 * m + 3) →
      (((m + 4) ∣ y ∧ y * 2 ≤ (m + 4) * (m + 5)) ∨
        ((m + 4) ∣ z ∧ z * 2 ≤ (m + 4) * (m + 5))) →
      ((m + 6) ∣ y ∨ (m + 6) ∣ z) →
      (∀ t, 1 / ((m : ℝ) + 1) - hw5 m 1 (2 * m + 3) ≤ t →
        t ≤ 1 / ((m : ℝ) + 1) + hw5 m 1 m →
        ¬ (Good (m + 6) ((y : ℝ) * t) ∧ Good (m + 6) ((z : ℝ) * t))) → False := by
    intro y z y0 z0 y1 yb z2 zb h4 hn cov
    have v4 : (m + 4) ∣ y ∧ y * 2 ≤ (m + 4) * (m + 5) := by
      rcases h4 with h | ⟨d, _⟩
      · exact h
      exfalso
      have := lcm_le (m := m) (i := 2) (j := 4) (g := 2) (by omega) z0 (by omega) z2 d
      have : (m + 2) * (2 * m + 3) < (m + 2) * (m + 4) + (m + 2) * (m + 4) := by
        rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    have nz : (m + 6) ∣ z := by
      rcases hn with d | d
      · exfalso
        have := lcm_le (m := m) (i := 4) (j := 6) (g := 2) (by omega) y0 (by omega) v4.1 d
        have : (m + 4) * (m + 5) < (m + 4) * (m + 6) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · exact d
    -- `y = lcm (m+1) (m+4) = (m+1)(m+4)/3`
    have ey : 3 * y = (m + 1) * (m + 4) := by
      have hl : Nat.lcm (m + 1) (m + 4) ∣ y := Nat.lcm_dvd y1 v4.1
      have hg : Nat.gcd (m + 1) (m + 4) ∣ 3 := by
        have := Nat.dvd_sub (Nat.gcd_dvd_right (m + 1) (m + 4))
          (Nat.gcd_dvd_left (m + 1) (m + 4))
        have e : m + 4 - (m + 1) = 3 := by omega
        rwa [e] at this
      have hm' := Nat.gcd_mul_lcm (m + 1) (m + 4)
      obtain ⟨k, hk⟩ := hl
      have P0 : 0 < (m + 1) * (m + 4) := Nat.mul_pos (by omega) (by omega)
      have big5 : (m + 1) * (2 * m + 3) * 3 < (m + 1) * (m + 4) * 10 := by
        have := Nat.mul_lt_mul_of_pos_left (show (2 * m + 3) * 3 < (m + 4) * 10 by omega)
          (show 0 < m + 1 by omega)
        simpa only [mul_assoc] using this
      rcases (Nat.dvd_prime Nat.prime_three).1 hg with g | g
      · exfalso
        rw [g, one_mul] at hm'
        have : (m + 1) * (m + 4) ≤ y := by
          rw [← hm']; exact Nat.le_of_dvd y0 ⟨k, hk⟩
        omega
      · rw [g] at hm'
        have k1 : k = 1 := by
          rcases Nat.lt_or_ge k 2 with h | h
          · rcases (show k = 0 ∨ k = 1 by omega) with h | h
            · rw [h, mul_zero] at hk; omega
            · exact h
          exfalso
          have : Nat.lcm (m + 1) (m + 4) * 2 ≤ y := by
            rw [hk]; exact Nat.mul_le_mul_left _ h
          omega
        rw [hk, k1, mul_one]; exact hm'
    -- `z = lcm (m+2) (m+6) = (m+2)(m+6)/4`, and `m ≡ 2 (mod 4)`
    have ez : 4 * z = (m + 2) * (m + 6) ∧ 4 ∣ (m + 2) := by
      have hl : Nat.lcm (m + 2) (m + 6) ∣ z := Nat.lcm_dvd z2 nz
      have hg : Nat.gcd (m + 2) (m + 6) ∣ 4 := by
        have := Nat.dvd_sub (Nat.gcd_dvd_right (m + 2) (m + 6))
          (Nat.gcd_dvd_left (m + 2) (m + 6))
        have e : m + 6 - (m + 2) = 4 := by omega
        rwa [e] at this
      have hm' := Nat.gcd_mul_lcm (m + 2) (m + 6)
      have g4 : Nat.gcd (m + 2) (m + 6) = 4 := by
        by_contra g
        have g2 : Nat.gcd (m + 2) (m + 6) ≤ 2 := by
          have h1 : Nat.gcd (m + 2) (m + 6) ≤ 4 := Nat.le_of_dvd (by norm_num) hg
          have h2 : Nat.gcd (m + 2) (m + 6) ≠ 3 := fun h => by
            rw [h] at hg; omega
          omega
        have h1 : (m + 2) * (m + 6) ≤ 2 * Nat.lcm (m + 2) (m + 6) := by
          rw [← hm']; exact Nat.mul_le_mul_right _ g2
        have h2 : Nat.lcm (m + 2) (m + 6) ≤ z := Nat.le_of_dvd z0 hl
        have h3 : (m + 2) * (2 * m + 3) < (m + 2) * (m + 6) * 2 := by
          rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      rw [g4] at hm'
      refine ⟨?_, g4 ▸ Nat.gcd_dvd_left _ _⟩
      obtain ⟨k, hk⟩ := hl
      have k1 : k = 1 := by
        rcases Nat.lt_or_ge k 2 with h | h
        · rcases (show k = 0 ∨ k = 1 by omega) with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        exfalso
        have h1 : Nat.lcm (m + 2) (m + 6) * 2 ≤ z := by
          rw [hk]; exact Nat.mul_le_mul_left _ h
        have h3 : (m + 2) * (2 * m + 3) < (m + 2) * (m + 6) * 2 := by
          rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      rw [hk, k1, mul_one]; exact hm'
    -- `z` is good on the whole of the first pivot interval
    have eyr : (y : ℝ) = (m + 1) * (m + 4) / 3 := by
      have : (3 : ℝ) * y = (m + 1) * (m + 4) := by exact_mod_cast ey
      linarith
    have ezr : (z : ℝ) = (m + 2) * (m + 6) / 4 := by
      have : (4 : ℝ) * z = (m + 2) * (m + 6) := by exact_mod_cast ez.1
      linarith
    obtain ⟨c, hc⟩ : ∃ c : ℕ, m + 7 = 4 * c + 1 := by
      obtain ⟨d, hd⟩ := ez.2
      exact ⟨d + 1, by omega⟩
    have hcr : (m : ℝ) = 4 * c - 6 := by
      have : (m : ℝ) + 7 = 4 * c + 1 := by exact_mod_cast hc
      linarith
    have gz : ∀ t, 1 / ((m : ℝ) + 1) - hw5 m 1 (2 * m + 3) ≤ t →
        t ≤ 1 / ((m : ℝ) + 1) + hw5 m 1 m → Good (m + 6) ((z : ℝ) * t) := by
      intro t t1 t2
      have z0r : (0 : ℝ) ≤ z := Nat.cast_nonneg z
      have base : (z : ℝ) * (1 / ((m : ℝ) + 1)) = c + 1 / 4 + 5 / (4 * (m + 1)) := by
        rw [ezr]
        have : (c : ℝ) = (m + 6) / 4 := by rw [hcr]; ring
        rw [this]; field_simp; ring
      have wp : (z : ℝ) * hw5 m 1 m = 5 * (m + 2) / (4 * (m * (m + 1))) := by
        rw [ezr]; unfold hw5; push_cast; field_simp; ring
      have wm : (z : ℝ) * hw5 m 1 (2 * m + 3) ≤ z * hw5 m 1 m := by
        refine mul_le_mul_of_nonneg_left ?_ z0r
        have : (m : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 2 * m + 3 by omega)
        unfold hw5
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left this (by positivity))
      have ws : 5 * ((m : ℝ) + 2) / (4 * (m * (m + 1))) ≤ 1 / 50 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have fs : 5 / (4 * ((m : ℝ) + 1)) ≤ 1 / 50 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have fs0 : 0 ≤ 5 / (4 * ((m : ℝ) + 1)) := by positivity
      have lo := mul_le_mul_of_nonneg_left t1 z0r
      have hi := mul_le_mul_of_nonneg_left t2 z0r
      rw [mul_sub, base] at lo
      rw [mul_add, base, wp] at hi
      rw [wp] at wm
      have e6 : 1 / (((m + 6 : ℕ)) : ℝ) ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
      refine ⟨(c : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast]; linarith
      · rw [Int.cast_natCast]; linarith
    have wpos : 0 < hw5 m 1 (2 * m + 3) := P.cover.hm
    have wpos' : 0 < hw5 m 1 m := P.cover.hp
    have bl := bad_len (N := m + 6) (w := y) (by omega) y0
      (1 / ((m : ℝ) + 1) - hw5 m 1 (2 * m + 3)) (1 / ((m : ℝ) + 1) + hw5 m 1 m)
      (by linarith) (fun t ht g => cov t ht.1 ht.2 ⟨g, gz t ht.1 ht.2⟩)
    have lw : 2 ≤ (1 / ((m : ℝ) + 1) + hw5 m 1 m
        - (1 / ((m : ℝ) + 1) - hw5 m 1 (2 * m + 3))) * (((m + 6 : ℕ) : ℝ) * y) := by
      have e : (1 / ((m : ℝ) + 1) + hw5 m 1 m
          - (1 / ((m : ℝ) + 1) - hw5 m 1 (2 * m + 3))) * (((m + 6 : ℕ) : ℝ) * y)
          = 5 * (m + 4) / (3 * m) + 5 * (m + 4) / (3 * (2 * m + 3)) := by
        rw [eyr]; unfold hw5; push_cast; field_simp; ring
      rw [e]
      have h1 : 5 / 3 ≤ 5 * ((m : ℝ) + 4) / (3 * m) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h2 : 1 / 2 ≤ 5 * ((m : ℝ) + 4) / (3 * (2 * m + 3)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    linarith
  have d1 : ∀ x : ℕ, (x : ℝ) * (((m + 6 : ℕ) : ℝ)
      * min (hw5 m 1 (2 * m + 3)) (hw5 m 1 m)) ≤ 1 → x * 5 ≤ (m + 1) * (2 * m + 3) :=
    fun x h => piv_direct P hm (B := 2 * m + 3) le_rfl (by omega) h
  have d2 : ∀ x : ℕ, (x : ℝ) * (((m + 6 : ℕ) : ℝ)
      * min (hw5 m 2 (m + 3)) (hw5 m 2 (2 * m + 3))) ≤ 1 →
      x * 4 ≤ (m + 2) * (2 * m + 3) :=
    fun x h => piv_direct Q hm (B := 2 * m + 3) (by omega) le_rfl h
  have d4 : ∀ x : ℕ, (x : ℝ) * (((m + 6 : ℕ) : ℝ)
      * min (hw5 m 4 (m + 5)) (hw5 m 4 (m + 3))) ≤ 1 → x * 2 ≤ (m + 4) * (m + 5) :=
    fun x h => piv_direct R hm (B := m + 5) le_rfl (by omega) h
  have covab := P.cover.cov
  have covba := P.swap.cover.cov
  simp only [Nat.cast_one] at covab covba
  have four : (((m + 4) ∣ a ∧ a * 2 ≤ (m + 4) * (m + 5)) ∨
      ((m + 4) ∣ b ∧ b * 2 ≤ (m + 4) * (m + 5))) := by
    rcases piv_both R ua ub with ⟨u, h⟩ | ⟨u, h⟩
    · exact Or.inl ⟨u, d4 a h⟩
    · exact Or.inr ⟨u, d4 b h⟩
  rcases piv_both P sa sb with ⟨u, h⟩ | ⟨u, h⟩ <;>
    rcases piv_both Q ta tb with ⟨v, k⟩ | ⟨v, k⟩
  · exact p12 a a0 u v (d1 a h)
  · exact key a b a0 b0 u (d1 a h) v (d2 b k) four hN covab
  · exact key b a b0 a0 u (d1 b h) v (d2 a k) four.symm hN.symm covba
  · exact p12 b b0 u v (d1 b h)

end LRSpectrumFull.J56
