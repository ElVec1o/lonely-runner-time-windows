/- J(6), two big speeds, `m ≥ 141`: four coded simple speeds, at least two of multiplier
one. -/
import LRSpectrumFull.J6.Two6C

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

theorem lin_dvd {m v : ℕ} {d : Dm} {o : ℕ} (hm : 141 ≤ m) (hv : 0 < v)
    (h : viol false d o = true) (a : Serves false m d v) (b : (m + o) ∣ v) : False := by
  have hole : isHole d = true := by
    have hv' := h
    unfold viol at hv'
    simp only [Bool.and_eq_true] at hv'
    unfold isHole
    rw [Bool.and_eq_true]
    exact ⟨hv'.1.1.1.1, hv'.1.1.1.2⟩
  exact viol_sound (f := false) hm hv h a.1 (a.2 hole) b

/-- Exceptional configuration `{m+3, m+4, m+6, 2m+3}`. -/
theorem exA_kill {m x y : ℕ} (hm : 141 ≤ m) (hx : 0 < x) (hy : 0 < y)
    (s1 : Serves false m ⟨1, (2,3), (1,0)⟩ x ∨ Serves false m ⟨1, (2,3), (1,0)⟩ y)
    (s2 : Serves false m ⟨2, (1,3), (2,3)⟩ x ∨ Serves false m ⟨2, (1,3), (2,3)⟩ y)
    (s5 : Serves false m ⟨5, (1,6), (1,4)⟩ x ∨ Serves false m ⟨5, (1,6), (1,4)⟩ y)
    (s7 : (m + 7) ∣ x ∨ (m + 7) ∣ y)
    (cov : ∀ t, HoleSet m 1 (spd m (2,3)) (spd m (1,0)) t →
      ¬ (Good (m + 7) (x * t) ∧ Good (m + 7) (y * t))) : False := by
  -- the two bad splits
  have core : ∀ u v : ℕ, 0 < u → 0 < v →
      (∀ t, HoleSet m 1 (spd m (2,3)) (spd m (1,0)) t →
        ¬ (Good (m + 7) (u * t) ∧ Good (m + 7) (v * t))) →
      Serves false m ⟨5, (1,6), (1,4)⟩ v →
      ((Serves false m ⟨2, (1,3), (2,3)⟩ v ∧ Serves false m ⟨1, (2,3), (1,0)⟩ u ∧
          (m + 7) ∣ u) ∨
        (Serves false m ⟨1, (2,3), (1,0)⟩ v ∧ Serves false m ⟨2, (1,3), (2,3)⟩ u ∧
          (m + 7) ∣ u)) → False := by
    intro u v u0 v0 cuv v5 h
    have t1 : ∀ w, Serves false m ⟨1, (2,3), (1,0)⟩ w → w * 6 ≤ (m + 1) * (2 * m + 3) := by
      intro w s
      have b : Tight m 1 (spd m (2,3)) (spd m (1,0)) w := s.2 rfl
      rcases b with b | b
      · exact b
      · refine le_trans b (Nat.mul_le_mul_left _ ?_)
        unfold spd; simp only; omega
    have t2 : ∀ w, Serves false m ⟨2, (1,3), (2,3)⟩ w → w * 5 ≤ (m + 2) * (2 * m + 3) := by
      intro w s
      have b : Tight m 2 (spd m (1,3)) (spd m (2,3)) w := s.2 rfl
      rcases b with b | b
      · refine le_trans b (Nat.mul_le_mul_left _ ?_)
        unfold spd; simp only; omega
      · exact b
    have v5d : (m + 5) ∣ v := v5.1
    rcases h with ⟨v2, u1, u7⟩ | ⟨v1, u2, u7⟩
    · have v2d : (m + 2) ∣ v := v2.1
      have u1d : (m + 1) ∣ u := u1.1
      -- block `{2,5}`: `3 ∣ m+2`
      have g1 := gcd_lower (q := m + 2) (p := m + 5) (g := Nat.gcd (m + 2) (m + 5))
        (A := (m + 5) * 5) (B := 2 * m + 3) (c := 5) (by omega) rfl v0 v2d v5d (t2 v v2) rfl
      have d1 : Nat.gcd (m + 2) (m + 5) ∣ 3 := gcd_mod (by omega) rfl
      have g13 : Nat.gcd (m + 2) (m + 5) = 3 := by
        rcases (Nat.dvd_prime Nat.prime_three).1 d1 with h | h
        · rw [h] at g1; omega
        · exact h
      have three1 : 3 ∣ m + 2 := g13 ▸ Nat.gcd_dvd_left _ _
      -- block `{1,7}`: `3 ∣ m+7`
      have g2 := gcd_lower (q := m + 1) (p := m + 7) (g := Nat.gcd (m + 1) (m + 7))
        (A := (m + 7) * 6) (B := 2 * m + 3) (c := 6) (by omega) rfl u0 u1d u7 (t1 u u1) rfl
      have d2 : Nat.gcd (m + 1) (m + 7) ∣ 6 := gcd_mod (by omega) rfl
      have g26 : Nat.gcd (m + 1) (m + 7) = 6 := by
        have le := Nat.le_of_dvd (by norm_num) d2
        have : 4 ≤ Nat.gcd (m + 1) (m + 7) := by
          by_contra h
          have : Nat.gcd (m + 1) (m + 7) * (2 * m + 3) ≤ 3 * (2 * m + 3) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have : Nat.gcd (m + 1) (m + 7) = 4 ∨ Nat.gcd (m + 1) (m + 7) = 5
            ∨ Nat.gcd (m + 1) (m + 7) = 6 := by omega
        rcases this with h | h | h
        · rw [h] at d2; omega
        · rw [h] at d2; omega
        · exact h
      have three2 : 3 ∣ m + 7 :=
        dvd_trans (by norm_num : (3:ℕ) ∣ 6) (g26 ▸ Nat.gcd_dvd_right (m + 1) (m + 7))
      omega
    · have v1d : (m + 1) ∣ v := v1.1
      have u2d : (m + 2) ∣ u := u2.1
      -- block `{1,5}`: gcd four
      have g1 := gcd_lower (q := m + 1) (p := m + 5) (g := Nat.gcd (m + 1) (m + 5))
        (A := (m + 5) * 6) (B := 2 * m + 3) (c := 6) (by omega) rfl v0 v1d v5d (t1 v v1) rfl
      have d1 : Nat.gcd (m + 1) (m + 5) ∣ 4 := gcd_mod (by omega) rfl
      have g14 : Nat.gcd (m + 1) (m + 5) = 4 := by
        have le := Nat.le_of_dvd (by norm_num) d1
        have : 4 ≤ Nat.gcd (m + 1) (m + 5) := by
          by_contra h
          have : Nat.gcd (m + 1) (m + 5) * (2 * m + 3) ≤ 3 * (2 * m + 3) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      have vlow : (m + 1) * (m + 5) ≤ 4 * v := g14 ▸ prod_le_gcd v0 v1d v5d
      -- block `{2,7}`: gcd five, `u` is the lcm
      have g2 := gcd_lower (q := m + 2) (p := m + 7) (g := Nat.gcd (m + 2) (m + 7))
        (A := (m + 7) * 5) (B := 2 * m + 3) (c := 5) (by omega) rfl u0 u2d u7 (t2 u u2) rfl
      have d2 : Nat.gcd (m + 2) (m + 7) ∣ 5 := gcd_mod (by omega) rfl
      have g25 : Nat.gcd (m + 2) (m + 7) = 5 := by
        rcases (Nat.dvd_prime Nat.prime_five).1 d2 with h | h
        · rw [h] at g2; omega
        · exact h
      have five : 5 ∣ m + 2 := g25 ▸ Nat.gcd_dvd_left _ _
      have lcm5 : Nat.lcm (m + 2) (m + 7) * 5 = (m + 2) * (m + 7) := by
        rw [Nat.mul_comm, ← g25]; exact Nat.gcd_mul_lcm _ _
      have uexact : u * 5 = (m + 7) * (m + 2 + 1 - 1) := by
        obtain ⟨c, hc⟩ := Nat.lcm_dvd u2d u7
        have c1 : c = 1 := by
          have c0 : c ≠ 0 := by
            intro h; rw [h, Nat.mul_zero] at hc; omega
          by_contra hc1
          have h2 : Nat.lcm (m + 2) (m + 7) * 2 ≤ u := by
            rw [hc]; exact Nat.mul_le_mul_left _ (by omega)
          have h3 := t2 u u2
          have h4 : (m + 2) * (2 * m + 3) < (m + 2) * (2 * (m + 7)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h5 : (m + 2) * (2 * (m + 7)) = 2 * ((m + 2) * (m + 7)) := by ring
          omega
        rw [c1, Nat.mul_one] at hc
        rw [hc, lcm5, show m + 2 + 1 - 1 = m + 2 by omega, Nat.mul_comm]
      rw [show m + 2 + 1 - 1 = m + 2 by omega] at uexact
      -- `u` is good on the whole hole `1`
      obtain ⟨f, hf⟩ := five
      obtain ⟨k, hk⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
      have hmk : m + 8 = 5 * (k + 1) + 6 := by omega
      have good : ∀ t, HoleSet m 1 (spd m (2,3)) (spd m (1,0)) t →
          Good (m + 7) ((u : ℝ) * t) := by
        intro t ht
        refine fam_good (m := m) (j := 1) (sL := spd m (2,3)) (sR := spd m (1,0)) (u := u)
          (h := 5) (w := m + 7) (a := 6) (k := ((k + 2 : ℕ) : ℤ)) (c := 1 / 5)
          (e := 6 / (5 * ((m + 1 : ℕ) : ℝ))) hm le_rfl (by norm_num)
          (by unfold spd; simp only; omega) (by unfold spd; simp only; omega)
          (by unfold spd; simp only; omega) (by norm_num) (by norm_num)
          (by
            have h : (u : ℝ) * 5 = ((m : ℝ) + 7) * ((m : ℝ) + 2) := by exact_mod_cast uexact
            push_cast
            linear_combination h) le_rfl ?_ (by positivity) ?_ le_rfl (by norm_num) ht
        · have ur : (u : ℝ) * 5 = ((m : ℝ) + 7) * ((m : ℝ) + 2) := by exact_mod_cast uexact
          have mk : (m : ℝ) = 5 * (k : ℝ) + 3 := by
            have : m = 5 * k + 3 := by omega
            exact_mod_cast this
          have q0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have eu : (u : ℝ) = ((m : ℝ) + 7) * ((m : ℝ) + 2) / 5 := by linarith
          push_cast
          rw [eu, mk]
          have : (5 : ℝ) * k + 3 + 1 ≠ 0 := by positivity
          field_simp
          ring
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (141 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 141 ≤ m + 1 by omega)
          linarith
      -- so `v` covers the hole alone, impossible
      have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
      have eL : ((spd m (2,3) : ℕ) : ℝ) = 2 * m + 3 := by unfold spd; push_cast; ring
      have eR : ((spd m (1,0) : ℕ) : ℝ) = m := by unfold spd; push_cast; ring
      have e1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have e7 : ((m + 7 : ℕ) : ℝ) = (m : ℝ) + 7 := by push_cast; ring
      have m0 : (0 : ℝ) < m := by linarith
      have q0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
      have L0 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by linarith
      have vr : ((m : ℝ) + 1) * ((m : ℝ) + 5) ≤ 4 * v := by exact_mod_cast vlow
      refine hole_kill (m := m) (j := 1) v0 cuv good _ _ rfl rfl ?_ ?_
      · have a : (0:ℝ) ≤ (7 - ((1:ℕ):ℝ)) /
            (((m + 7 : ℕ) : ℝ) * (m + 1 : ℕ) * (spd m (2,3) : ℕ)) :=
          div_nonneg (by norm_num) (by positivity)
        have b : (0:ℝ) ≤ (7 - ((1:ℕ):ℝ)) /
            (((m + 7 : ℕ) : ℝ) * (m + 1 : ℕ) * (spd m (1,0) : ℕ)) :=
          div_nonneg (by norm_num) (by positivity)
        linarith
      · rw [eL, eR, e1, e7]
        have e : (1 / ((m : ℝ) + 1) + (7 - ((1:ℕ):ℝ)) / (((m : ℝ) + 7) * (m + 1) * m)
              - (1 / ((m : ℝ) + 1)
                - (7 - ((1:ℕ):ℝ)) / (((m : ℝ) + 7) * (m + 1) * (2 * m + 3))))
              * (((m : ℝ) + 7) * v)
            = 6 * v * (3 * m + 3) / (((m : ℝ) + 1) * m * (2 * m + 3)) := by
          push_cast; field_simp; ring
        rw [e, le_div_iff₀ (mul_pos (mul_pos q0 m0) L0)]
        have h1 := mul_le_mul_of_nonneg_right vr (show (0:ℝ) ≤ 9 / 2 * ((m : ℝ) + 1) by positivity)
        have h2 : 4 * (m : ℝ) * (2 * m + 3) ≤ 9 * ((m : ℝ) + 1) * ((m : ℝ) + 5) := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ ((m : ℝ) + 1) / 2 by positivity)
        nlinarith
  -- case analysis over the sixteen assignments
  have cov' : ∀ t, HoleSet m 1 (spd m (2,3)) (spd m (1,0)) t →
      ¬ (Good (m + 7) (y * t) ∧ Good (m + 7) (x * t)) := fun t ht g => cov t ht ⟨g.2, g.1⟩
  have kill : ∀ (d : Dm) (o v : ℕ), 0 < v → viol false d o = true → Serves false m d v →
      (m + o) ∣ v → False := fun d o v v0 h a b => lin_dvd hm v0 h a b
  rcases s5 with s5 | s5 <;> rcases s2 with s2 | s2 <;> rcases s1 with s1 | s1 <;>
    rcases s7 with s7 | s7
  all_goals first
    | exact kill _ 2 _ (by assumption) (by decide) s1 s2.1
    | exact kill _ 1 _ (by assumption) (by decide) s2 s1.1
    | exact kill _ 5 _ (by assumption) (by decide) s1 s5.1
    | exact kill _ 1 _ (by assumption) (by decide) s5 s1.1
    | exact kill _ 7 _ (by assumption) (by decide) s1 s7
    | exact kill _ 5 _ (by assumption) (by decide) s2 s5.1
    | exact kill _ 2 _ (by assumption) (by decide) s5 s2.1
    | exact kill _ 7 _ (by assumption) (by decide) s2 s7
    | exact kill _ 7 _ (by assumption) (by decide) s5 s7
    | exact core y x hy hx cov' s5 (Or.inl ⟨s2, s1, s7⟩)
    | exact core x y hx hy cov s5 (Or.inl ⟨s2, s1, s7⟩)
    | exact core y x hy hx cov' s5 (Or.inr ⟨s1, s2, s7⟩)
    | exact core x y hx hy cov s5 (Or.inr ⟨s1, s2, s7⟩)

end LRSpectrumFull.J6
