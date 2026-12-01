/- J(6), one big speed, every `m ≥ 48` (PROOF6 v2, Proposition C1(6)). -/
import LRSpectrumFull.J6.Hand6A

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56

/-- Two distinct moduli `m+i`, `m+j` dividing `w`. -/
theorem two_dvd {m i j w : ℕ} (hij : i < j) (hw : 0 < w) (h1 : (m + i) ∣ w) (h2 : (m + j) ∣ w) :
    (m + i) * (m + j) ≤ (j - i) * w := by
  have h := pair_lcm (show m + i < m + j by omega) hw h1 h2
  rwa [show m + j - (m + i) = j - i by omega] at h

theorem lcm_step {a b w g : ℕ} (hw : 0 < w) (ha : a ∣ w) (hb : b ∣ w) (hg : Nat.gcd a b ≤ g) :
    a * b ≤ Nat.lcm a b * g ∧ Nat.lcm a b ∣ w := by
  refine ⟨?_, Nat.lcm_dvd ha hb⟩
  rw [← Nat.gcd_mul_lcm a b, mul_comm]
  exact Nat.mul_le_mul_left _ hg

theorem gcd_shift {m i j : ℕ} (hij : i < j) : Nat.gcd (m + i) (m + j) ∣ (j - i) := by
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (m + i) (m + j)) (Nat.gcd_dvd_left (m + i) (m + j))
  rwa [show m + j - (m + i) = j - i by omega] at h

theorem diff4 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    (b.val - a.val) * ((c.val - a.val) * (c.val - b.val))
      * ((d.val - a.val) * (d.val - b.val) * (d.val - c.val)) ≤ 768 := by decide

/-- Four distinct moduli among `m+1 .. m+7` dividing `w` force `w` to be large. -/
theorem four_dvd {m w : ℕ} (hw : 0 < w) (a b c d : Fin 7) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (ha : (m + (a.val + 1)) ∣ w) (hb : (m + (b.val + 1)) ∣ w)
    (hc : (m + (c.val + 1)) ∣ w) (hd : (m + (d.val + 1)) ∣ w) :
    (m + 1) ^ 4 ≤ 768 * w := by
  have D := diff4 a b c d hab hbc hcd
  have lab : a.val < b.val := hab
  have lbc : b.val < c.val := hbc
  have lcd : c.val < d.val := hcd
  have key : ∀ i j : ℕ, i < j →
      Nat.gcd (m + (i + 1)) (m + (j + 1)) ∣ (j - i) := by
    intro i j h
    have := gcd_shift (m := m) (show i + 1 < j + 1 by omega)
    rwa [show j + 1 - (i + 1) = j - i by omega] at this
  have keyle : ∀ i j : ℕ, i < j → Nat.gcd (m + (i + 1)) (m + (j + 1)) ≤ j - i :=
    fun i j h => Nat.le_of_dvd (by omega) (key i j h)
  set A := m + (a.val + 1) with hA
  set B := m + (b.val + 1) with hB
  set C := m + (c.val + 1) with hC
  set E := m + (d.val + 1) with hE
  obtain ⟨s1, d1⟩ := lcm_step hw ha hb (keyle _ _ lab)
  have g2 : Nat.gcd (Nat.lcm A B) C ≤ (c.val - a.val) * (c.val - b.val) := by
    refine Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) ?_
    have h1 : Nat.gcd (Nat.lcm A B) C ∣ Nat.gcd C (A * B) := by
      rw [Nat.gcd_comm]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd_mul A B))
    have h2 := Nat.gcd_mul_right_dvd_mul_gcd C A B
    refine h1.trans (h2.trans (mul_dvd_mul ?_ ?_))
    · rw [Nat.gcd_comm]; exact key _ _ (lab.trans lbc)
    · rw [Nat.gcd_comm]; exact key _ _ lbc
  obtain ⟨s2, d2⟩ := lcm_step hw d1 hc g2
  have g3 : Nat.gcd (Nat.lcm (Nat.lcm A B) C) E
      ≤ (d.val - a.val) * (d.val - b.val) * (d.val - c.val) := by
    refine Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) ?_
    have h1 : Nat.gcd (Nat.lcm (Nat.lcm A B) C) E ∣ Nat.gcd E (A * B * C) := by
      rw [Nat.gcd_comm]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd
        ((Nat.lcm_dvd_mul A B).trans (dvd_mul_right _ _)) (dvd_mul_left _ _)))
    have h2 := Nat.gcd_mul_right_dvd_mul_gcd E (A * B) C
    have h3 := Nat.gcd_mul_right_dvd_mul_gcd E A B
    refine h1.trans (h2.trans (mul_dvd_mul (h3.trans (mul_dvd_mul ?_ ?_)) ?_))
    · rw [Nat.gcd_comm]; exact key _ _ ((lab.trans lbc).trans lcd)
    · rw [Nat.gcd_comm]; exact key _ _ (lbc.trans lcd)
    · rw [Nat.gcd_comm]; exact key _ _ lcd
  obtain ⟨s3, d3⟩ := lcm_step hw d2 hd g3
  have le := Nat.le_of_dvd hw d3
  have P : A * B * C * E ≤ w * 768 := by
    calc A * B * C * E ≤ Nat.lcm A B * (b.val - a.val) * C * E :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s1)
      _ = (Nat.lcm A B * C) * E * (b.val - a.val) := by ring
      _ ≤ (Nat.lcm (Nat.lcm A B) C * ((c.val - a.val) * (c.val - b.val))) * E
            * (b.val - a.val) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s2)
      _ = (Nat.lcm (Nat.lcm A B) C * E)
            * (((c.val - a.val) * (c.val - b.val)) * (b.val - a.val)) := by ring
      _ ≤ (Nat.lcm (Nat.lcm (Nat.lcm A B) C) E
              * ((d.val - a.val) * (d.val - b.val) * (d.val - c.val)))
            * (((c.val - a.val) * (c.val - b.val)) * (b.val - a.val)) :=
          Nat.mul_le_mul_right _ s3
      _ = Nat.lcm (Nat.lcm (Nat.lcm A B) C) E
            * ((b.val - a.val) * ((c.val - a.val) * (c.val - b.val))
              * ((d.val - a.val) * (d.val - b.val) * (d.val - c.val))) := by ring
      _ ≤ w * 768 := Nat.mul_le_mul le D
  have Q : (m + 1) ^ 4 ≤ A * B * C * E := by
    have e : (m + 1) ^ 4 = (m + 1) * (m + 1) * (m + 1) * (m + 1) := by ring
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
      (by omega)
  omega

/-- The two points `1/M ± 1/(N w)` lie in the window. -/
theorem near_inW {m j w : ℕ} (hm : 48 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6)
    (hw : m * (m + 5) < 6 * w) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    InW m (1 / ((m : ℝ) + j) + σ * (1 / (((m : ℝ) + 7) * w))) := by
  have hmr : (48 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have hwr : (m : ℝ) * ((m : ℝ) + 5) < 6 * w := by exact_mod_cast hw
  have hw1 : (m : ℝ) + 6 ≤ w := by nlinarith
  have hw0 : (0 : ℝ) < w := by linarith
  set ρ : ℝ := 1 / (((m : ℝ) + 7) * w) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ ≤ 1 / (((m : ℝ) + 7) * ((m : ℝ) + 6)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hw1 (by positivity))
  have lower : 1 / ((m : ℝ) + 7) + ρ ≤ 1 / ((m : ℝ) + j) := by
    have h1 : 1 / ((m : ℝ) + 6) ≤ 1 / ((m : ℝ) + j) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have e : 1 / ((m : ℝ) + 6) - 1 / ((m : ℝ) + 7)
        = 1 / (((m : ℝ) + 7) * ((m : ℝ) + 6)) := by field_simp; ring
    linarith
  have upper : 1 / ((m : ℝ) + j) + ρ ≤ ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by
    have h1 : 1 / ((m : ℝ) + j) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : ρ ≤ 6 / (((m : ℝ) + 7) * ((m : ℝ) * ((m : ℝ) + 5))) := by
      have e : ρ = 6 / (((m : ℝ) + 7) * (6 * w)) := by rw [hρ]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hwr.le (by positivity))
    have h3 : 6 / (((m : ℝ) + 7) * ((m : ℝ) * ((m : ℝ) + 5)))
        ≤ 6 / (((m : ℝ) + 7) * ((m : ℝ) * ((m : ℝ) + 1))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm0.le)
          (by positivity))
    have e : ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) - 1 / ((m : ℝ) + 1)
        = 6 / (((m : ℝ) + 7) * ((m : ℝ) * ((m : ℝ) + 1))) := by field_simp; ring
    linarith
  rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith

/-- A speed bad near the pivot `1/M` is `±1` mod `M` and `(7-j) w < s M`. -/
theorem spoil {m j s w : ℕ} (hm : 48 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6) (hsw : s < w)
    (hdv : ¬ (m + j) ∣ s) (σ : ℕ) (hσ : σ = 1 ∨ σ = 2)
    (hb : ¬ Good (m + 7) ((s : ℝ) * (1 / ((m : ℝ) + j)
      + (bif σ == 1 then 1 else -1) * (1 / (((m : ℝ) + 7) * w))))) :
    (7 - j) * w < s * (m + j) ∧
      (bif σ == 1 then (m + j) ∣ (s + 1) else (m + j) ∣ (s - 1)) := by
  set M := m + j with hM
  have hM0 : 0 < M := by omega
  have hr0 : 0 < s % M := Nat.pos_of_ne_zero (fun h => hdv (Nat.dvd_of_mod_eq_zero h))
  have hr1 : s % M < M := Nat.mod_lt _ hM0
  have hs := Nat.div_add_mod s M
  set z := s / M with hz
  set r := s % M with hr
  have hw0 : 0 < w := by omega
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hNr : (0 : ℝ) < (m : ℝ) + 7 := by positivity
  have eMr : (M : ℝ) = (m : ℝ) + j := by rw [hM]; push_cast; ring
  have hsr : (s : ℝ) = M * z + r := by exact_mod_cast hs.symm
  have e1 : (s : ℝ) * (1 / (M : ℝ)) = z + r / M := by rw [hsr]; field_simp
  have u0 : 0 ≤ (s : ℝ) * (1 / (((m : ℝ) + 7) * w)) := by positivity
  have u1 : (s : ℝ) * (1 / (((m : ℝ) + 7) * w)) ≤ 1 / ((m : ℝ) + 7) := by
    have h : (s : ℝ) ≤ w := by exact_mod_cast hsw.le
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hNr, one_mul]
    nlinarith
  have rlo : 1 / ((m : ℝ) + 7) ≤ (r : ℝ) / M := by
    have h1 : (1 : ℝ) / ((m : ℝ) + 7) ≤ 1 / M := by
      apply one_div_le_one_div_of_le hMr
      rw [eMr]
      have : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
      linarith
    have h2 : (1 : ℝ) / M ≤ r / M := by
      apply div_le_div_of_nonneg_right _ hMr.le
      exact_mod_cast hr0
    exact le_trans h1 h2
  have rhi : (r : ℝ) / M ≤ 1 - 1 / ((m : ℝ) + 7) := by
    have h1 : (1 : ℝ) / ((m : ℝ) + 7) ≤ 1 / M := by
      apply one_div_le_one_div_of_le hMr
      rw [eMr]
      have : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
      linarith
    have h2 : (r : ℝ) / M ≤ 1 - 1 / M := by
      have e : 1 - 1 / (M : ℝ) = (M - 1) / M := by field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hMr.le
      have : (r : ℝ) + 1 ≤ M := by exact_mod_cast hr1
      linarith
    linarith
  have hN7 : ((7 - j : ℕ) : ℝ) = 7 - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- common conclusion from the key real inequality
  have fin : ∀ r' : ℕ, 1 ≤ r' →
      (w : ℝ) * (r' * ((m : ℝ) + 7) - M) < s * M → r' = 1 ∧ (7 - j) * w < s * M := by
    intro r' h1 h
    have h2 : r' = 1 := by
      by_contra hne
      have h3 : (2 : ℝ) ≤ r' := by exact_mod_cast (show 2 ≤ r' by omega)
      have h4 : (M : ℝ) ≤ (m : ℝ) + 7 := by
        rw [eMr]
        have : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
        linarith
      have h5 : (s : ℝ) ≤ w := by exact_mod_cast hsw.le
      have h6 : (s : ℝ) * M ≤ w * ((m : ℝ) + 7) := mul_le_mul h5 h4 hMr.le hwr.le
      have h7 : (w : ℝ) * ((m : ℝ) + 7) ≤ w * (r' * ((m : ℝ) + 7) - M) := by
        apply mul_le_mul_of_nonneg_left _ hwr.le
        have := mul_le_mul_of_nonneg_right h3 hNr.le
        linarith
      linarith
    refine ⟨h2, ?_⟩
    rw [h2] at h
    have e : ((1 : ℕ) : ℝ) * ((m : ℝ) + 7) - M = ((7 - j : ℕ) : ℝ) := by
      rw [hN7, eMr]; push_cast; ring
    rw [e, mul_comm] at h
    exact_mod_cast h
  rw [← eMr] at hb
  rcases hσ with h | h <;> subst h
  · simp only [beq_self_eq_true, cond_true, one_mul] at hb ⊢
    have key : 1 - 1 / ((m : ℝ) + 7)
        < r / M + (s : ℝ) * (1 / (((m : ℝ) + 7) * w)) := by
      by_contra hc
      refine hb ⟨z, ?_, ?_⟩
      · rw [cast7, mul_add, e1, Int.cast_natCast]; linarith
      · rw [cast7, mul_add, e1, Int.cast_natCast]; linarith
    have ecast : ((M - r : ℕ) : ℝ) = M - r := by rw [Nat.cast_sub hr1.le]
    have k2 : (w : ℝ) * (((M - r : ℕ) : ℝ) * ((m : ℝ) + 7) - M) < s * M := by
      have h := mul_lt_mul_of_pos_right key (show (0:ℝ) < ((m : ℝ) + 7) * w * M by positivity)
      have l : (1 - 1 / ((m : ℝ) + 7)) * (((m : ℝ) + 7) * w * M)
          = (((m : ℝ) + 7) - 1) * w * M := by field_simp
      have rr : (r / M + (s : ℝ) * (1 / (((m : ℝ) + 7) * w))) * (((m : ℝ) + 7) * w * M)
          = r * ((m : ℝ) + 7) * w + s * M := by field_simp
      rw [l, rr] at h
      rw [ecast]
      linear_combination h
    obtain ⟨a, b⟩ := fin (M - r) (by omega) k2
    refine ⟨b, ⟨z + 1, ?_⟩⟩
    rw [Nat.mul_add, Nat.mul_one]; omega
  · have f21 : ((2 : ℕ) == 1) = false := rfl
    simp only [f21, cond_false, neg_mul, one_mul] at hb ⊢
    have key : r / M - (s : ℝ) * (1 / (((m : ℝ) + 7) * w)) < 1 / ((m : ℝ) + 7) := by
      by_contra hc
      refine hb ⟨z, ?_, ?_⟩
      · rw [cast7, mul_add, e1, Int.cast_natCast, mul_neg]; linarith
      · rw [cast7, mul_add, e1, Int.cast_natCast, mul_neg]; linarith
    have k2 : (w : ℝ) * ((r : ℝ) * ((m : ℝ) + 7) - M) < s * M := by
      have h := mul_lt_mul_of_pos_right key (show (0:ℝ) < ((m : ℝ) + 7) * w * M by positivity)
      have l : 1 / ((m : ℝ) + 7) * (((m : ℝ) + 7) * w * M) = w * M := by field_simp
      have rr : (r / M - (s : ℝ) * (1 / (((m : ℝ) + 7) * w))) * (((m : ℝ) + 7) * w * M)
          = r * ((m : ℝ) + 7) * w - s * M := by field_simp
      rw [l, rr] at h
      linear_combination h
    obtain ⟨a, b⟩ := fin r (by omega) k2
    refine ⟨b, ⟨z, ?_⟩⟩
    omega

/-- A speed that owns a modulus `m+a` is not a spoiler of `m+j`, given another free modulus
`m+j'` with `j' > j` dividing `w`. -/
theorem owner_no_spoil {m j j' a x w : ℕ} (hm : 48 ≤ m) (hj : 1 ≤ j) (hjj : j < j')
    (hj'7 : j' ≤ 7) (ha : 1 ≤ a) (ha7 : a ≤ 7) (haj : a ≠ j) (haj' : a ≠ j') (hw : 0 < w)
    (hx : 0 < x)
    (hT : 6 * (x * (m + a)) ≤ m * (m + 5))
    (hd : (m + j) ∣ w) (hd' : (m + j') ∣ w)
    (e : ℤ) (he : e = 1 ∨ e = -1) (hdv : ((m + j : ℕ) : ℤ) ∣ (x * (m + a) : ℕ) + e)
    (hbig : (7 - j) * w < (x * (m + a)) * (m + j)) : False := by
  have hx6 : 6 * x < m + 4 := by
    have h1 : 6 * (x * (m + 1)) ≤ m * (m + 5) :=
      le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) hT
    have h2 : m * (m + 5) < (m + 4) * (m + 1) := by nlinarith
    have h3 : (6 * x) * (m + 1) < (m + 4) * (m + 1) := by
      calc (6 * x) * (m + 1) = 6 * (x * (m + 1)) := by ring
        _ ≤ m * (m + 5) := h1
        _ < _ := h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have h2 : ((m + j : ℕ) : ℤ) ∣ (x : ℤ) * ((a : ℤ) - j) + e := by
    have h3 : ((m + j : ℕ) : ℤ) ∣ ((m + j : ℕ) : ℤ) * x := dvd_mul_right _ _
    have := dvd_sub hdv h3
    have ee : (((x * (m + a) : ℕ) : ℤ) + e) - ((m + j : ℕ) : ℤ) * x
        = (x : ℤ) * ((a : ℤ) - j) + e := by push_cast; ring
    rwa [ee] at this
  have zero : ∀ v : ℤ, ((m + j : ℕ) : ℤ) ∣ v → -((m + j : ℕ) : ℤ) < v →
      v < ((m + j : ℕ) : ℤ) → v = 0 := by
    intro v hv l r
    exact Int.eq_zero_of_abs_lt_dvd hv (abs_lt.2 ⟨l, r⟩)
  by_cases h6 : a = 7 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h6
    have hx7 : 6 * x + 1 < m := by
      by_contra hc
      have h4 : (m - 1) ≤ 6 * x := by omega
      have h5 : (m - 1) * (m + 7) ≤ 6 * x * (m + 7) := Nat.mul_le_mul_right _ h4
      have h6 : m * (m + 5) < (m - 1) * (m + 7) := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel]; nlinarith
      have h7 : 6 * (x * (m + 7)) = 6 * x * (m + 7) := by ring
      omega
    have e6 : (x : ℤ) * (((7 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 6 * x := by push_cast; ring
    rw [e6] at h2
    have := zero _ h2 (by omega) (by omega)
    omega
  have hdlo : -5 ≤ (a : ℤ) - j := by
    have : ¬ (a = 1 ∧ j = 7) := by omega
    omega
  have hdhi : (a : ℤ) - j ≤ 5 := by
    rcases not_and_or.1 h6 with h | h <;> omega
  have hxz : (0 : ℤ) ≤ x := by positivity
  have b1 : (x : ℤ) * ((a : ℤ) - j) ≤ x * 5 := mul_le_mul_of_nonneg_left hdhi hxz
  have b2 : (x : ℤ) * (-5) ≤ x * ((a : ℤ) - j) := mul_le_mul_of_nonneg_left hdlo hxz
  have v0 := zero _ h2 (by rcases he with h | h <;> omega) (by rcases he with h | h <;> omega)
  have hxd : (x : ℤ) * ((a : ℤ) - j) = 1 ∨ (x : ℤ) * ((a : ℤ) - j) = -1 := by
    rcases he with h | h
    · right; omega
    · left; omega
  have hx1 : (x : ℤ) = 1 := by
    have : (x : ℤ) ∣ 1 := by
      rcases hxd with h | h
      · exact ⟨_, h.symm⟩
      · exact (dvd_neg.1 ⟨_, h.symm⟩)
    exact Int.eq_one_of_dvd_one hxz this
  rw [hx1, one_mul] at hxd
  have hx1' : x = 1 := by exact_mod_cast hx1
  rw [hx1', one_mul] at hbig
  have ha1 : a ≤ j + 1 := by omega
  have h8 := two_dvd hjj hw hd hd'
  have h9 : (j' - j) * w ≤ (7 - j) * w := Nat.mul_le_mul_right _ (by omega)
  have h10 : (m + j) * (m + j') < (m + j) * (m + a) := by
    rw [Nat.mul_comm (m + j) (m + a)]; omega
  have := Nat.lt_of_mul_lt_mul_left h10
  omega

/-- **One big speed.** -/
theorem one_big6 {m w : ℕ} (hm : 48 ≤ m) (S : List ℕ) (hlen : S.length = 5)
    (hS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5)) (hw : m * (m + 5) < 6 * w) :
    Wit6 m (S ++ [w]) := by
  by_contra hno
  have hm0 : 0 < m := by omega
  have hw0 : 0 < w := by omega
  have spos : ∀ s ∈ S, 0 < s := fun s hs => by have := (hS s hs).1; omega
  have sw : ∀ s ∈ S, s < w := fun s hs => by have := (hS s hs).2; omega
  set U : Finset (Fin 7) :=
    Finset.univ.filter (fun i => ∀ s ∈ S, ¬ (m + (i.val + 1)) ∣ s) with hU
  have memU : ∀ i, i ∈ U ↔ ∀ s ∈ S, ¬ (m + (i.val + 1)) ∣ s := by
    intro i; simp [hU]
  -- every free modulus divides `w`
  have Uw : ∀ i ∈ U, (m + (i.val + 1)) ∣ w := by
    intro i hi
    by_contra hd
    have h7 := i.isLt
    refine hno ⟨_, pivot_inW (j := i.val + 1) hm0 (by omega) (by omega), fun s hs => ?_⟩
    refine pivot7_good hm0 (by omega) ?_
    rcases List.mem_append.1 hs with hs | hs
    · exact (memU i).1 hi s hs
    · have : s = w := by simpa using hs
      rw [this]; exact hd
  -- owners of the other moduli
  set f : Fin 7 → ℕ := fun i =>
    if h : ∃ s, s ∈ S ∧ (m + (i.val + 1)) ∣ s then h.choose else 0 with hf
  have fspec : ∀ i ∈ Uᶜ, f i ∈ S ∧ (m + (i.val + 1)) ∣ f i := by
    intro i hi
    rw [Finset.mem_compl, memU] at hi
    push Not at hi
    have : ∃ s, s ∈ S ∧ (m + (i.val + 1)) ∣ s := hi
    simp only [hf, dif_pos this]
    exact this.choose_spec
  have finj : Set.InjOn f (Uᶜ : Finset (Fin 7)) := by
    intro i hi k hk h
    have a := fspec i hi
    have b := fspec k hk
    rw [← h] at b
    have p := hS _ a.1
    have i7 := i.isLt
    have k7 := k.isLt
    rcases lt_trichotomy i.val k.val with g | g | g
    · exact (simple_one6 (spos _ a.1) p.2 (i := i.val + 1) (j := k.val + 1) (by omega)
        (by omega) (by omega) a.2 b.2).elim
    · exact Fin.ext g
    · exact (simple_one6 (spos _ a.1) p.2 (i := k.val + 1) (j := i.val + 1) (by omega)
        (by omega) (by omega) b.2 a.2).elim
  set O := Uᶜ.image f with hO
  have Ocard : O.card + U.card = 7 := by
    rw [hO, Finset.card_image_of_injOn finj, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ U
    rw [Fintype.card_fin] at this
    omega
  have OS : O ⊆ S.toFinset := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    exact List.mem_toFinset.2 (fspec i hi).1
  have Scard : S.toFinset.card ≤ 5 := hlen ▸ List.toFinset_card_le S
  have U2 : 1 < U.card := by
    have := Finset.card_le_card OS; omega
  have Une : U.Nonempty := Finset.card_pos.1 (by omega)
  set i0 := U.min' Une with hi0
  have i0U : i0 ∈ U := U.min'_mem Une
  obtain ⟨i1, i1U, i1ne⟩ := Finset.exists_mem_ne U2 i0
  have i01 : i0 < i1 := lt_of_le_of_ne (U.min'_le i1 i1U) (Ne.symm i1ne)
  have i01v : i0.val < i1.val := i01
  have i17 := i1.isLt
  set j := i0.val + 1 with hj
  have hj1 : 1 ≤ j := by omega
  have hj6 : j ≤ 6 := by omega
  have dj : (m + j) ∣ w := Uw i0 i0U
  -- a spoiler on each side
  have sp : ∀ σ : ℕ, (σ = 1 ∨ σ = 2) → ∃ s ∈ S, (7 - j) * w < s * (m + j) ∧
      (bif σ == 1 then (m + j) ∣ (s + 1) else (m + j) ∣ (s - 1)) := by
    intro σ hσ
    set τ : ℝ := bif σ == 1 then 1 else -1 with hτ
    have hτ' : τ = 1 ∨ τ = -1 := by
      rcases hσ with h | h <;> subst h
      · left; rfl
      · right; rfl
    have inw := near_inW hm hj1 hj6 hw τ hτ'
    have : ∃ s ∈ S, ¬ Good (m + 7) ((s : ℝ) * (1 / ((m : ℝ) + j)
        + τ * (1 / (((m : ℝ) + 7) * w)))) := by
      by_contra hc
      push Not at hc
      refine hno ⟨_, inw, fun s hs => ?_⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact hc s hs
      have : s = w := by simpa using hs
      rw [this]
      obtain ⟨k, hk⟩ := dj
      have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
      have ekr : (w : ℝ) = ((m : ℝ) + j) * k := by exact_mod_cast hk
      have hmj : (0 : ℝ) < (m : ℝ) + j := by positivity
      have e : (w : ℝ) * (1 / ((m : ℝ) + j) + τ * (1 / (((m : ℝ) + 7) * w)))
          = k + τ * (1 / ((m : ℝ) + 7)) := by
        have a1 : (w : ℝ) * (1 / ((m : ℝ) + j)) = k := by
          rw [mul_one_div, div_eq_iff hmj.ne', ekr, mul_comm]
        have a2 : (w : ℝ) * (τ * (1 / (((m : ℝ) + 7) * w))) = τ * (1 / ((m : ℝ) + 7)) := by
          field_simp
        rw [mul_add, a1, a2]
      rw [e]
      have hN9 : (1 : ℝ) / ((m : ℝ) + 7) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith)
      have hN0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 7) := by positivity
      rcases hτ' with h | h
      · refine ⟨(k : ℤ), ?_, ?_⟩
        · rw [cast7, h, Int.cast_natCast]; linarith
        · rw [cast7, h, Int.cast_natCast]; linarith
      · refine ⟨(k : ℤ) - 1, ?_, ?_⟩
        · rw [cast7, h]; push_cast; linarith
        · rw [cast7, h]; push_cast; linarith
    obtain ⟨s, hs, hb⟩ := this
    exact ⟨s, hs, spoil hm hj1 hj6 (sw s hs) ((memU i0).1 i0U s hs) σ hσ hb⟩
  -- owners never spoil
  have noO : ∀ s ∈ O, ∀ e : ℤ, (e = 1 ∨ e = -1) → ((m + j : ℕ) : ℤ) ∣ (s : ℤ) + e →
      (7 - j) * w < s * (m + j) → False := by
    intro s hs e he hdv hbig
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    have a := fspec i hi
    obtain ⟨x, hx⟩ := a.2
    rw [Nat.mul_comm] at hx
    have hiU : i ∉ U := Finset.mem_compl.1 hi
    have i7 := i.isLt
    have ne0 : i.val ≠ i0.val := fun h => hiU (Fin.ext h ▸ i0U)
    have ne1 : i.val ≠ i1.val := fun h => hiU (Fin.ext h ▸ i1U)
    have xpos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · have := spos _ a.1; rw [hx, h, zero_mul] at this; omega
      · exact h
    have hT := (hS _ a.1).2
    rw [hx] at hT hdv hbig
    exact owner_no_spoil (j' := i1.val + 1) (a := i.val + 1) hm hj1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hw0 xpos hT dj
      (Uw i1 i1U) e he hdv hbig
  obtain ⟨s1, s1S, b1, d1⟩ := sp 1 (Or.inl rfl)
  obtain ⟨s2, s2S, b2, d2⟩ := sp 2 (Or.inr rfl)
  have f21 : ((2 : ℕ) == 1) = false := rfl
  simp only [beq_self_eq_true, cond_true] at d1
  simp only [f21, cond_false] at d2
  have s2pos := spos s2 s2S
  have z1 : ((m + j : ℕ) : ℤ) ∣ (s1 : ℤ) + 1 := by exact_mod_cast d1
  have z2 : ((m + j : ℕ) : ℤ) ∣ (s2 : ℤ) + (-1) := by
    have := Int.natCast_dvd_natCast.2 d2
    rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_add_neg] at this
  have n1 : s1 ∉ O := fun h => noO s1 h 1 (Or.inl rfl) z1 b1
  have n2 : s2 ∉ O := fun h => noO s2 h (-1) (Or.inr rfl) z2 b2
  have ne : s1 ≠ s2 := by
    intro h
    have h3 := dvd_sub z1 z2
    rw [h] at h3
    have e : ((s2 : ℤ) + 1) - ((s2 : ℤ) + -1) = 2 := by ring
    rw [e] at h3
    have := Int.le_of_dvd (by norm_num) h3
    omega
  have sub : insert s1 (insert s2 O) ⊆ S.toFinset :=
    Finset.insert_subset (List.mem_toFinset.2 s1S)
      (Finset.insert_subset (List.mem_toFinset.2 s2S) OS)
  have c := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_insert, not_or]; exact ⟨ne, n1⟩),
    Finset.card_insert_of_notMem n2] at c
  have U4 : 3 < U.card := by omega
  -- four free moduli
  set g := U.orderEmbOfFin (rfl : U.card = U.card) with hg
  set a0 := g ⟨0, by omega⟩ with ha0
  set a1 := g ⟨1, by omega⟩ with ha1
  set a2 := g ⟨2, by omega⟩ with ha2
  set a3 := g ⟨3, by omega⟩ with ha3
  have gm : ∀ k, g k ∈ U := fun k => U.orderEmbOfFin_mem _ k
  have l01 : a0 < a1 := g.strictMono (show (0 : ℕ) < 1 by omega)
  have l12 : a1 < a2 := g.strictMono (show (1 : ℕ) < 2 by omega)
  have l23 : a2 < a3 := g.strictMono (show (2 : ℕ) < 3 by omega)
  have big := four_dvd (m := m) hw0 a0 a1 a2 a3 l01 l12 l23 (Uw _ (gm _)) (Uw _ (gm _))
    (Uw _ (gm _)) (Uw _ (gm _))
  have j4 : j ≤ 4 := by
    have h0 : i0 ≤ a0 := U.min'_le _ (gm _)
    have a37 := a3.isLt
    have x1 : a0.val < a1.val := l01
    have x2 : a1.val < a2.val := l12
    have x3 : a2.val < a3.val := l23
    have x0 : i0.val ≤ a0.val := h0
    omega
  have h3 : 3 * w ≤ (7 - j) * w := Nat.mul_le_mul_right _ (by omega)
  have h4 : s1 * (m + j) ≤ s1 * (m + 4) := Nat.mul_le_mul_left _ (by omega)
  have h5 : 18 * w < m * (m + 5) * (m + 4) := by
    have h6 : 6 * s1 * (m + 4) ≤ m * (m + 5) * (m + 4) :=
      Nat.mul_le_mul_right _ (hS s1 s1S).2
    have h7 : 6 * s1 * (m + 4) = 6 * (s1 * (m + 4)) := by ring
    omega
  have h8 : 128 * (m * (m + 5) * (m + 4)) ≤ 3 * (m + 1) ^ 4 := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 48 := ⟨m - 48, by omega⟩
    ring_nf
    omega
  omega

end LRSpectrumFull.J6
