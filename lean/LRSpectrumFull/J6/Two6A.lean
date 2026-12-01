/- J(6), two big speeds, `m ≥ 141`: margins at the pivots, holes between blockers, and a
decidable elimination of witness assignments. A speed code `(z, c)` stands for `z m + c`;
the pivot of index `j` is `1/(m+j)`, `j = 1..7`. -/
import LRSpectrumFull.J6.Three6A
import LRSpectrumFull.J6.One6

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

def spd (m : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * m + p.2

/-- Margins of a speed `s = k q + r` at the pivot `1/q`. -/
theorem margin {N q s k r : ℕ} (hN : 0 < N) (hq : 0 < q) (hs : 0 < s) (e : s = k * q + r)
    {t : ℝ} (h1 : 1 / (q : ℝ) - ((r : ℝ) / q - 1 / N) / s ≤ t)
    (h2 : t ≤ 1 / (q : ℝ) + (((q : ℝ) - r) / q - 1 / N) / s) : Good N (s * t) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have er : (s : ℝ) = k * q + r := by exact_mod_cast e
  have e1 : (s : ℝ) * (1 / q) = k + r / q := by rw [er]; field_simp
  have a := mul_le_mul_of_nonneg_left h1 hsr.le
  have b := mul_le_mul_of_nonneg_left h2 hsr.le
  rw [mul_sub, mul_div_cancel₀ _ hsr.ne', e1] at a
  rw [mul_add, mul_div_cancel₀ _ hsr.ne', e1] at b
  have e2 : ((q : ℝ) - r) / q = 1 - r / q := by field_simp
  rw [e2] at b
  refine ⟨(k : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast]; linarith
  · rw [Int.cast_natCast]; linarith

/-- Right margin of length at least `u / (N q S)`. -/
theorem margin_right {N q s r : ℕ} {S u : ℝ} (hN : 0 < N) (hq : 0 < q) (hs : 0 < s)
    (hr : r = s % q) (hS : 0 < S) (h : u * s ≤ (((q : ℝ) - r) * N - q) * S) :
    u / (N * q * S) ≤ (((q : ℝ) - r) / q - 1 / N) / s := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (((q : ℝ) - r) / q - 1 / N) / s = (((q : ℝ) - r) * N - q) / (N * q * s) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ N * q by positivity)
  linear_combination this

theorem margin_left {N q s r : ℕ} {S u : ℝ} (hN : 0 < N) (hq : 0 < q) (hs : 0 < s)
    (hr : r = s % q) (hS : 0 < S) (h : u * s ≤ ((r : ℝ) * N - q) * S) :
    u / (N * q * S) ≤ ((r : ℝ) / q - 1 / N) / s := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have e : ((r : ℝ) / q - 1 / N) / s = ((r : ℝ) * N - q) / (N * q * s) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ N * q by positivity)
  linear_combination this

/-- A speed in `[m+1, 2m+14]` not divisible by `m+j` is good on the hole whose sides are
given by blockers at least as large as any blocker that this speed is. -/
theorem good_on_hole {m j s sL sR : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6)
    (hs : m + 1 ≤ s) (hs2 : s ≤ 2 * m + 14) (hnd : ¬ (m + j) ∣ s)
    (hsL : m ≤ sL) (hsR : m ≤ sR)
    (bR : s % (m + j) = m + j - 1 → s ≤ sR) (bL : s % (m + j) = 1 → s ≤ sL) {t : ℝ}
    (h1 : 1 / ((m + j : ℕ) : ℝ) - (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * (m + j : ℕ) * sL) ≤ t)
    (h2 : t ≤ 1 / ((m + j : ℕ) : ℝ) + (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * (m + j : ℕ) * sR)) :
    Good (m + 7) ((s : ℝ) * t) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have hr0 : 0 < s % (m + j) := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hr1 : s % (m + j) < m + j := Nat.mod_lt _ (by omega)
  have s0 : 0 < s := by omega
  have e := Nat.div_add_mod s (m + j)
  have sr : (s : ℝ) ≤ 2 * m + 14 := by exact_mod_cast hs2
  have sr0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have other : ∀ (S : ℕ), m ≤ S → (7 - j : ℝ) * s
      ≤ (2 * ((m + 7 : ℕ) : ℝ) - ((m + j : ℕ) : ℝ)) * S := by
    intro S hS
    have Sr : (m : ℝ) ≤ S := by exact_mod_cast hS
    have a : (7 - j : ℝ) * s ≤ (7 - j) * (2 * m + 14) :=
      mul_le_mul_of_nonneg_left sr (by linarith)
    have b : (2 * ((m + 7 : ℕ) : ℝ) - ((m + j : ℕ) : ℝ)) * m
        ≤ (2 * ((m + 7 : ℕ) : ℝ) - ((m + j : ℕ) : ℝ)) * S :=
      mul_le_mul_of_nonneg_left Sr (by push_cast; linarith)
    refine le_trans a (le_trans ?_ b)
    push_cast
    nlinarith
  refine margin (k := s / (m + j)) (r := s % (m + j)) (by omega) (show 0 < m + j by omega) s0
    (by rw [Nat.mul_comm]; omega) ?_ ?_
  · refine le_trans (sub_le_sub_left (margin_left (by omega) (by omega) s0 rfl
      (show (0:ℝ) < sL by exact_mod_cast (show 0 < sL by omega)) ?_) _) h1
    by_cases c : s % (m + j) = 1
    · have h := bL c
      have hr : (s : ℝ) ≤ sL := by exact_mod_cast h
      rw [c]
      have e7 : ((1 : ℕ) : ℝ) * ((m + 7 : ℕ) : ℝ) - ((m + j : ℕ) : ℝ) = 7 - j := by
        push_cast; ring
      rw [e7]
      exact mul_le_mul_of_nonneg_left hr (by linarith)
    · have c2 : (2 : ℝ) ≤ ((s % (m + j) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ s % (m + j) by omega)
      refine le_trans (other sL hsL) (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have := mul_le_mul_of_nonneg_right c2 (Nat.cast_nonneg (α := ℝ) (m + 7))
      linarith
  · refine le_trans h2 (add_le_add (le_refl _) (margin_right (by omega) (by omega) s0 rfl
      (show (0:ℝ) < sR by exact_mod_cast (show 0 < sR by omega)) ?_))
    by_cases c : s % (m + j) = m + j - 1
    · have h := bR c
      have hr : (s : ℝ) ≤ sR := by exact_mod_cast h
      have e7 : (((m + j : ℕ) : ℝ) - ((s % (m + j) : ℕ) : ℝ)) * ((m + 7 : ℕ) : ℝ)
          - ((m + j : ℕ) : ℝ) = 7 - j := by
        rw [c, Nat.cast_sub (show 1 ≤ m + j by omega)]; push_cast; ring
      rw [e7]
      exact mul_le_mul_of_nonneg_left hr (by linarith)
    · have c2 : (2 : ℝ) ≤ ((m + j : ℕ) : ℝ) - ((s % (m + j) : ℕ) : ℝ) := by
        have : s % (m + j) + 2 ≤ m + j := by omega
        have : ((s % (m + j) : ℕ) : ℝ) + 2 ≤ ((m + j : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      refine le_trans (other sR hsR) (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have := mul_le_mul_of_nonneg_right c2 (Nat.cast_nonneg (α := ℝ) (m + 7))
      linarith

/-! ### The witness demand of a hole -/

/-- The size bound of a witness at the hole `j` with blockers `sL`, `sR`. -/
def Bd (m j sL sR v : ℕ) : Prop :=
  (v * (7 - j) ≤ (m + j) * sL ∨ v * (7 - j) ≤ (m + j) * sR) ∨
    (v * (7 - j) * (m + 1) ≤ (m + 5) * ((m + j) * sL) ∧
      v * (7 - j) * (m + 1) ≤ (m + 5) * ((m + j) * sR))

/-- The sharper size bound valid when both big speeds are small for the hole. -/
def Tight (m j sL sR v : ℕ) : Prop :=
  v * (7 - j) ≤ (m + j) * sL ∨ v * (7 - j) ≤ (m + j) * sR

/-- A speed so large that it cannot be a witness of any hole. -/
def Large (m v : ℕ) : Prop := (m + 5) * (2 * (m + 7) ^ 2) < v * (m + 1)

theorem not_large {m j sL sR v : ℕ} (hj6 : j ≤ 6) (hsL : sL ≤ 2 * m + 14)
    (hsR : sR ≤ 2 * m + 14) (h : Bd m j sL sR v) : ¬ Large m v := by
  intro hl
  unfold Large at hl
  have a1 : v ≤ v * (7 - j) := Nat.le_mul_of_pos_right _ (by omega)
  have top : ∀ S, S ≤ 2 * m + 14 → (m + j) * S ≤ 2 * (m + 7) ^ 2 := by
    intro S hS
    have h1 : (m + j) * S ≤ (m + 7) * (2 * m + 14) := Nat.mul_le_mul (by omega) hS
    have e : (m + 7) * (2 * m + 14) = 2 * (m + 7) ^ 2 := by ring
    omega
  have : v * (m + 1) ≤ (m + 5) * (2 * (m + 7) ^ 2) := by
    rcases h with h | h
    · have b : v ≤ 2 * (m + 7) ^ 2 := by
        rcases h with h | h
        · exact le_trans a1 (le_trans h (top _ hsL))
        · exact le_trans a1 (le_trans h (top _ hsR))
      calc v * (m + 1) ≤ (2 * (m + 7) ^ 2) * (m + 5) := Nat.mul_le_mul b (by omega)
        _ = _ := Nat.mul_comm _ _
    · exact le_trans (Nat.mul_le_mul_right _ a1)
        (le_trans h.1 (Nat.mul_le_mul_left _ (top _ hsL)))
  omega

theorem tight_bd {m j sL sR v : ℕ} (h : Tight m j sL sR v) : Bd m j sL sR v := Or.inl h

def HoleSet (m j sL sR : ℕ) (t : ℝ) : Prop :=
  1 / ((m + j : ℕ) : ℝ) - (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * (m + j : ℕ) * sL) ≤ t ∧
    t ≤ 1 / ((m + j : ℕ) : ℝ) + (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * (m + j : ℕ) * sR)

theorem hole_demand {m j sL sR x y : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6)
    (hsL : m ≤ sL) (hsL2 : sL ≤ 2 * m + 14) (hsR : m ≤ sR) (hsR2 : sR ≤ 2 * m + 14)
    (hx : 0 < x) (hy : 0 < y)
    (cov : ∀ t, HoleSet m j sL sR t → ¬ (Good (m + 7) (x * t) ∧ Good (m + 7) (y * t))) :
    ((m + j) ∣ x ∧ Tight m j sL sR x) ∨ ((m + j) ∣ y ∧ Tight m j sL sR y) ∨
      (Large m y ∧ (m + j) ∣ x ∧ Bd m j sL sR x) ∨
      (Large m x ∧ (m + j) ∣ y ∧ Bd m j sL sR y) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have Lr : (m : ℝ) ≤ sL := by exact_mod_cast hsL
  have Lr2 : (sL : ℝ) ≤ 2 * m + 14 := by exact_mod_cast hsL2
  have Rr : (m : ℝ) ≤ sR := by exact_mod_cast hsR
  have Rr2 : (sR : ℝ) ≤ 2 * m + 14 := by exact_mod_cast hsR2
  have L0 : (0 : ℝ) < sL := by linarith
  have R0 : (0 : ℝ) < sR := by linarith
  set n : ℝ := ((m + 7 : ℕ) : ℝ) with hn
  set q : ℝ := ((m + j : ℕ) : ℝ) with hq
  have en : n = (m : ℝ) + 7 := by rw [hn]; push_cast; ring
  have eq' : q = (m : ℝ) + j := by rw [hq]; push_cast; ring
  have n0 : 0 < n := by rw [en]; linarith
  have q0 : 0 < q := by rw [eq']; linarith
  set A : ℝ := 7 - (j : ℝ) with hA
  have A0 : 0 < A := by rw [hA]; linarith
  set dm : ℝ := A / (n * q * sL) with hdm'
  set dp : ℝ := A / (n * q * sR) with hdp'
  have dm0 : 0 < dm := div_pos A0 (mul_pos (mul_pos n0 q0) L0)
  have dp0 : 0 < dp := div_pos A0 (mul_pos (mul_pos n0 q0) R0)
  have c : Cover (m + 7) x y (1 / q) dm dp :=
    ⟨by omega, hx, hy, dm0, dp0, fun t a b => cov t ⟨a, b⟩⟩
  have piv : Pivot (m + 7) (m + j) (1 / q) := ⟨by omega, by omega, rfl⟩
  have ratio : ∀ u v : ℝ, 0 < u → 0 < v → v ≤ 3 * u → A / (n * q * u) ≤ 3 * (A / (n * q * v)) := by
    intro u v u0 v0 h
    have e : 3 * (A / (n * q * v)) = 3 * A / (n * q * v) := by ring
    rw [e, div_le_div_iff₀ (mul_pos (mul_pos n0 q0) u0) (mul_pos (mul_pos n0 q0) v0)]
    have := mul_le_mul_of_nonneg_left h (mul_nonneg A0.le (mul_pos n0 q0).le)
    linear_combination this
  have r1 : dp ≤ 3 * dm := ratio sR sL R0 L0 (by linarith)
  have r2 : dm ≤ 3 * dp := ratio sL sR L0 R0 (by linarith)
  have n2 : 4 ≤ n - 2 := by rw [en]; linarith
  have k1 : dm + dp ≤ (n - 2) * dm := by
    have := mul_le_mul_of_nonneg_right n2 dm0.le; linarith
  have k2 : dm + dp ≤ (n - 2) * dp := by
    have := mul_le_mul_of_nonneg_right n2 dp0.le; linarith
  have n6 : 0 < n - 6 := by rw [en]; linarith
  have n20 : 0 < n - 2 := by linarith
  have em1 : (m : ℝ) + 1 = n - 6 := by rw [en]; ring
  have em5 : (m : ℝ) + 5 = n - 2 := by rw [en]; ring
  have e7 : ((7 - j : ℕ) : ℝ) = A := by
    rw [hA, Nat.cast_sub (by omega)]; push_cast; ring
  have fin : ∀ v : ℕ, IsWit (m + 7) (m + j) v dm dp → (m + j) ∣ v ∧ Bd m j sL sR v := by
    rintro v ⟨dv, hv⟩
    refine ⟨dv, ?_⟩
    have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have first : ∀ (S : ℕ), (0:ℝ) < S → (v : ℝ) * (n * (A / (n * q * S))) ≤ 1 →
        v * (7 - j) ≤ (m + j) * S := by
      intro S S0 h
      have e : (v : ℝ) * (n * (A / (n * q * S))) = v * A / (q * S) := by field_simp
      rw [e, div_le_one (mul_pos q0 S0), ← e7, hq] at h
      exact_mod_cast h
    rcases hv with hv | hv
    · left
      rcases min_choice dm dp with h | h <;> rw [h] at hv
      · exact Or.inl (first sL L0 hv)
      · exact Or.inr (first sR R0 hv)
    · right
      have lb : ∀ d : ℝ, 0 < d → d ≤ max dm dp →
          d * (n - 6) / (n - 2) ≤ max dm dp - 2 * (dm + dp) / (n - 2) := by
        intro d _ hd
        have a : dm + dp ≤ 2 * max dm dp := by
          have := le_max_left dm dp
          have := le_max_right dm dp
          linarith
        rw [div_le_iff₀ n20, sub_mul, div_mul_cancel₀ _ n20.ne']
        have := mul_le_mul_of_nonneg_right hd n6.le
        linarith
      have second : ∀ (S : ℕ), (0:ℝ) < S → A / (n * q * S) ≤ max dm dp →
          v * (7 - j) * (m + 1) ≤ (m + 5) * ((m + j) * S) := by
        intro S S0 h
        have h1 := lb _ (div_pos A0 (mul_pos (mul_pos n0 q0) S0)) h
        have h2 := le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 n0.le) v0) hv
        have e : (v : ℝ) * (n * (A / (n * q * S) * (n - 6) / (n - 2)))
            = v * A * (n - 6) / ((n - 2) * (q * S)) := by field_simp
        rw [e, div_le_one (mul_pos n20 (mul_pos q0 S0)), ← e7, ← em1, ← em5, hq] at h2
        exact_mod_cast h2
      exact ⟨second sL L0 (le_max_left _ _), second sR R0 (le_max_right _ _)⟩
  have eN : (((m + 7 : ℕ)) : ℝ) = n := hn.symm
  have lamle : dm + dp ≤ 12 / (n * q * m) := by
    have m0 : (0 : ℝ) < m := by linarith
    have A6 : A ≤ 6 := by rw [hA]; linarith
    have one : ∀ S : ℝ, (m : ℝ) ≤ S → A / (n * q * S) ≤ 6 / (n * q * m) := by
      intro S hS
      refine le_trans (div_le_div_of_nonneg_left A0.le (mul_pos (mul_pos n0 q0) m0)
        (mul_le_mul_of_nonneg_left hS (mul_pos n0 q0).le)) ?_
      exact div_le_div_of_nonneg_right A6 (mul_pos (mul_pos n0 q0) m0).le
    have e : 12 / (n * q * m) = 6 / (n * q * m) + 6 / (n * q * m) := by ring
    rw [e]; exact add_le_add (one _ Lr) (one _ Rr)
  have big : ∀ v : ℕ, ¬ J56.Small (m + 7) v dm dp → Large m v := by
    intro v h
    unfold J56.Small at h
    rw [not_lt, eN] at h
    have m0 : (0 : ℝ) < m := by linarith
    have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have h1 : (n - 2) / n ≤ v * (12 / (n * q * m)) := by
      have e : 1 - 2 / n = (n - 2) / n := by field_simp
      have := mul_le_mul_of_nonneg_left lamle v0
      linarith
    have e2 : (v : ℝ) * (12 / (n * q * m)) = (12 * v / (q * m)) / n := by field_simp
    rw [e2, div_le_div_iff_of_pos_right n0, le_div_iff₀ (mul_pos q0 m0)] at h1
    have qm : (m : ℝ) + 1 ≤ q := by rw [eq']; linarith
    have h2 : (n - 2) * (((m : ℝ) + 1) * m) ≤ 12 * v :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right qm m0.le) n20.le) h1
    have h3 : 24 * ((m : ℝ) + 7) ^ 2 < ((m : ℝ) + 1) ^ 2 * m := by
      have k1 : 24 * ((m : ℝ) + 7) ^ 2 ≤ 30 * ((m : ℝ) + 1) ^ 2 := by nlinarith
      have k2 : 30 * ((m : ℝ) + 1) ^ 2 < (m : ℝ) * ((m : ℝ) + 1) ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      linarith
    have h4 := mul_lt_mul_of_pos_left h3 (show (0:ℝ) < (m : ℝ) + 5 by linarith)
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (m : ℝ) + 1 by linarith)
    rw [← em5] at h5
    unfold Large
    have : (((m + 5) * (2 * (m + 7) ^ 2) : ℕ) : ℝ) < ((v * (m + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
  have tight : ∀ v : ℕ, (v : ℝ) * (((m + 7 : ℕ) : ℝ) * min dm dp) ≤ 1 → Tight m j sL sR v := by
    intro v hv
    rw [eN] at hv
    have first : ∀ (S : ℕ), (0:ℝ) < S → (v : ℝ) * (n * (A / (n * q * S))) ≤ 1 →
        v * (7 - j) ≤ (m + j) * S := by
      intro S S0 h
      have e : (v : ℝ) * (n * (A / (n * q * S))) = v * A / (q * S) := by field_simp
      rw [e, div_le_one (mul_pos q0 S0), ← e7, hq] at h
      exact_mod_cast h
    rcases min_choice dm dp with h | h <;> rw [h] at hv
    · exact Or.inl (first sL L0 hv)
    · exact Or.inr (first sR R0 hv)
  have k1' : dm + dp ≤ (((m + 7 : ℕ) : ℝ) - 2) * dm := by rw [eN]; exact k1
  have k2' : dm + dp ≤ (((m + 7 : ℕ) : ℝ) - 2) * dp := by rw [eN]; exact k2
  by_cases sx : J56.Small (m + 7) x dm dp <;> by_cases sy : J56.Small (m + 7) y dm dp
  · rcases both_small piv c sx sy with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, tight x b⟩
    · exact Or.inr (Or.inl ⟨a, tight y b⟩)
  · have w := mixed piv c.swap sy sx k1' k2'
    exact Or.inr (Or.inr (Or.inl ⟨big y sy, fin x w⟩))
  · have w := mixed piv c sx sy k1' k2'
    exact Or.inr (Or.inr (Or.inr ⟨big x sx, fin y w⟩))
  · exact (not_two_big c sx sy).elim

/-! ### Elimination of witness assignments -/

structure Dm where
  j : ℕ
  L : ℕ × ℕ
  R : ℕ × ℕ

/-- `(m+o) a > k (z m + c)` for all `m ≥ 141`. -/
def lin (a o k : ℕ) (p : ℕ × ℕ) : Bool :=
  Nat.ble (k * p.1) a && Nat.ble (k * p.2 + k * p.1 * 141 + 1) (o * a + a * 141)

theorem lin_sound {a o k m : ℕ} {p : ℕ × ℕ} (hm : 141 ≤ m) (h : lin a o k p = true) :
    k * spd m p < (m + o) * a := by
  unfold lin at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u, m = u + 141 := ⟨m - 141, by omega⟩
  have h3 : k * p.1 * u ≤ a * u := Nat.mul_le_mul_right _ h1
  have e1 : k * spd (u + 141) p = k * p.1 * u + (k * p.2 + k * p.1 * 141) := by
    unfold spd; ring
  have e2 : (u + 141 + o) * a = a * u + (o * a + a * 141) := by ring
  omega

/-- `(m+o) a (m+1) > k (z m + c) (m+5)` for all `m ≥ 141` (sufficient test). -/
def quad (a o k : ℕ) (p : ℕ × ℕ) : Bool :=
  let A : ℤ := (a : ℤ) - k * p.1
  let B : ℤ := (a : ℤ) * (o + 1) - k * (p.2 + 5 * p.1)
  let C : ℤ := (a : ℤ) * o - 5 * k * p.2
  decide (0 ≤ A) && decide (0 ≤ A * 141 + B) && decide (0 < (A * 141 + B) * 141 + C)

theorem quad_sound {a o k m : ℕ} {p : ℕ × ℕ} (hm : 141 ≤ m) (h : quad a o k p = true) :
    k * spd m p * (m + 5) < (m + o) * a * (m + 1) := by
  unfold quad at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have mr : (141 : ℤ) ≤ m := by exact_mod_cast hm
  have key : (0 : ℤ) < (m + o) * a * (m + 1) - k * (p.1 * m + p.2) * (m + 5) := by
    have e : ((m : ℤ) + o) * a * (m + 1) - k * (p.1 * m + p.2) * (m + 5)
        = (((a : ℤ) - k * p.1) * m + ((a : ℤ) * (o + 1) - k * (p.2 + 5 * p.1))) * m
          + ((a : ℤ) * o - 5 * k * p.2) := by ring
    rw [e]
    have s1 : ((a : ℤ) - k * p.1) * 141 + ((a : ℤ) * (o + 1) - k * (p.2 + 5 * p.1))
        ≤ ((a : ℤ) - k * p.1) * m + ((a : ℤ) * (o + 1) - k * (p.2 + 5 * p.1)) := by
      have := mul_le_mul_of_nonneg_left mr h1; linarith
    have s2 := mul_le_mul s1 mr (by norm_num) (le_trans h2 s1)
    linarith
  have : ((k * spd m p * (m + 5) : ℕ) : ℤ) < (((m + o) * a * (m + 1) : ℕ) : ℤ) := by
    unfold spd; push_cast; linarith
  exact_mod_cast this

/-- The witness of the hole `d` cannot also serve the pivot `o`. -/
def viol (f : Bool) (d : Dm) (o : ℕ) : Bool :=
  Nat.ble 1 d.j && Nat.ble d.j 6 && !(d.j == o) &&
    (lin (7 - d.j) o (d.j - o + (o - d.j)) d.L && lin (7 - d.j) o (d.j - o + (o - d.j)) d.R) &&
    (!f || quad (7 - d.j) o (d.j - o + (o - d.j)) d.L
      || quad (7 - d.j) o (d.j - o + (o - d.j)) d.R)

theorem two_dvd_dist {m i j v : ℕ} (hij : i ≠ j) (hv : 0 < v) (h1 : (m + i) ∣ v)
    (h2 : (m + j) ∣ v) : (m + i) * (m + j) ≤ (i - j + (j - i)) * v := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [show i - j + (j - i) = j - i by omega]; exact two_dvd h hv h1 h2
  · rw [show i - j + (j - i) = i - j by omega, Nat.mul_comm]; exact two_dvd h hv h2 h1

theorem viol_sound {f : Bool} {m o v : ℕ} {d : Dm} (hm : 141 ≤ m) (hv : 0 < v)
    (h : viol f d o = true) (h1 : (m + d.j) ∣ v)
    (hb : bif f then Bd m d.j (spd m d.L) (spd m d.R) v
      else Tight m d.j (spd m d.L) (spd m d.R) v) (h2 : (m + o) ∣ v) : False := by
  unfold viol at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨_, hj6⟩, ne⟩, l1, l2⟩, qq⟩ := h
  have P := two_dvd_dist ne hv h1 h2
  set k := d.j - o + (o - d.j)
  set a := 7 - d.j with ha
  set q := m + d.j with hq
  have q0 : 0 < q := by omega
  -- `q (m+o) a ≤ k v a`
  have P' : q * ((m + o) * a) ≤ k * (v * a) := by
    have := Nat.mul_le_mul_right a P
    rwa [Nat.mul_assoc, Nat.mul_assoc] at this
  have goT : Tight m d.j (spd m d.L) (spd m d.R) v → False := by
    intro hb
    have go : ∀ p, lin a o k p = true → v * a ≤ q * spd m p → False := by
      intro p hl hbb
      have s := Nat.mul_lt_mul_of_pos_left (lin_sound hm hl) q0
      have t := Nat.mul_le_mul_left k hbb
      have e : k * (q * spd m p) = q * (k * spd m p) := by ring
      omega
    rcases hb with hb | hb
    · exact go _ l1 hb
    · exact go _ l2 hb
  cases f with
  | false => exact goT hb
  | true =>
    rcases hb with hb | hb
    · exact goT hb
    have go : ∀ p, quad a o k p = true →
        v * a * (m + 1) ≤ (m + 5) * (q * spd m p) → False := by
      intro p hl hbb
      have s := Nat.mul_lt_mul_of_pos_left (quad_sound hm hl) q0
      have t := Nat.mul_le_mul_left k hbb
      have u := Nat.mul_le_mul_right (m + 1) P'
      have e1 : k * ((m + 5) * (q * spd m p)) = q * (k * spd m p * (m + 5)) := by ring
      have e2 : q * ((m + o) * a) * (m + 1) = q * ((m + o) * a * (m + 1)) := by ring
      have e3 : k * (v * a) * (m + 1) = k * (v * a * (m + 1)) := by ring
      omega
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at qq
    rcases qq with qq | qq
    · exact go _ qq hb.1
    · exact go _ qq hb.2

def isHole (d : Dm) : Bool := Nat.ble 1 d.j && Nat.ble d.j 6

def clash (f : Bool) (L : List (Dm × Bool)) : Bool :=
  L.any (fun p => L.any (fun r => (p.2 == r.2) && viol f p.1 r.1.j))

/-- Every admissible assignment of the demands to the two speeds contains a violation. In
mode `f = true` all holes go to the first speed. -/
def elim (f : Bool) : List (Dm × Bool) → List Dm → Bool
  | acc, [] => clash f acc
  | acc, d :: ds => elim f ((d, true) :: acc) ds &&
      ((f && isHole d) || elim f ((d, false) :: acc) ds)

/-- The demand `d` is served by the speed `v`. -/
def Serves (f : Bool) (m : ℕ) (d : Dm) (v : ℕ) : Prop :=
  (m + d.j) ∣ v ∧ (isHole d = true → bif f then Bd m d.j (spd m d.L) (spd m d.R) v
    else Tight m d.j (spd m d.L) (spd m d.R) v)

theorem elim_sound {f : Bool} {m x y : ℕ} (hm : 141 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    ∀ (ds : List Dm) (acc : List (Dm × Bool)),
      (∀ p ∈ acc, Serves f m p.1 (bif p.2 then x else y)) →
      (∀ d ∈ ds, Serves f m d x ∨ ((f && isHole d) = false ∧ Serves f m d y)) →
      elim f acc ds = true → False := by
  intro ds
  induction ds with
  | nil =>
    intro acc ha _ h
    rw [elim, clash, List.any_eq_true] at h
    obtain ⟨p, hp, h⟩ := h
    obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, hv⟩ := h
    have a := ha p hp
    have b := ha r hr
    rw [← e] at b
    have v0 : 0 < (bif p.2 then x else y) := by cases p.2 <;> assumption
    have hole : isHole p.1 = true := by
      have hv' := hv
      unfold viol at hv'
      simp only [Bool.and_eq_true] at hv'
      unfold isHole
      rw [Bool.and_eq_true]
      exact ⟨hv'.1.1.1.1, hv'.1.1.1.2⟩
    exact viol_sound hm v0 hv a.1 (a.2 hole) b.1
  | cons d ds ih =>
    intro acc ha hd h
    rw [elim, Bool.and_eq_true] at h
    have hrest : ∀ e ∈ ds, Serves f m e x ∨ ((f && isHole e) = false ∧ Serves f m e y) :=
      fun e he => hd e (List.mem_cons_of_mem _ he)
    rcases hd d List.mem_cons_self with c | ⟨g, c⟩
    · refine ih _ ?_ hrest h.1
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact c
      · exact ha p hp
    · have h2 := h.2
      rw [g, Bool.false_or] at h2
      refine ih _ ?_ hrest h2
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact c
      · exact ha p hp

end LRSpectrumFull.J6
