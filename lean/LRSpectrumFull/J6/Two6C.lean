/- J(6), two big speeds, `m ≥ 141`: the elimination applied to a list of demands, and the
two exceptional configurations. -/
import LRSpectrumFull.J6.Two6B

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

/-- What the geometry gives for one demand. -/
def Geo (m x y : ℕ) (d : Dm) : Prop :=
  (isHole d = true ∧ d.j ≤ 6 ∧ spd m d.L ≤ 2 * m + 14 ∧ spd m d.R ≤ 2 * m + 14 ∧
    (((m + d.j) ∣ x ∧ Tight m d.j (spd m d.L) (spd m d.R) x) ∨
      ((m + d.j) ∣ y ∧ Tight m d.j (spd m d.L) (spd m d.R) y) ∨
      (Large m y ∧ (m + d.j) ∣ x ∧ Bd m d.j (spd m d.L) (spd m d.R) x) ∨
      (Large m x ∧ (m + d.j) ∣ y ∧ Bd m d.j (spd m d.L) (spd m d.R) y))) ∨
  (isHole d = false ∧ ((m + d.j) ∣ x ∨ (m + d.j) ∣ y))

theorem Geo.swap {m x y : ℕ} {d : Dm} (h : Geo m x y d) : Geo m y x d := by
  rcases h with ⟨a, b, c, e, h⟩ | h
  · refine Or.inl ⟨a, b, c, e, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr ⟨h.1, h.2.symm⟩

/-- If some speed is too large to be a witness, the other one serves every hole. -/
theorem large_case {m x y : ℕ} (hm : 141 ≤ m) (hx : 0 < x) (hy : 0 < y) (ds : List Dm)
    (g : ∀ d ∈ ds, Geo m x y d) (ly : Large m y) (e : elim true [] ds = true) : False := by
  refine elim_sound (f := true) hm hx hy ds [] (by simp) (fun d hd => ?_) e
  rcases g d hd with ⟨hh, j6, l1, r1, h⟩ | h
  · rcases h with h | h | h | h
    · exact Or.inl ⟨h.1, fun _ => tight_bd h.2⟩
    · exact absurd ly (not_large j6 l1 r1 (tight_bd h.2))
    · exact Or.inl ⟨h.2.1, fun _ => h.2.2⟩
    · exact absurd ly (not_large j6 l1 r1 h.2.2)
  · rcases h.2 with c | c
    · exact Or.inl ⟨c, fun k => by rw [h.1] at k; exact Bool.noConfusion k⟩
    · exact Or.inr ⟨by rw [h.1, Bool.and_false],
        c, fun k => by rw [h.1] at k; exact Bool.noConfusion k⟩

/-- Either a contradiction through a large speed, or every demand is served tightly. -/
theorem geo_tight {m x y : ℕ} (hm : 141 ≤ m) (hx : 0 < x) (hy : 0 < y) (ds : List Dm)
    (g : ∀ d ∈ ds, Geo m x y d) (e : elim true [] ds = true) :
    ∀ d ∈ ds, Serves false m d x ∨ Serves false m d y := by
  intro d hd
  rcases g d hd with ⟨_, _, _, _, h⟩ | h
  · rcases h with h | h | h | h
    · exact Or.inl ⟨h.1, fun _ => h.2⟩
    · exact Or.inr ⟨h.1, fun _ => h.2⟩
    · exact (large_case hm hx hy ds g h.1 e).elim
    · exact (large_case hm hy hx ds (fun d hd => (g d hd).swap) h.1 e).elim
  · rcases h.2 with c | c
    · exact Or.inl ⟨c, fun k => by rw [h.1] at k; exact Bool.noConfusion k⟩
    · exact Or.inr ⟨c, fun k => by rw [h.1] at k; exact Bool.noConfusion k⟩

/-! ### Exceptional configurations -/

/-- A modulus pair dividing `v`: `q p ≤ gcd · v`. -/
theorem prod_le_gcd {q p v : ℕ} (hv : 0 < v) (h1 : q ∣ v) (h2 : p ∣ v) :
    q * p ≤ Nat.gcd q p * v := by
  rw [← Nat.gcd_mul_lcm q p]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hv (Nat.lcm_dvd h1 h2))

/-- The gcd of two moduli is bounded below by the size bound. -/
theorem gcd_lower {q p v g A B c : ℕ} (hq : 0 < q) (hg : g = Nat.gcd q p) (hv : 0 < v)
    (h1 : q ∣ v) (h2 : p ∣ v) (hb : v * c ≤ q * B) (hA : A = p * c) : A ≤ g * B := by
  have h := Nat.mul_le_mul_right c (prod_le_gcd hv h1 h2)
  rw [← hg] at h
  have h3 : g * (v * c) ≤ g * (q * B) := Nat.mul_le_mul_left _ hb
  have e1 : q * p * c = q * A := by rw [hA]; ring
  have e2 : g * v * c = g * (v * c) := by ring
  have e3 : g * (q * B) = q * (g * B) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega) hq

theorem gcd_mod {m i j d : ℕ} (hij : i < j) (hd : d = j - i) :
    Nat.gcd (m + i) (m + j) ∣ d := hd ▸ gcd_shift hij

/-- A speed `v` cannot be bad on a long closed hole. -/
theorem hole_kill {m j sL sR u v : ℕ} (hv : 0 < v)
    (cov : ∀ t, HoleSet m j sL sR t → ¬ (Good (m + 7) (u * t) ∧ Good (m + 7) (v * t)))
    (good : ∀ t, HoleSet m j sL sR t → Good (m + 7) (u * t)) (lo hi : ℝ)
    (hlo : lo = 1 / ((m + j : ℕ) : ℝ) - (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * (m + j : ℕ) * sL))
    (hhi : hi = 1 / ((m + j : ℕ) : ℝ) + (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * (m + j : ℕ) * sR))
    (hle : lo ≤ hi) (long : 2 ≤ (hi - lo) * (((m + 7 : ℕ) : ℝ) * v)) : False := by
  have := bad_len (N := m + 7) (w := v) (by omega) hv lo hi hle (by
    intro t ht g
    have hh : HoleSet m j sL sR t := ⟨hlo ▸ ht.1, hhi ▸ ht.2⟩
    exact cov t hh ⟨good t hh, g⟩)
  linarith

/-- `u/q` has fractional part near `c`, so `u` is good near `1/q`. -/
theorem near_good {N : ℕ} {u q t c e B : ℝ} {k : ℤ} (hN : 10 ≤ N) (e1 : u * (1 / q) = k + c + e)
    (e0 : 0 ≤ e) (e2 : e ≤ 1 / 10) (c1 : 1 / 5 ≤ c) (c2 : c ≤ 1 / 4)
    (d : |u * (t - 1 / q)| ≤ B) (B1 : B ≤ 1 / 10) : Good N (u * t) := by
  have hNr : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have n1 : (1 : ℝ) / N ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hNr
  have a := abs_le.1 (le_trans d B1)
  have eq : u * t = u * (1 / q) + u * (t - 1 / q) := by ring
  refine ⟨k, ?_, ?_⟩
  · rw [eq, e1]; linarith [a.1]
  · rw [eq, e1]; linarith [a.2]

/-- The common estimate of the two residue families: `u = (m+7)(q+1)/h` or
`(q+1)(q+5)/h` is good on a hole around `1/q`. -/
theorem fam_good {m j sL sR u h w a : ℕ} {k : ℤ} {c e : ℝ} (hm : 141 ≤ m) (hj : 1 ≤ j)
    (hj2 : j ≤ 2) (hsL : m ≤ sL) (hsR : m + j - 1 ≤ sR) (hsR' : sR ≤ sL)
    (ha : (a : ℝ) = 7 - j) (hh : 4 ≤ h) (hu : (u : ℝ) * h = w * ((m + j : ℕ) + 1))
    (hw : w ≤ m + 7)
    (e1 : (u : ℝ) * (1 / ((m + j : ℕ) : ℝ)) = k + c + e)
    (e0 : 0 ≤ e) (e2 : e ≤ 1 / 10) (c1 : 1 / 5 ≤ c) (c2 : c ≤ 1 / 4) {t : ℝ}
    (ht : HoleSet m j sL sR t) : Good (m + 7) ((u : ℝ) * t) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  set q : ℝ := ((m + j : ℕ) : ℝ) with hq
  have qm : (m : ℝ) + 1 ≤ q := by
    rw [hq]; exact_mod_cast (show m + 1 ≤ m + j by omega)
  have q0 : 0 < q := by linarith
  have n0 : (0 : ℝ) < ((m + 7 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 7 by omega)
  have Rr : q - 1 ≤ sR := by
    have : m + j ≤ sR + 1 := by omega
    have : q ≤ (sR : ℝ) + 1 := by rw [hq]; exact_mod_cast this
    linarith
  have R0 : (0 : ℝ) < sR := by linarith
  have LR : (sR : ℝ) ≤ sL := by exact_mod_cast hsR'
  have a0 : (0 : ℝ) ≤ 7 - j := by rw [← ha]; exact Nat.cast_nonneg _
  have a6 : (7 : ℝ) - j ≤ 6 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  set D : ℝ := (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * q * sR) with hD
  have D0 : 0 ≤ D := div_nonneg a0 (mul_pos (mul_pos n0 q0) R0).le
  have abs1 : |t - 1 / q| ≤ D := by
    have h1 : (7 - j : ℝ) / (((m + 7 : ℕ) : ℝ) * q * sL) ≤ D :=
      div_le_div_of_nonneg_left a0 (mul_pos (mul_pos n0 q0) R0)
        (mul_le_mul_of_nonneg_left LR (mul_pos n0 q0).le)
    exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have ub : (u : ℝ) ≤ ((m + 7 : ℕ) : ℝ) * (q + 1) / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
    have wr : (w : ℝ) ≤ ((m + 7 : ℕ) : ℝ) := by exact_mod_cast hw
    exact le_trans (mul_le_mul_of_nonneg_left h4 u0)
      (hu ▸ mul_le_mul_of_nonneg_right wr (by linarith))
  refine near_good (N := m + 7) (q := q) (c := c) (e := e) (k := k)
    (B := ((m + 7 : ℕ) : ℝ) * (q + 1) / 4 * D) (by omega) e1 e0 e2 c1 c2 ?_ ?_
  · rw [abs_mul, abs_of_nonneg u0]
    exact mul_le_mul ub abs1 (abs_nonneg _) (div_nonneg (mul_nonneg n0.le (by linarith))
      (by norm_num))
  · have e : ((m + 7 : ℕ) : ℝ) * (q + 1) / 4 * D = (q + 1) * (7 - j) / (4 * (q * sR)) := by
      rw [hD]; field_simp
    rw [e, div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos q0 R0)) (by norm_num)]
    have x1 : (q + 1) * (7 - j) ≤ (q + 1) * 6 := mul_le_mul_of_nonneg_left a6 (by linarith)
    have x2 : q * 140 ≤ q * sR := mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith

end LRSpectrumFull.J6
