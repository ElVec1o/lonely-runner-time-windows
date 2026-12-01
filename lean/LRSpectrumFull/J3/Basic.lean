/- J(3): statement and Lemmas 1, 2, 3, 4 (computer-assisted). -/
import Mathlib.Tactic
import LRSpectrumFull.NearestInteger

namespace LRSpectrumFull.J3

/-- `x` is at distance at least `1/N` from every integer (witnessed form). -/
def Good (N : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) + 1 / N ≤ x ∧ x ≤ z + 1 - 1 / N

/-- `t ∈ [1/(m+4), (m+3)/(m(m+4))]`. -/
def InI (m : ℕ) (t : ℝ) : Prop :=
  1 / ((m : ℝ) + 4) ≤ t ∧ t ≤ ((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4))

/-- The conclusion of J(3) for one `m` and three speeds, in `Good` form. -/
def Wit (m a b c : ℕ) : Prop :=
  ∃ t : ℝ, InI m t ∧ Good (m + 4) (a * t) ∧ Good (m + 4) (b * t) ∧ Good (m + 4) (c * t)

/-- **J(3)**. -/
def J3Statement : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ∃ t : ℝ, 1 / ((m : ℝ) + 4) ≤ t ∧ t ≤ ((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4)) ∧
      1 / ((m : ℝ) + 4) ≤ nearestIntDist ((a : ℝ) * t) ∧
      1 / ((m : ℝ) + 4) ≤ nearestIntDist ((b : ℝ) * t) ∧
      1 / ((m : ℝ) + 4) ≤ nearestIntDist ((c : ℝ) * t)

theorem le_nid_of_good {N : ℕ} (hN : 0 < N) {x : ℝ} (h : Good N x) :
    1 / (N : ℝ) ≤ nearestIntDist x := by
  obtain ⟨z, h1, h2⟩ := h
  have hp : (0 : ℝ) < 1 / (N : ℝ) := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have e : nearestIntDist x = nearestIntDist (x - z) := by
    have := nearestIntDist_add_int (x - z) z
    rw [sub_add_cancel] at this
    exact this
  rw [e]
  exact nearestIntDist_ge (by linarith) (by linarith) (by linarith) (by linarith)

theorem cast_N (m : ℕ) : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring

/-- Natural-number criterion for `Good` at a rational point. -/
theorem good_of_nat {N q p z : ℕ} (hN : 0 < N) (hq : 0 < q)
    (h1 : (z * N + 1) * q ≤ p * N) (h2 : p * N + q ≤ (z + 1) * N * q) :
    Good N ((p : ℝ) / q) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1' : ((z : ℝ) * N + 1) * q ≤ p * N := by exact_mod_cast h1
  have h2' : (p : ℝ) * N + q ≤ ((z : ℝ) + 1) * N * q := by exact_mod_cast h2
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, le_div_iff₀ hqr]
    have e : ((z : ℝ) + 1 / N) * q = (((z : ℝ) * N + 1) * q) / N := by field_simp
    rw [e, div_le_iff₀ hNr]; exact h1'
  · rw [Int.cast_natCast, div_le_iff₀ hqr]
    have e : ((z : ℝ) + 1 - 1 / N) * q = (((z : ℝ) + 1) * N * q - q) / N := by
      field_simp
    rw [e, le_div_iff₀ hNr]; linarith

/-- **Lemma 1**: every speed `j ≤ m` (`j ≥ 1`) is good on the whole interval. -/
theorem lemma1 {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hjm : j ≤ m) {t : ℝ} (ht : InI m t) :
    Good (m + 4) (j * t) := by
  obtain ⟨hlo, hhi⟩ := ht
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjmr : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hNr : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have ht0 : 0 ≤ t := le_trans (by positivity) hlo
  refine ⟨0, ?_, ?_⟩
  · rw [cast_N, Int.cast_zero, zero_add]
    calc 1 / ((m : ℝ) + 4) ≤ t := hlo
      _ = 1 * t := (one_mul t).symm
      _ ≤ j * t := mul_le_mul_of_nonneg_right hjr ht0
  · rw [cast_N, Int.cast_zero, zero_add]
    calc (j : ℝ) * t ≤ m * (((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4))) :=
          mul_le_mul hjmr hhi ht0 hmr.le
      _ = 1 - 1 / ((m : ℝ) + 4) := by field_simp; ring

/-- The pivots `1/(m+j)`, `j = 1..4`, lie in the interval. -/
theorem pivot_mem {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    InI m (1 / ((m : ℝ) + j)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj4r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hmr.le (sub_nonneg.2 hjr)]

/-- **Lemma 2** (pivot witness): if `m+j ∤ w` then `w` is good at `1/(m+j)`. -/
theorem lemma2 {m j w : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (h : ¬ (m + j) ∣ w) :
    Good (m + 4) (w * (1 / ((m : ℝ) + j))) := by
  have e : (w : ℝ) * (1 / ((m : ℝ) + j)) = (w : ℝ) / ((m + j : ℕ) : ℝ) := by
    push_cast; ring
  rw [e]
  have hq : 0 < m + j := by omega
  have hr0 : 0 < w % (m + j) :=
    Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
  have hr1 : w % (m + j) < m + j := Nat.mod_lt _ hq
  have hw := Nat.div_add_mod w (m + j)
  set k := w / (m + j)
  set r := w % (m + j)
  refine good_of_nat (z := k) (by omega) hq ?_ ?_
  · have h1 : m + j ≤ r * (m + 4) :=
      le_trans (show m + j ≤ m + 4 by omega) (Nat.le_mul_of_pos_left _ hr0)
    calc (k * (m + 4) + 1) * (m + j) = (m + j) * k * (m + 4) + (m + j) := by ring
      _ ≤ (m + j) * k * (m + 4) + r * (m + 4) := by omega
      _ = w * (m + 4) := by rw [← hw]; ring
  · have h2 : r * (m + 4) + (m + j) ≤ (m + j) * (m + 4) := by
      have h3 : (r + 1) * (m + 4) ≤ (m + j) * (m + 4) := Nat.mul_le_mul_right _ hr1
      have h4 : (r + 1) * (m + 4) = r * (m + 4) + (m + 4) := by ring
      omega
    calc w * (m + 4) + (m + j) = (m + j) * k * (m + 4) + (r * (m + 4) + (m + j)) := by
          rw [← hw]; ring
      _ ≤ (m + j) * k * (m + 4) + (m + j) * (m + 4) := by omega
      _ = (k + 1) * (m + 4) * (m + j) := by ring

/-- Two divisors `a < b` of `w > 0`: `a b ≤ (b - a) w`. -/
theorem pair_lcm {a b w : ℕ} (hab : a < b) (hw : 0 < w) (ha : a ∣ w) (hb : b ∣ w) :
    a * b ≤ (b - a) * w := by
  have h1 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have h2 : Nat.lcm a b ≤ w := Nat.le_of_dvd hw (Nat.lcm_dvd ha hb)
  have h3 : Nat.gcd a b ≤ b - a :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))
  calc a * b = Nat.gcd a b * Nat.lcm a b := h1.symm
    _ ≤ (b - a) * w := Nat.mul_le_mul h3 h2

/-- Three divisors `a < b < c` of `w > 0`. -/
theorem triple_lcm {a b c w : ℕ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w)
    (ha : a ∣ w) (hb : b ∣ w) (hc : c ∣ w) :
    a * b * c ≤ (b - a) * ((c - a) * (c - b)) * w := by
  have h1 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have h3 : Nat.gcd a b ≤ b - a :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))
  set L := Nat.lcm a b with hL
  have h4 : Nat.gcd L c * Nat.lcm L c = L * c := Nat.gcd_mul_lcm L c
  have h5 : Nat.lcm L c ≤ w :=
    Nat.le_of_dvd hw (Nat.lcm_dvd (Nat.lcm_dvd ha hb) hc)
  have hLd : L ∣ a * b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
  have h6 : Nat.gcd L c ∣ Nat.gcd a c * Nat.gcd b c := by
    have h7 : Nat.gcd L c ∣ Nat.gcd (a * b) c := Nat.gcd_dvd_gcd_of_dvd_left c hLd
    exact h7.trans (Nat.gcd_mul_left_dvd_mul_gcd c a b)
  have hga : Nat.gcd a c ≤ c - a :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_left a c))
  have hgb : Nat.gcd b c ≤ c - b :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right b c) (Nat.gcd_dvd_left b c))
  have h9 : Nat.gcd L c ≤ (c - a) * (c - b) := by
    have hpos : 0 < Nat.gcd a c * Nat.gcd b c :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha0) (Nat.gcd_pos_of_pos_left _ (by omega))
    exact (Nat.le_of_dvd hpos h6).trans (Nat.mul_le_mul hga hgb)
  calc a * b * c = Nat.gcd a b * (L * c) := by rw [← h1]; ring
    _ = Nat.gcd a b * (Nat.gcd L c * Nat.lcm L c) := by rw [h4]
    _ ≤ (b - a) * (((c - a) * (c - b)) * w) := Nat.mul_le_mul h3 (Nat.mul_le_mul h9 h5)
    _ = (b - a) * ((c - a) * (c - b)) * w := by ring

/-- **Lemma 3**: a simple speed (`3 s ≤ m(m+2)`) is divisible by at most one of `m+1 .. m+4`. -/
theorem lemma3 {m s i j : ℕ} (hs : 0 < s) (hT : 3 * s ≤ m * (m + 2)) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 4) (h1 : (m + i) ∣ s) (h2 : (m + j) ∣ s) : False := by
  have h := pair_lcm (show m + i < m + j by omega) hs h1 h2
  have h3 : (m + j - (m + i)) * s ≤ 3 * s := Nat.mul_le_mul_right _ (by omega)
  have h4 : (m + i) * (m + j) ≤ m * (m + 2) := le_trans h (le_trans h3 hT)
  have h5 : (m + 1) * (m + 2) ≤ (m + i) * (m + j) := Nat.mul_le_mul (by omega) (by omega)
  have h6 : m * (m + 2) < (m + 1) * (m + 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- **Lemma 4**: for a simple speed, on the interval there is at most one bad zone:
off the open zone around one integer `z`, the speed is good. -/
theorem lemma4 {m s : ℕ} (hm : 0 < m) (hT : 3 * s ≤ m * (m + 2)) :
    ∃ z : ℤ, ∀ t : ℝ, InI m t →
      ((s : ℝ) * t ≤ z - 1 / ((m : ℝ) + 4) ∨ (z : ℝ) + 1 / ((m : ℝ) + 4) ≤ s * t) →
      Good (m + 4) (s * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hNr : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  set e : ℝ := 1 / ((m : ℝ) + 4) with he
  set xlo : ℝ := (s : ℝ) * e with hx
  refine ⟨⌊xlo - e⌋ + 1, fun t ht h => ?_⟩
  obtain ⟨hlo, hhi⟩ := ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hxt : xlo ≤ (s : ℝ) * t := mul_le_mul_of_nonneg_left hlo hs0
  have hTr : (3 : ℝ) * s ≤ m * (m + 2) := by exact_mod_cast hT
  have hlen : (s : ℝ) * t ≤ xlo + (1 - 2 * e) := by
    have h1 : (s : ℝ) * t ≤ s * (((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4))) :=
      mul_le_mul_of_nonneg_left hhi hs0
    have h2 : s * (((m : ℝ) + 3) / ((m : ℝ) * ((m : ℝ) + 4))) - xlo
        = 3 * s / (m * ((m : ℝ) + 4)) := by
      rw [hx, he]; field_simp; ring
    have h3 : 3 * (s : ℝ) / (m * ((m : ℝ) + 4)) ≤ 1 - 2 * e := by
      have h4 : 1 - 2 * e = m * ((m : ℝ) + 2) / (m * ((m : ℝ) + 4)) := by
        rw [he]; field_simp; ring
      rw [h4]
      exact div_le_div_of_nonneg_right hTr (by positivity)
    linarith
  have f1 := Int.floor_le (xlo - e)
  have f2 := Int.lt_floor_add_one (xlo - e)
  rcases h with h | h
  · refine ⟨⌊xlo - e⌋, ?_, ?_⟩
    · rw [cast_N, ← he]; linarith
    · rw [cast_N, ← he]; push_cast at h; linarith
  · refine ⟨⌊xlo - e⌋ + 1, ?_, ?_⟩
    · rw [cast_N, ← he]; exact h
    · rw [cast_N, ← he]; push_cast; linarith

end LRSpectrumFull.J3
