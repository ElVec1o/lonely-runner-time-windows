/- J(4) for `m ≥ 29`, by hand (no computation beyond three small `decide` skeletons), and hence
J(4) for every `m ≥ 4`.

Notation: `N = m+5`, `I0 = [1/N, (m+4)/(mN)]`, pivots `1/(m+j)`, `j = 1..5`. A speed `w` is
simple if `4w ≤ m(m+3)`, big otherwise.

* 0 or 1 big speed: a pivot, or a point next to a pivot.
* 4 big speeds, 3 big speeds, 2 big speeds with a simple speed outside `m+1 .. m+5`: measure.
* 2 big speeds, simple speeds `m+e1`, `m+e2`, `{e1,e2} ≠ {2,4}`: a one-sided interval of length
  `1/N²` at some pivot is good for both simple speeds and too long for the two big ones.
* simple speeds `m+2`, `m+4`: pivots 1 and 3 and a count of witnesses. -/
import LRSpectrumFull.J45.Main4
import LRSpectrumFull.J3.Measure
import Mathlib.Data.Fintype.Option

namespace LRSpectrumFull.J45

open LRSpectrumFull LRSpectrumFull.J3 MeasureTheory Set

/-- `t ∈ [1/(m+5), (m+4)/(m(m+5))]`. -/
def InI4 (m : ℕ) (t : ℝ) : Prop :=
  1 / ((m : ℝ) + 5) ≤ t ∧ t ≤ ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5))

/-- Every speed of the list is good at one common point of the window. -/
def Wit4 (m : ℕ) (l : List ℕ) : Prop :=
  ∃ t : ℝ, InI4 m t ∧ ∀ w ∈ l, Good (m + 5) ((w : ℝ) * t)

theorem Wit4.perm {m : ℕ} {l l' : List ℕ} (h : Wit4 m l) (p : l.Perm l') : Wit4 m l' := by
  obtain ⟨t, hI, hg⟩ := h
  exact ⟨t, hI, fun w hw => hg w (p.mem_iff.2 hw)⟩

theorem cast5 (m : ℕ) : ((m + 5 : ℕ) : ℝ) = (m : ℝ) + 5 := by push_cast; ring

/-- The pivots `1/(m+j)`, `j = 1..5`, lie in the window. -/
theorem pivot4_mem {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) (hj5 : j ≤ 5) :
    InI4 m (1 / ((m : ℝ) + j)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hmr.le (sub_nonneg.2 hjr)]

/-- Pivot witness. -/
theorem pivot4_good {m j w : ℕ} (hj : 1 ≤ j) (hj5 : j ≤ 5) (h : ¬ (m + j) ∣ w) :
    Good (m + 5) ((w : ℝ) * (1 / ((m : ℝ) + j))) := by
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
  · have h1 : m + j ≤ r * (m + 5) :=
      le_trans (show m + j ≤ m + 5 by omega) (Nat.le_mul_of_pos_left _ hr0)
    calc (k * (m + 5) + 1) * (m + j) = (m + j) * k * (m + 5) + (m + j) := by ring
      _ ≤ (m + j) * k * (m + 5) + r * (m + 5) := by omega
      _ = w * (m + 5) := by rw [← hw]; ring
  · have h2 : r * (m + 5) + (m + j) ≤ (m + j) * (m + 5) := by
      have h3 : (r + 1) * (m + 5) ≤ (m + j) * (m + 5) := Nat.mul_le_mul_right _ hr1
      have h4 : (r + 1) * (m + 5) = r * (m + 5) + (m + 5) := by ring
      omega
    calc w * (m + 5) + (m + j) = (m + j) * k * (m + 5) + (r * (m + 5) + (m + j)) := by
          rw [← hw]; ring
      _ ≤ (m + j) * k * (m + 5) + (m + j) * (m + 5) := by omega
      _ = (k + 1) * (m + 5) * (m + j) := by ring

/-- A simple speed is divisible by at most one of `m+1 .. m+5`. -/
theorem simple_one {m s i j : ℕ} (hs : 0 < s) (hT : 4 * s ≤ m * (m + 3)) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ 5) (h1 : (m + i) ∣ s) (h2 : (m + j) ∣ s) : False := by
  have h := pair_lcm (show m + i < m + j by omega) hs h1 h2
  have h3 : (m + j - (m + i)) * s ≤ 4 * s := Nat.mul_le_mul_right _ (by omega)
  have h4 : (m + i) * (m + j) ≤ m * (m + 3) := le_trans h (le_trans h3 hT)
  have h5 : (m + 1) * (m + 2) ≤ (m + i) * (m + j) := Nat.mul_le_mul (by omega) (by omega)
  have e : (m + 1) * (m + 2) = m * (m + 3) + 2 := by ring
  omega

/-- A simple speed has at most one bad zone on the window. -/
theorem zone4 {m s : ℕ} (hm : 0 < m) (hT : 4 * s ≤ m * (m + 3)) :
    ∃ z : ℤ, ∀ t : ℝ, InI4 m t →
      ((s : ℝ) * t ≤ z - 1 / ((m : ℝ) + 5) ∨ (z : ℝ) + 1 / ((m : ℝ) + 5) ≤ s * t) →
      Good (m + 5) (s * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hNr : (0 : ℝ) < (m : ℝ) + 5 := by positivity
  set e : ℝ := 1 / ((m : ℝ) + 5) with he
  set xlo : ℝ := (s : ℝ) * e with hx
  refine ⟨⌊xlo - e⌋ + 1, fun t ht h => ?_⟩
  obtain ⟨hlo, hhi⟩ := ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hxt : xlo ≤ (s : ℝ) * t := mul_le_mul_of_nonneg_left hlo hs0
  have hTr : (4 : ℝ) * s ≤ m * (m + 3) := by exact_mod_cast hT
  have hlen : (s : ℝ) * t ≤ xlo + (1 - 2 * e) := by
    have h1 : (s : ℝ) * t ≤ s * (((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5))) :=
      mul_le_mul_of_nonneg_left hhi hs0
    have h2 : s * (((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5))) - xlo
        = 4 * s / (m * ((m : ℝ) + 5)) := by
      rw [hx, he]; field_simp; ring
    have h3 : 4 * (s : ℝ) / (m * ((m : ℝ) + 5)) ≤ 1 - 2 * e := by
      have h4 : 1 - 2 * e = m * ((m : ℝ) + 3) / (m * ((m : ℝ) + 5)) := by
        rw [he]; field_simp; ring
      rw [h4]
      exact div_le_div_of_nonneg_right hTr (by positivity)
    linarith
  have f1 := Int.floor_le (xlo - e)
  have f2 := Int.lt_floor_add_one (xlo - e)
  rcases h with h | h
  · refine ⟨⌊xlo - e⌋, ?_, ?_⟩
    · rw [cast5, ← he]; linarith
    · rw [cast5, ← he]; push_cast at h; linarith
  · refine ⟨⌊xlo - e⌋ + 1, ?_, ?_⟩
    · rw [cast5, ← he]; exact h
    · rw [cast5, ← he]; push_cast; linarith

/-! ### At most one big speed -/

/-- Margin test at `1/(m+j) + 1/(N w)`. -/
theorem margin_plus {m j s w : ℕ} (hj : 1 ≤ j) (hj5 : j ≤ 5) (hw : 0 < w)
    (hnd : ¬ (m + j) ∣ s)
    (h : (m + j) * s + (m + j) * w + (s % (m + j)) * ((m + 5) * w)
          ≤ (m + j) * ((m + 5) * w)) :
    Good (m + 5) ((s : ℝ) * (1 / ((m : ℝ) + j) + 1 / (((m : ℝ) + 5) * w))) := by
  have hq : 0 < m + j := by omega
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have e : (s : ℝ) * (1 / ((m : ℝ) + j) + 1 / (((m : ℝ) + 5) * w))
      = ((s * ((m + 5) * w + (m + j)) : ℕ) : ℝ) / (((m + j) * ((m + 5) * w) : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (m : ℝ) + j := by exact_mod_cast hq
    push_cast; field_simp
  rw [e]
  have hr0 : 0 < s % (m + j) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hs := Nat.div_add_mod s (m + j)
  set k := s / (m + j)
  set r := s % (m + j)
  refine good_of_nat (z := k) (by omega) (Nat.mul_pos hq (Nat.mul_pos (by omega) hw)) ?_ ?_
  · have h1 : (m + j) * w ≤ r * ((m + 5) * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega : m + j ≤ m + 5))
        (Nat.le_mul_of_pos_left _ hr0)
    calc (k * (m + 5) + 1) * ((m + j) * ((m + 5) * w))
        = ((m + j) * k * ((m + 5) * w) + (m + j) * w) * (m + 5) := by ring
      _ ≤ ((m + j) * k * ((m + 5) * w) + r * ((m + 5) * w)) * (m + 5) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (s * ((m + 5) * w)) * (m + 5) := by rw [← hs]; ring
      _ ≤ (s * ((m + 5) * w + (m + j))) * (m + 5) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · calc s * ((m + 5) * w + (m + j)) * (m + 5) + (m + j) * ((m + 5) * w)
        = ((m + j) * k * ((m + 5) * w) + ((m + j) * s + (m + j) * w + r * ((m + 5) * w)))
            * (m + 5) := by rw [← hs]; ring
      _ ≤ ((m + j) * k * ((m + 5) * w) + (m + j) * ((m + 5) * w)) * (m + 5) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1) * (m + 5) * ((m + j) * ((m + 5) * w)) := by ring

/-- Margin test at `1/(m+j) - 1/(N w)`. -/
theorem margin_minus {m j s w : ℕ} (hj : 1 ≤ j) (hj5 : j ≤ 5) (hw : 0 < w)
    (hnd : ¬ (m + j) ∣ s)
    (h : (m + j) * s + (m + j) * w ≤ (s % (m + j)) * ((m + 5) * w)) :
    Good (m + 5) ((s : ℝ) * (1 / ((m : ℝ) + j) - 1 / (((m : ℝ) + 5) * w))) := by
  have hq : 0 < m + j := by omega
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hle : m + j ≤ (m + 5) * w :=
    le_trans (by omega : m + j ≤ m + 5) (Nat.le_mul_of_pos_right _ hw)
  have e : (s : ℝ) * (1 / ((m : ℝ) + j) - 1 / (((m : ℝ) + 5) * w))
      = ((s * ((m + 5) * w - (m + j)) : ℕ) : ℝ) / (((m + j) * ((m + 5) * w) : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (m : ℝ) + j := by exact_mod_cast hq
    rw [Nat.cast_mul s, Nat.cast_sub hle]
    push_cast; field_simp
  rw [e]
  have hr0 : 0 < s % (m + j) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hr1 : s % (m + j) < m + j := Nat.mod_lt _ hq
  have hs := Nat.div_add_mod s (m + j)
  set k := s / (m + j)
  set r := s % (m + j)
  set D := (m + 5) * w - (m + j) with hD
  have hD' : D + (m + j) = (m + 5) * w := by omega
  have key : s * D + (m + j) * s = (m + j) * k * ((m + 5) * w) + r * ((m + 5) * w) := by
    have : s * D + (m + j) * s = s * ((m + 5) * w) := by rw [← hD']; ring
    rw [this]; conv_lhs => rw [← hs]
    ring
  refine good_of_nat (z := k) (by omega) (Nat.mul_pos hq (Nat.mul_pos (by omega) hw)) ?_ ?_
  · have h1 : (m + j) * k * ((m + 5) * w) + (m + j) * w ≤ s * D := by omega
    calc (k * (m + 5) + 1) * ((m + j) * ((m + 5) * w))
        = ((m + j) * k * ((m + 5) * w) + (m + j) * w) * (m + 5) := by ring
      _ ≤ (s * D) * (m + 5) := Nat.mul_le_mul_right _ h1
  · have h2 : r * ((m + 5) * w) + (m + 5) * w ≤ (m + j) * ((m + 5) * w) := by
      have := Nat.mul_le_mul_right ((m + 5) * w) (show r + 1 ≤ m + j by omega)
      rwa [add_one_mul] at this
    have h3 : (m + j) * w ≤ (m + 5) * w := Nat.mul_le_mul_right _ (by omega)
    have h4 : s * D + (m + j) * w ≤ (m + j) * k * ((m + 5) * w) + (m + j) * ((m + 5) * w) := by
      omega
    calc s * D * (m + 5) + (m + j) * ((m + 5) * w)
        = (s * D + (m + j) * w) * (m + 5) := by ring
      _ ≤ ((m + j) * k * ((m + 5) * w) + (m + j) * ((m + 5) * w)) * (m + 5) :=
          Nat.mul_le_mul_right _ h4
      _ = (k + 1) * (m + 5) * ((m + j) * ((m + 5) * w)) := by ring

/-- A failing margin at `+` forces `s ≡ -1` and a size inequality. -/
theorem fail_plus {m j s w : ℕ} (hm : 29 ≤ m) (hj : 1 ≤ j) (hj4 : j ≤ 4) (hw : 0 < w)
    (hT : 4 * s ≤ m * (m + 3)) (hwT : m * (m + 3) < 4 * w)
    (h : ¬ ((m + j) * s + (m + j) * w + (s % (m + j)) * ((m + 5) * w)
          ≤ (m + j) * ((m + 5) * w))) :
    (m + j) ∣ (s + 1) ∧ (5 - j) * w < (m + j) * s := by
  have hq : 0 < m + j := by omega
  have hr1 : s % (m + j) < m + j := Nat.mod_lt _ hq
  have hs := Nat.div_add_mod s (m + j)
  have hsw : s < w := by omega
  set r := s % (m + j) with hr
  push Not at h
  have key : r + 1 = m + j := by
    by_contra hne
    have hr2 : r + 2 ≤ m + j := by omega
    have h1 : r * ((m + 5) * w) + 2 * ((m + 5) * w) ≤ (m + j) * ((m + 5) * w) := by
      have := Nat.mul_le_mul_right ((m + 5) * w) hr2
      rwa [add_mul] at this
    have h2 : (m + j) * s ≤ (m + j) * w := Nat.mul_le_mul_left _ hsw.le
    have h3 : (m + j) * w ≤ (m + 5) * w := Nat.mul_le_mul_right _ (by omega)
    omega
  constructor
  · refine ⟨s / (m + j) + 1, ?_⟩
    calc s + 1 = (m + j) * (s / (m + j)) + (r + 1) := by omega
      _ = (m + j) * (s / (m + j) + 1) := by rw [key]; ring
  · have e : (m + j) * ((m + 5) * w) = r * ((m + 5) * w) + (m + 5) * w := by
      rw [← key]; ring
    have e2 : (m + 5) * w = (m + j) * w + (5 - j) * w := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- A failing margin at `-` forces `s ≡ +1` and the same size inequality. -/
theorem fail_minus {m j s w : ℕ} (hm : 29 ≤ m) (hj : 1 ≤ j) (hj4 : j ≤ 4) (hw : 0 < w)
    (hT : 4 * s ≤ m * (m + 3)) (hwT : m * (m + 3) < 4 * w) (hnd : ¬ (m + j) ∣ s)
    (h : ¬ ((m + j) * s + (m + j) * w ≤ (s % (m + j)) * ((m + 5) * w))) :
    (∃ c, s = (m + j) * c + 1) ∧ (5 - j) * w < (m + j) * s := by
  have hq : 0 < m + j := by omega
  have hr0 : 0 < s % (m + j) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hs := Nat.div_add_mod s (m + j)
  have hsw : s < w := by omega
  set r := s % (m + j) with hr
  push Not at h
  have key : r = 1 := by
    by_contra hne
    have hr2 : 2 ≤ r := by omega
    have h1 := Nat.mul_le_mul_right ((m + 5) * w) hr2
    have h2 : (m + j) * s ≤ (m + j) * w := Nat.mul_le_mul_left _ hsw.le
    have h3 : (m + j) * w ≤ (m + 5) * w := Nat.mul_le_mul_right _ (by omega)
    omega
  constructor
  · exact ⟨s / (m + j), by rw [← key]; exact hs.symm⟩
  · rw [key, one_mul] at h
    have e2 : (m + 5) * w = (m + j) * w + (5 - j) * w := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- A simple speed divisible by `m+a`, with `s ≡ ∓1 (mod m+j)`, is `m+a` with `a = j ± 1`. -/
theorem cover_unit {m j a s : ℕ} (hm : 29 ≤ m) (hj : 1 ≤ j) (hj4 : j ≤ 4) (ha : 1 ≤ a)
    (ha5 : a ≤ 5) (haj : a ≠ j) (hs : 0 < s) (hT : 4 * s ≤ m * (m + 3))
    (hda : (m + a) ∣ s) (ε c : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hc : (s : ℤ) + ε = ((m : ℤ) + j) * c) : s = m + a ∧ a ≤ j + 1 := by
  obtain ⟨x, hx⟩ := hda
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hx; omega
    · exact h
  have h4x : 4 * x < m + 3 := by
    by_contra h
    have h1 : (m + 3) * (m + 1) ≤ (4 * x) * (m + a) := Nat.mul_le_mul (by omega) (by omega)
    have e : (4 * x) * (m + a) = 4 * s := by rw [hx]; ring
    have e2 : (m + 3) * (m + 1) = m * (m + 3) + (m + 3) := by ring
    omega
  have hZ : ((m : ℤ) + j) * (c - x) = (x : ℤ) * ((a : ℤ) - j) + ε := by
    have h2 : (s : ℤ) = ((m : ℤ) + a) * x := by exact_mod_cast hx
    linear_combination -hc + h2
  have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx0
  have hx4 : (4 : ℤ) * x ≤ m + 2 := by exact_mod_cast (by omega : 4 * x ≤ m + 2)
  have hmZ : (29 : ℤ) ≤ m := by exact_mod_cast hm
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have haZ5 : (a : ℤ) ≤ 5 := by exact_mod_cast ha5
  have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hjZ4 : (j : ℤ) ≤ 4 := by exact_mod_cast hj4
  have hd : (a : ℤ) - j = -3 ∨ (a : ℤ) - j = -2 ∨ (a : ℤ) - j = -1 ∨ (a : ℤ) - j = 1 ∨
      (a : ℤ) - j = 2 ∨ (a : ℤ) - j = 3 ∨ (a : ℤ) - j = 4 := by omega
  have hylo : -(m : ℤ) ≤ (x : ℤ) * ((a : ℤ) - j) + ε := by
    rcases hd with h | h | h | h | h | h | h <;> rw [h] <;> omega
  have hyhi : (x : ℤ) * ((a : ℤ) - j) + ε < (m : ℤ) + 4 := by
    rcases hd with h | h | h | h | h | h | h <;> rw [h] <;> omega
  have hd0 : 0 ≤ c - x := by
    by_contra h
    have : ((m : ℤ) + j) * (c - x) ≤ ((m : ℤ) + j) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    omega
  have hd1 : c - x ≤ 1 := by
    by_contra h
    have : ((m : ℤ) + j) * 2 ≤ ((m : ℤ) + j) * (c - x) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    omega
  rcases (show c - (x : ℤ) = 0 ∨ c - (x : ℤ) = 1 by omega) with h | h
  · rw [h, mul_zero] at hZ
    have hx' : x = 1 ∧ a ≤ j + 1 := by
      rcases hd with g | g | g | g | g | g | g <;> rw [g] at hZ <;> omega
    obtain ⟨x1, hle⟩ := hx'
    rw [x1, mul_one] at hx
    exact ⟨hx, hle⟩
  · exfalso
    rw [h, mul_one] at hZ
    rcases hd with g | g | g | g | g | g | g
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · rw [g] at hZ; omega
    · -- `j = 1`, `a = 5`, `4x ∈ {m, m+2}`: too large for a simple speed
      rw [g] at hZ
      have hj1 : j = 1 := by omega
      have ha' : a = 5 := by omega
      have hxm : m ≤ 4 * x := by omega
      have h1 : m * (m + 5) ≤ (4 * x) * (m + 5) := Nat.mul_le_mul_right _ hxm
      have e : (4 * x) * (m + 5) = 4 * s := by rw [hx, ha']; ring
      have h2 : m * (m + 3) < m * (m + 5) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega

/-- Four uncovered pivots: no simple speed is large enough to spoil. -/
theorem no_spoil3 {m j k l s w : ℕ} (hj : 1 ≤ j) (hj2 : j ≤ 2) (hjk : j < k) (hkl : k < l)
    (hl : l ≤ 4) (hw : 0 < w) (hT : 4 * s ≤ m * (m + 3))
    (dj : (m + j) ∣ w) (dk : (m + k) ∣ w) (dl : (m + l) ∣ w)
    (hf : (5 - j) * w < (m + j) * s) : False := by
  have h := triple_lcm (a := m + j) (b := m + k) (c := m + l) (by omega) (by omega) (by omega)
    hw dj dk dl
  have e1 : m + k - (m + j) = k - j := by omega
  have e2 : m + l - (m + j) = l - j := by omega
  have e3 : m + l - (m + k) = l - k := by omega
  rw [e1, e2, e3] at h
  have hG : (k - j) * ((l - j) * (l - k)) ≤ 6 := by
    have h1 : j = 1 ∨ j = 2 := by omega
    have h2 : l = 3 ∨ l = 4 := by omega
    have h3 : k = 2 ∨ k = 3 := by omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega
  have h8 : (m + j) * (m + k) * (m + l) ≤ 6 * w := le_trans h (Nat.mul_le_mul_right _ hG)
  have h3w : 3 * w ≤ (5 - j) * w := Nat.mul_le_mul_right _ (by omega)
  have h6 : 4 * ((m + j) * s) ≤ (m + j) * (m * (m + 3)) := by
    calc 4 * ((m + j) * s) = (m + j) * (4 * s) := by ring
      _ ≤ (m + j) * (m * (m + 3)) := Nat.mul_le_mul_left _ hT
  have h9 : m * (m + 3) ≤ 2 * ((m + k) * (m + l)) := by
    have : (m + 2) * (m + 3) ≤ (m + k) * (m + l) := Nat.mul_le_mul (by omega) (by omega)
    have : m * (m + 3) ≤ (m + 2) * (m + 3) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h10 : (m + j) * (m * (m + 3)) ≤ (m + j) * (2 * ((m + k) * (m + l))) :=
    Nat.mul_le_mul_left _ h9
  have e : (m + j) * (2 * ((m + k) * (m + l))) = 2 * ((m + j) * (m + k) * (m + l)) := by ring
  omega

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Combinatorial skeleton for three simple speeds: `c i` is the pivot (index `0..4`) covered
by the `i`-th simple speed, if any. -/
theorem skel3 : ∀ c1 c2 c3 : Option (Fin 5), ∃ j k : Fin 5, j < k ∧
    (c1 ≠ some j ∧ c2 ≠ some j ∧ c3 ≠ some j) ∧
    (c1 ≠ some k ∧ c2 ≠ some k ∧ c3 ≠ some k) ∧
    ((∃ l : Fin 5, k < l ∧ l.val ≤ 3 ∧ j.val ≤ 1 ∧
        c1 ≠ some l ∧ c2 ≠ some l ∧ c3 ≠ some l) ∨
      (c1.isSome ∧ c2.isSome) ∨ (c1.isSome ∧ c3.isSome) ∨ (c2.isSome ∧ c3.isSome)) := by
  decide +kernel

/-- Four simple speeds miss one of the five pivots. -/
theorem skel4 : ∀ c1 c2 c3 c4 : Option (Fin 5), ∃ i : Fin 5,
    c1 ≠ some i ∧ c2 ≠ some i ∧ c3 ≠ some i ∧ c4 ≠ some i := by
  decide +kernel

/-- The pivot covered by a simple speed. -/
theorem cover_data (m s : ℕ) (hs : 0 < s) (hT : 4 * s ≤ m * (m + 3)) :
    ∃ c : Option (Fin 5),
      (∀ i : Fin 5, c ≠ some i → ¬ (m + (i.val + 1)) ∣ s) ∧
      (c.isSome → ∃ a : Fin 5, c = some a ∧ (m + (a.val + 1)) ∣ s) := by
  by_cases h : ∃ a : Fin 5, (m + (a.val + 1)) ∣ s
  · obtain ⟨a, ha⟩ := h
    refine ⟨some a, fun i hi hd => hi ?_, fun _ => ⟨a, rfl, ha⟩⟩
    have h1 := a.isLt
    have h2 := i.isLt
    rcases lt_trichotomy i.val a.val with g | g | g
    · exact (simple_one hs hT (i := i.val + 1) (j := a.val + 1) (by omega) (by omega)
        (by omega) hd ha).elim
    · rw [Fin.ext g]
    · exact (simple_one hs hT (i := a.val + 1) (j := i.val + 1) (by omega) (by omega)
        (by omega) ha hd).elim
  · exact ⟨none, fun i _ hd => h ⟨i, hd⟩, fun g => by simp at g⟩

/-- **At most one big speed**: three simple speeds and one big speed. -/
theorem one_big {m s1 s2 s3 w : ℕ} (hm : 29 ≤ m) (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3)
    (T1 : 4 * s1 ≤ m * (m + 3)) (T2 : 4 * s2 ≤ m * (m + 3)) (T3 : 4 * s3 ≤ m * (m + 3))
    (hwT : m * (m + 3) < 4 * w) : Wit4 m [s1, s2, s3, w] := by
  have hw : 0 < w := by omega
  have mk : ∀ t : ℝ, InI4 m t → Good (m + 5) ((s1 : ℝ) * t) → Good (m + 5) ((s2 : ℝ) * t) →
      Good (m + 5) ((s3 : ℝ) * t) → Good (m + 5) ((w : ℝ) * t) → Wit4 m [s1, s2, s3, w] := by
    intro t hI a b c d
    refine ⟨t, hI, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  by_cases hp : ∃ i : Fin 5, ¬ (m + (i.val + 1)) ∣ s1 ∧ ¬ (m + (i.val + 1)) ∣ s2 ∧
      ¬ (m + (i.val + 1)) ∣ s3 ∧ ¬ (m + (i.val + 1)) ∣ w
  · obtain ⟨i, a, b, c, d⟩ := hp
    have hi := i.isLt
    exact mk _ (pivot4_mem (j := i.val + 1) (by omega) (by omega) (by omega))
      (pivot4_good (by omega) (by omega) a) (pivot4_good (by omega) (by omega) b)
      (pivot4_good (by omega) (by omega) c) (pivot4_good (by omega) (by omega) d)
  obtain ⟨c1, n1, y1⟩ := cover_data m s1 h1 T1
  obtain ⟨c2, n2, y2⟩ := cover_data m s2 h2 T2
  obtain ⟨c3, n3, y3⟩ := cover_data m s3 h3 T3
  have hU : ∀ i : Fin 5, c1 ≠ some i → c2 ≠ some i → c3 ≠ some i → (m + (i.val + 1)) ∣ w := by
    intro i a b c
    by_contra d
    exact hp ⟨i, n1 i a, n2 i b, n3 i c, d⟩
  obtain ⟨j, k, hjk, ⟨j1, j2, j3⟩, ⟨k1, k2, k3⟩, hrest⟩ := skel3 c1 c2 c3
  have hjk' : j.val < k.val := hjk
  have hk5 := k.isLt
  have dj := hU j j1 j2 j3
  have dk := hU k k1 k2 k3
  set J := j.val + 1 with hJ
  have hJ1 : 1 ≤ J := by omega
  have hJ4 : J ≤ 4 := by omega
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hJr4 : (J : ℝ) ≤ 4 := by exact_mod_cast hJ4
  have hwR : (m : ℝ) * ((m : ℝ) + 3) ≤ 4 * w := by exact_mod_cast hwT.le
  have hwm : (m : ℝ) + 5 ≤ w := by
    have : (m + 5) ≤ w := by
      have h : 4 * (m + 5) ≤ m * (m + 3) := by
        have : 29 * (m + 3) ≤ m * (m + 3) := Nat.mul_le_mul_right _ hm
        omega
      omega
    exact_mod_cast this
  set ρ : ℝ := 1 / (((m : ℝ) + 5) * w) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- both displaced pivots lie in the window
  have memP : InI4 m (1 / ((m : ℝ) + J) + ρ) := by
    constructor
    · have h := (pivot4_mem (m := m) (j := J) (by omega) hJ1 (by omega)).1
      linarith
    · have h4 : 1 / ((m : ℝ) + J) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h5 : ρ ≤ 4 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 1))) := by
        rw [hρ, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m : ℝ) * ((m : ℝ) + 1) ≤ 4 * w := by linarith
        have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ (m:ℝ)+5 by positivity)
        linear_combination this
      have e : ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5))
          = 1 / ((m : ℝ) + 1) + 4 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 1))) := by
        field_simp; ring
      rw [e]; linarith
  have memM : InI4 m (1 / ((m : ℝ) + J) - ρ) := by
    constructor
    · have h4 : 1 / ((m : ℝ) + 4) ≤ 1 / ((m : ℝ) + J) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h5 : ρ ≤ 1 / (((m : ℝ) + 5) * ((m : ℝ) + 4)) := by
        rw [hρ]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have e : 1 / ((m : ℝ) + 4)
          = 1 / ((m : ℝ) + 5) + 1 / (((m : ℝ) + 5) * ((m : ℝ) + 4)) := by
        field_simp; ring
      linarith
    · have h := (pivot4_mem (m := m) (j := J) (by omega) hJ1 (by omega)).2
      linarith
  -- the big speed is good at both
  have gw : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → Good (m + 5) ((w : ℝ) * (1 / ((m : ℝ) + J) + σ * ρ)) := by
    intro σ hσ
    obtain ⟨q, hq⟩ := dj
    have e : (w : ℝ) * (1 / ((m : ℝ) + J) + σ * ρ) = (q : ℝ) + σ * (1 / ((m : ℝ) + 5)) := by
      have hqr : (w : ℝ) = ((m : ℝ) + J) * q := by exact_mod_cast hq
      have h0 : (0 : ℝ) < (m : ℝ) + J := by positivity
      have hq0 : (0 : ℝ) < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; omega
        · exact_mod_cast h
      rw [hρ, hqr]; field_simp
    rw [e]
    have h5 : 1 / ((m : ℝ) + 5) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rcases hσ with rfl | rfl
    · refine ⟨(q : ℤ), ?_, ?_⟩
      · rw [cast5, Int.cast_natCast, one_mul]
      · rw [cast5, Int.cast_natCast, one_mul]; linarith
    · refine ⟨(q : ℤ) - 1, ?_, ?_⟩
      · rw [cast5]; push_cast; linarith
      · rw [cast5]; push_cast; linarith
  have gwP : Good (m + 5) ((w : ℝ) * (1 / ((m : ℝ) + J) + ρ)) := by
    have := gw 1 (Or.inl rfl); rwa [one_mul] at this
  have gwM : Good (m + 5) ((w : ℝ) * (1 / ((m : ℝ) + J) - ρ)) := by
    have := gw (-1) (Or.inr rfl); rwa [neg_one_mul, ← sub_eq_add_neg] at this
  -- a covering simple speed never spoils
  have nocover : ∀ s : ℕ, 0 < s → 4 * s ≤ m * (m + 3) → (a : Fin 5) → a ≠ j → a ≠ k →
      (m + (a.val + 1)) ∣ s → (5 - J) * w < (m + J) * s → ∀ ε c : ℤ, (ε = 1 ∨ ε = -1) →
      (s : ℤ) + ε = ((m : ℤ) + J) * c → False := by
    intro s hs hT a haj hak hda hf ε c hε hc
    have ha5 := a.isLt
    have haj' : a.val ≠ j.val := fun h => haj (Fin.ext h)
    have hak' : a.val ≠ k.val := fun h => hak (Fin.ext h)
    obtain ⟨hs', hle⟩ := cover_unit (a := a.val + 1) hm hJ1 hJ4 (by omega) (by omega)
      (by omega) hs hT hda ε c hε hc
    have h := pair_lcm (a := m + J) (b := m + (k.val + 1)) (by omega) hw dj dk
    have e1 : m + (k.val + 1) - (m + J) = k.val + 1 - J := by omega
    rw [e1] at h
    have h2 : (k.val + 1 - J) * w ≤ (5 - J) * w := Nat.mul_le_mul_right _ (by omega)
    have h4 : m + (k.val + 1) < s :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_trans h h2) hf)
    omega
  -- goodness of a simple speed at `+` and `-`
  have gP : ∀ s : ℕ, ¬ (m + J) ∣ s → 4 * s ≤ m * (m + 3) →
      (¬ ((m + J) ∣ (s + 1) ∧ (5 - J) * w < (m + J) * s)) →
      Good (m + 5) ((s : ℝ) * (1 / ((m : ℝ) + J) + ρ)) := by
    intro s hnd hT hno
    refine margin_plus hJ1 (by omega) hw hnd ?_
    by_contra hc
    exact hno (fail_plus hm hJ1 hJ4 hw hT hwT hc)
  have gM : ∀ s : ℕ, ¬ (m + J) ∣ s → 4 * s ≤ m * (m + 3) →
      (¬ ((∃ c, s = (m + J) * c + 1) ∧ (5 - J) * w < (m + J) * s)) →
      Good (m + 5) ((s : ℝ) * (1 / ((m : ℝ) + J) - ρ)) := by
    intro s hnd hT hno
    refine margin_minus hJ1 (by omega) hw hnd ?_
    by_contra hc
    exact hno (fail_minus hm hJ1 hJ4 hw hT hwT hnd hc)
  have covP : ∀ s : ℕ, 0 < s → 4 * s ≤ m * (m + 3) → (a : Fin 5) → a ≠ j → a ≠ k →
      (m + (a.val + 1)) ∣ s → ¬ ((m + J) ∣ (s + 1) ∧ (5 - J) * w < (m + J) * s) := by
    rintro s hs hT a haj hak hda ⟨⟨c, hc⟩, hf⟩
    exact nocover s hs hT a haj hak hda hf 1 c (Or.inl rfl) (by exact_mod_cast hc)
  have covM : ∀ s : ℕ, 0 < s → 4 * s ≤ m * (m + 3) → (a : Fin 5) → a ≠ j → a ≠ k →
      (m + (a.val + 1)) ∣ s → ¬ ((∃ c, s = (m + J) * c + 1) ∧ (5 - J) * w < (m + J) * s) := by
    rintro s hs hT a haj hak hda ⟨⟨c, hc⟩, hf⟩
    refine nocover s hs hT a haj hak hda hf (-1) c (Or.inr rfl) ?_
    have : (s : ℤ) = ((m : ℤ) + J) * c + 1 := by exact_mod_cast hc
    omega
  -- not both signs
  have notboth : ∀ s : ℕ, (m + J) ∣ (s + 1) → (∃ c, s = (m + J) * c + 1) → False := by
    rintro s hp ⟨c, hc⟩
    have h2 : (m + J) ∣ (m + J) * c + 2 := by
      have : s + 1 = (m + J) * c + 2 := by omega
      rwa [this] at hp
    have h3 : (m + J) ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).1 h2
    have := Nat.le_of_dvd (by omega) h3
    omega
  have nd1 := n1 j j1
  have nd2 := n2 j j2
  have nd3 := n3 j j3
  rcases hrest with ⟨l, hkl, hl3, hj1, l1, l2, l3⟩ | htwo
  · have dl := hU l l1 l2 l3
    have hkl' : k.val < l.val := hkl
    have nosp : ∀ s : ℕ, 4 * s ≤ m * (m + 3) → ¬ ((5 - J) * w < (m + J) * s) := by
      intro s hT hf
      exact no_spoil3 (k := k.val + 1) (l := l.val + 1) hJ1 (by omega) (by omega) (by omega)
        (by omega) hw hT dj dk dl hf
    exact mk _ memP (gP s1 nd1 T1 (fun h => nosp s1 T1 h.2)) (gP s2 nd2 T2 (fun h => nosp s2 T2 h.2))
      (gP s3 nd3 T3 (fun h => nosp s3 T3 h.2)) gwP
  · -- two covering speeds; the third one spoils at most one side
    have two : ∀ s s' s'' : ℕ, 0 < s → 0 < s' → 4 * s ≤ m * (m + 3) → 4 * s' ≤ m * (m + 3) →
        4 * s'' ≤ m * (m + 3) → ¬ (m + J) ∣ s → ¬ (m + J) ∣ s' → ¬ (m + J) ∣ s'' →
        (∃ a : Fin 5, a ≠ j ∧ a ≠ k ∧ (m + (a.val + 1)) ∣ s) →
        (∃ a : Fin 5, a ≠ j ∧ a ≠ k ∧ (m + (a.val + 1)) ∣ s') →
        ∃ t, InI4 m t ∧ Good (m + 5) ((s : ℝ) * t) ∧ Good (m + 5) ((s' : ℝ) * t) ∧
          Good (m + 5) ((s'' : ℝ) * t) ∧ Good (m + 5) ((w : ℝ) * t) := by
      rintro s s' s'' hs hs' T T' T'' nd nd' nd'' ⟨a, aj, ak, da⟩ ⟨a', aj', ak', da'⟩
      by_cases hbad : (m + J) ∣ (s'' + 1) ∧ (5 - J) * w < (m + J) * s''
      · exact ⟨_, memM, gM s nd T (covM s hs T a aj ak da),
          gM s' nd' T' (covM s' hs' T' a' aj' ak' da'),
          gM s'' nd'' T'' (fun h => notboth s'' hbad.1 h.1), gwM⟩
      · exact ⟨_, memP, gP s nd T (covP s hs T a aj ak da),
          gP s' nd' T' (covP s' hs' T' a' aj' ak' da'), gP s'' nd'' T'' hbad, gwP⟩
    have get : ∀ (c : Option (Fin 5)) (s : ℕ),
        (c.isSome → ∃ a : Fin 5, c = some a ∧ (m + (a.val + 1)) ∣ s) → c.isSome →
        c ≠ some j → c ≠ some k → ∃ a : Fin 5, a ≠ j ∧ a ≠ k ∧ (m + (a.val + 1)) ∣ s := by
      intro c s y h cj ck
      obtain ⟨a, ha, hd⟩ := y h
      exact ⟨a, fun e => cj (e ▸ ha), fun e => ck (e ▸ ha), hd⟩
    rcases htwo with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨t, hI, g, g', g'', gw'⟩ := two s1 s2 s3 h1 h2 T1 T2 T3 nd1 nd2 nd3
        (get c1 s1 y1 a j1 k1) (get c2 s2 y2 b j2 k2)
      exact mk t hI g g' g'' gw'
    · obtain ⟨t, hI, g, g', g'', gw'⟩ := two s1 s3 s2 h1 h3 T1 T3 T2 nd1 nd3 nd2
        (get c1 s1 y1 a j1 k1) (get c3 s3 y3 b j3 k3)
      exact mk t hI g g'' g' gw'
    · obtain ⟨t, hI, g, g', g'', gw'⟩ := two s2 s3 s1 h2 h3 T2 T3 T1 nd2 nd3 nd1
        (get c2 s2 y2 a j2 k2) (get c3 s3 y3 b j3 k3)
      exact mk t hI g'' g g' gw'

/-! ### Measure -/

/-- Lemma 5 bound for a big speed. -/
theorem Bnd_big4 {m w : ℕ} (hm : 0 < m) (hw : m * (m + 3) < 4 * w) (l : ℝ) :
    Bnd (m + 5) l w ≤ 2 * l / ((m : ℝ) + 5)
      + 8 * ((m : ℝ) + 7) / (((m : ℝ) + 5) ^ 2 * (m * ((m : ℝ) + 3))) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hwr : (m : ℝ) * ((m : ℝ) + 3) ≤ 4 * w := by exact_mod_cast hw.le
  unfold Bnd
  rw [cast5]
  have h1 : (0 : ℝ) < m * ((m : ℝ) + 3) := by positivity
  have e : 2 * ((m : ℝ) + 5 + 2) / (((m : ℝ) + 5) ^ 2 * w)
      = 8 * ((m : ℝ) + 7) / (((m : ℝ) + 5) ^ 2 * (4 * w)) := by
    have : (0 : ℝ) < w := by linarith
    field_simp; ring
  rw [e]
  have := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 8 * ((m : ℝ) + 7) by positivity)
    (show (0:ℝ) < ((m : ℝ) + 5) ^ 2 * (m * ((m : ℝ) + 3)) by positivity)
    (mul_le_mul_of_nonneg_left hwr (sq_nonneg ((m : ℝ) + 5)))
  linarith

/-- The same on the whole window (length `4/(mN)`): at most `16/(N m (m+3))`. -/
theorem Bnd_window {m w : ℕ} (hm : 0 < m) (hw : m * (m + 3) < 4 * w) :
    Bnd (m + 5) (4 / ((m : ℝ) * ((m : ℝ) + 5))) w
      ≤ 16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans (Bnd_big4 hm hw _) (le_of_eq ?_)
  field_simp; ring

/-- If the window is covered by a set of measure `≤ d` and the bad sets of the speeds `ws`,
then its length is at most `d` plus the sum of the bounds. -/
theorem window_le {m : ℕ} (E : Set ℝ) (d : ℝ) (hd : 0 ≤ d) (hE : volume E ≤ ENNReal.ofReal d)
    (ws : List ℕ) (hpos : ∀ w ∈ ws, 0 < w) (L : ℝ) (hL : 0 ≤ L)
    (hcov : ∀ t ∈ Icc (1 / ((m : ℝ) + 5)) (1 / ((m : ℝ) + 5) + L),
      t ∈ E ∨ ∃ w ∈ ws, ¬ Good (m + 5) ((w : ℝ) * t)) :
    L ≤ d + (ws.map (Bnd (m + 5) L)).sum := by
  obtain ⟨S, c, c0, c1, _, cv, cm⟩ :=
    union_bad (N := m + 5) (by omega) (1 / ((m : ℝ) + 5)) L hL ws hpos
  have hsub : Icc (1 / ((m : ℝ) + 5)) (1 / ((m : ℝ) + 5) + L) ⊆ E ∪ S := fun t ht => by
    rcases hcov t ht with h | h
    · exact Or.inl h
    · exact Or.inr (cm t ht h)
  have h := le_trans (measure_mono (μ := volume) hsub)
    (le_trans (measure_union_le _ _) (add_le_add hE cv))
  rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_add hd c0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hd c0)] at h
  linarith

theorem window_end {m : ℕ} (hm : 0 < m) :
    1 / ((m : ℝ) + 5) + 4 / ((m : ℝ) * ((m : ℝ) + 5))
      = ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp

/-- **Four big speeds.** -/
theorem four_big {m a b c d : ℕ} (hm : 29 ≤ m) (ha : m * (m + 3) < 4 * a)
    (hb : m * (m + 3) < 4 * b) (hc : m * (m + 3) < 4 * c) (hd : m * (m + 3) < 4 * d) :
    Wit4 m [a, b, c, d] := by
  by_contra hno
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hpos : ∀ w ∈ [a, b, c, d], 0 < w := by
    intro w hw
    have : ∀ x, m * (m + 3) < 4 * x → 0 < x := fun x hx => by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [this _ ha, this _ hb, this _ hc, this _ hd]
  have h := window_le (m := m) ∅ 0 le_rfl (by simp) [a, b, c, d] hpos
    (4 / ((m : ℝ) * ((m : ℝ) + 5))) (by positivity) (by
      intro t ht
      rw [window_end hm0'] at ht
      refine Or.inr ?_
      by_contra hc'
      push Not at hc'
      exact hno ⟨t, ⟨ht.1, ht.2⟩, hc'⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add] at h
  have Ba := Bnd_window hm0' ha
  have Bb := Bnd_window hm0' hb
  have Bc := Bnd_window hm0' hc
  have Bd := Bnd_window hm0' hd
  have key : 4 * (16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))))
      < 4 / ((m : ℝ) * ((m : ℝ) + 5)) := by
    have e : 4 / ((m : ℝ) * ((m : ℝ) + 5))
        - 4 * (16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))))
        = 4 * ((m : ℝ) - 13) / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))) := by
      field_simp; ring
    have : 0 < 4 * ((m : ℝ) - 13) / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))) :=
      div_pos (by linarith) (by positivity)
    linarith
  linarith

/-- The bad zone of a simple speed, as a set of measure `2/(N s)`. -/
theorem zone_set {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (hT : 4 * s ≤ m * (m + 3)) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (2 / (((m : ℝ) + 5) * s)) ∧
      ∀ t, InI4 m t → ¬ Good (m + 5) ((s : ℝ) * t) → t ∈ E := by
  obtain ⟨z, hz⟩ := zone4 hm hT
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨Ioo (((z : ℝ) - 1 / ((m : ℝ) + 5)) / s) (((z : ℝ) + 1 / ((m : ℝ) + 5)) / s), ?_, ?_⟩
  · rw [Real.volume_Ioo]
    apply le_of_eq
    congr 1
    have : (0 : ℝ) < (m : ℝ) + 5 := by positivity
    field_simp; ring
  · intro t hI hb
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hsr, mul_comm]
      by_contra h
      exact hb (hz t hI (Or.inl (not_lt.1 h)))
    · rw [lt_div_iff₀ hsr, mul_comm]
      by_contra h
      exact hb (hz t hI (Or.inr (not_lt.1 h)))

/-- **Three big speeds.** -/
theorem three_big {m s a b c : ℕ} (hm : 29 ≤ m) (hs : m + 1 ≤ s) (hsT : 4 * s ≤ m * (m + 3))
    (ha : m * (m + 3) < 4 * a) (hb : m * (m + 3) < 4 * b) (hc : m * (m + 3) < 4 * c) :
    Wit4 m [s, a, b, c] := by
  by_contra hno
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hsr : (m : ℝ) + 1 ≤ s := by exact_mod_cast hs
  obtain ⟨E, hEv, hE⟩ := zone_set hm0' (by omega : 0 < s) hsT
  have hpos : ∀ w ∈ [a, b, c], 0 < w := by
    intro w hw
    have : ∀ x, m * (m + 3) < 4 * x → 0 < x := fun x hx => by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [this _ ha, this _ hb, this _ hc]
  have hs0 : (0 : ℝ) < s := by linarith
  have h := window_le (m := m) E (2 / (((m : ℝ) + 5) * s)) (by positivity) hEv [a, b, c] hpos
    (4 / ((m : ℝ) * ((m : ℝ) + 5))) (by positivity) (by
      intro t ht
      rw [window_end hm0'] at ht
      have hI : InI4 m t := ⟨ht.1, ht.2⟩
      by_cases hg : Good (m + 5) ((s : ℝ) * t)
      · refine Or.inr ?_
        by_contra hc'
        push Not at hc'
        refine hno ⟨t, hI, fun w hw => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hg
        · exact hc' w hw
      · exact Or.inl (hE t hI hg))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have Ba := Bnd_window hm0' ha
  have Bb := Bnd_window hm0' hb
  have Bc := Bnd_window hm0' hc
  have hd : 2 / (((m : ℝ) + 5) * s) ≤ 2 / (((m : ℝ) + 5) * ((m : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hsr (by positivity))
  have key : 2 / (((m : ℝ) + 5) * ((m : ℝ) + 1))
      + 3 * (16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))))
      < 4 / ((m : ℝ) * ((m : ℝ) + 5)) := by
    have e : 4 / ((m : ℝ) * ((m : ℝ) + 5))
        - (2 / (((m : ℝ) + 5) * ((m : ℝ) + 1))
          + 3 * (16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3)))))
        = (2 * (((m : ℝ) + 2) * ((m : ℝ) + 3)) - 48 * ((m : ℝ) + 1))
          / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3)) * ((m : ℝ) + 1)) := by
      field_simp; ring
    have : 0 < (2 * (((m : ℝ) + 2) * ((m : ℝ) + 3)) - 48 * ((m : ℝ) + 1))
          / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3)) * ((m : ℝ) + 1)) := by
      refine div_pos ?_ (by positivity)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ) - 29 by linarith) hm0.le]
    linarith
  linarith

/-- Two big speeds against two bad sets of total measure `< (3/m)·(2/N)`. -/
theorem two_big_measure {m a b : ℕ} (hm : 29 ≤ m) (ha : m * (m + 3) < 4 * a)
    (hb : m * (m + 3) < 4 * b) (E : Set ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hEv : volume E ≤ ENNReal.ofReal d) (hdlt : d < 3 / ((m : ℝ) * ((m : ℝ) + 5)))
    (hcov : ∀ t, InI4 m t → Good (m + 5) ((a : ℝ) * t) → Good (m + 5) ((b : ℝ) * t) → t ∈ E) :
    False := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hpos : ∀ w ∈ [a, b], 0 < w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  have h := window_le (m := m) E d hd hEv [a, b] hpos
    (4 / ((m : ℝ) * ((m : ℝ) + 5))) (by positivity) (by
      intro t ht
      rw [window_end hm0'] at ht
      by_cases hg : Good (m + 5) ((a : ℝ) * t) ∧ Good (m + 5) ((b : ℝ) * t)
      · exact Or.inl (hcov t ⟨ht.1, ht.2⟩ hg.1 hg.2)
      · refine Or.inr ?_
        by_contra hc'
        push Not at hc'
        exact hg ⟨hc' a (by simp), hc' b (by simp)⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have Ba := Bnd_window hm0' ha
  have Bb := Bnd_window hm0' hb
  have key : 2 * (16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))))
      ≤ 1 / ((m : ℝ) * ((m : ℝ) + 5)) := by
    have e : 1 / ((m : ℝ) * ((m : ℝ) + 5))
        - 2 * (16 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))))
        = ((m : ℝ) - 29) / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))) := by
      field_simp; ring
    have : 0 ≤ ((m : ℝ) - 29) / (((m : ℝ) + 5) * (m * ((m : ℝ) + 3))) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have e4 : 4 / ((m : ℝ) * ((m : ℝ) + 5))
      = 3 / ((m : ℝ) * ((m : ℝ) + 5)) + 1 / ((m : ℝ) * ((m : ℝ) + 5)) := by ring
  have h0 : 0 < 1 / ((m : ℝ) * ((m : ℝ) + 5)) := by positivity
  linarith

/-- A speed in `[m+6, 2m]` is good on the whole window. -/
theorem harmless {m s : ℕ} (hm : 0 < m) (h1 : m + 6 ≤ s) (h2 : s ≤ 2 * m) {t : ℝ}
    (hI : InI4 m t) : Good (m + 5) ((s : ℝ) * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1r : (m : ℝ) + 6 ≤ s := by exact_mod_cast h1
  have h2r : (s : ℝ) ≤ 2 * m := by exact_mod_cast h2
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht0 : 0 ≤ t := le_trans (by positivity) hI.1
  refine ⟨1, ?_, ?_⟩
  · rw [cast5]
    have h3 : (s : ℝ) * (1 / ((m : ℝ) + 5)) ≤ s * t := mul_le_mul_of_nonneg_left hI.1 hs0
    have h4 : ((m : ℝ) + 6) * (1 / ((m : ℝ) + 5)) ≤ s * (1 / ((m : ℝ) + 5)) :=
      mul_le_mul_of_nonneg_right h1r (by positivity)
    have h5 : ((m : ℝ) + 6) * (1 / ((m : ℝ) + 5)) = ((1 : ℤ) : ℝ) + 1 / ((m : ℝ) + 5) := by
      push_cast; field_simp; ring
    linarith
  · rw [cast5]
    have h3 : (s : ℝ) * t ≤ (2 * m) * (((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5))) :=
      mul_le_mul h2r hI.2 ht0 (by positivity)
    have h4 : (2 * (m : ℝ)) * (((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5)))
        = 2 - 2 / ((m : ℝ) + 5) := by field_simp; ring
    have h5 : ((1 : ℤ) : ℝ) + 1 - 1 / ((m : ℝ) + 5)
        = 2 - 2 / ((m : ℝ) + 5) + 1 / ((m : ℝ) + 5) := by push_cast; ring
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 5) := by positivity
    linarith

/-- **Two big speeds, one simple speed beyond `m+5`**: measure. -/
theorem two_big_far {m s1 s2 a b : ℕ} (hm : 29 ≤ m) (h1 : m + 6 ≤ s1) (h2 : m + 1 ≤ s2)
    (T1 : 4 * s1 ≤ m * (m + 3)) (T2 : 4 * s2 ≤ m * (m + 3))
    (ha : m * (m + 3) < 4 * a) (hb : m * (m + 3) < 4 * b) : Wit4 m [s1, s2, a, b] := by
  by_contra hno
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hs2r : (m : ℝ) + 1 ≤ s2 := by exact_mod_cast h2
  have hs20 : (0 : ℝ) < s2 := by linarith
  obtain ⟨E2, v2, c2⟩ := zone_set hm0' (by omega : 0 < s2) T2
  have d2 : 2 / (((m : ℝ) + 5) * s2) ≤ 2 / (((m : ℝ) + 5) * ((m : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hs2r (by positivity))
  have d2' : 2 / (((m : ℝ) + 5) * ((m : ℝ) + 1)) < 2 / ((m : ℝ) * ((m : ℝ) + 5)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have e6 : 3 / ((m : ℝ) * ((m : ℝ) + 5))
      = 2 / ((m : ℝ) * ((m : ℝ) + 5)) + 1 / ((m : ℝ) * ((m : ℝ) + 5)) := by ring
  have h10 : (0 : ℝ) < 1 / ((m : ℝ) * ((m : ℝ) + 5)) := by positivity
  have h20 : (0 : ℝ) < 2 / ((m : ℝ) * ((m : ℝ) + 5)) := by positivity
  have all : ∀ t, InI4 m t → Good (m + 5) ((s1 : ℝ) * t) → Good (m + 5) ((s2 : ℝ) * t) →
      Good (m + 5) ((a : ℝ) * t) → Good (m + 5) ((b : ℝ) * t) → False := by
    intro t hI g1 g2 g3 g4
    refine hno ⟨t, hI, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  rcases le_or_gt s1 (2 * m) with h | h
  · refine two_big_measure hm ha hb E2 (2 / (((m : ℝ) + 5) * s2)) (by positivity) v2
      (by linarith) (fun t hI g3 g4 => c2 t hI (fun g2 => ?_))
    exact all t hI (harmless hm0' h1 h hI) g2 g3 g4
  · obtain ⟨E1, v1, c1⟩ := zone_set hm0' (by omega : 0 < s1) T1
    have hs1r : 2 * (m : ℝ) + 1 ≤ s1 := by exact_mod_cast h
    have hs10 : (0 : ℝ) < s1 := by linarith
    have d1 : 2 / (((m : ℝ) + 5) * s1) ≤ 1 / ((m : ℝ) * ((m : ℝ) + 5)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left (show 2 * (m : ℝ) ≤ s1 by linarith)
        (show (0:ℝ) ≤ (m:ℝ) + 5 by positivity)
      linear_combination this
    have e2 : 1 / ((m : ℝ) * ((m : ℝ) + 5)) = (2 / ((m : ℝ) * ((m : ℝ) + 5))) / 2 := by ring
    refine two_big_measure hm ha hb (E1 ∪ E2)
      (2 / (((m : ℝ) + 5) * s1) + 2 / (((m : ℝ) + 5) * s2)) (by positivity) ?_
      (by linarith) (fun t hI g3 g4 => ?_)
    · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_trans (measure_union_le _ _) (add_le_add v1 v2)
    · by_cases g1 : Good (m + 5) ((s1 : ℝ) * t)
      · exact Or.inr (c2 t hI (fun g2 => all t hI g1 g2 g3 g4))
      · exact Or.inl (c1 t hI g1)

/-! ### Two big speeds, both simple speeds in `m+1 .. m+5` -/

/-- A one-sided interval of length `1/N²` cannot be covered by two big speeds. -/
theorem short_piece {m a b : ℕ} (hm : 29 ≤ m) (ha : m * (m + 3) < 4 * a)
    (hb : m * (m + 3) < 4 * b) (p : ℝ) :
    ∃ t ∈ Icc p (p + 1 / ((m : ℝ) + 5) ^ 2),
      Good (m + 5) ((a : ℝ) * t) ∧ Good (m + 5) ((b : ℝ) * t) := by
  by_contra hno
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hpos : ∀ w ∈ [a, b], 0 < w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  set l : ℝ := 1 / ((m : ℝ) + 5) ^ 2 with hl
  have h := lt_sum_of_covered (N := m + 5) (by omega) p l (by positivity) [a, b] hpos (by
    intro t ht
    by_contra hc'
    push Not at hc'
    exact hno ⟨t, ht, hc' a (by simp), hc' b (by simp)⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have Ba := Bnd_big4 hm0' ha l
  have Bb := Bnd_big4 hm0' hb l
  have key : 2 * (2 * l / ((m : ℝ) + 5)
      + 8 * ((m : ℝ) + 7) / (((m : ℝ) + 5) ^ 2 * (m * ((m : ℝ) + 3)))) ≤ l := by
    have e : l - 2 * (2 * l / ((m : ℝ) + 5)
        + 8 * ((m : ℝ) + 7) / (((m : ℝ) + 5) ^ 2 * (m * ((m : ℝ) + 3))))
        = (((m : ℝ) + 1) * (m * ((m : ℝ) + 3)) - 16 * (((m : ℝ) + 7) * ((m : ℝ) + 5)))
          / (((m : ℝ) + 5) ^ 3 * (m * ((m : ℝ) + 3))) := by
      rw [hl]; field_simp; ring
    have : 0 ≤ (((m : ℝ) + 1) * (m * ((m : ℝ) + 3)) - 16 * (((m : ℝ) + 7) * ((m : ℝ) + 5)))
          / (((m : ℝ) + 5) ^ 3 * (m * ((m : ℝ) + 3))) := by
      refine div_nonneg ?_ (by positivity)
      have h1 : 0 ≤ (m : ℝ) - 29 := by linarith
      nlinarith [mul_nonneg h1 hm0.le, mul_nonneg (mul_nonneg h1 hm0.le) hm0.le]
    linarith
  linarith

/-- `(m+e) t = 1 + (e-j)/(m+j) + (m+e) δ` at `t = 1/(m+j) + δ`. -/
theorem shift_eq {m e j : ℕ} (hj : 1 ≤ j) (δ : ℝ) :
    ((m + e : ℕ) : ℝ) * (1 / ((m : ℝ) + j) + δ)
      = 1 + ((e : ℝ) - j) / ((m : ℝ) + j) + ((m : ℝ) + e) * δ := by
  have : (0 : ℝ) < (m : ℝ) + j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  push_cast; field_simp; ring

/-- `m+e` is good to the right of pivot `j` (distance `≤ 1/N²`) if `e ≠ j`, `e ≠ j-1`. -/
theorem near_right {m e j : ℕ} (hm : 29 ≤ m) (he : 1 ≤ e) (he5 : e ≤ 5) (hj : 1 ≤ j)
    (hj5 : j ≤ 5) (hne : e ≠ j) (hne' : e + 1 ≠ j) (δ : ℝ) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1 / ((m : ℝ) + 5) ^ 2) :
    Good (m + 5) (((m + e : ℕ) : ℝ) * (1 / ((m : ℝ) + j) + δ)) := by
  rw [shift_eq hj]
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have her5 : (e : ℝ) ≤ 5 := by exact_mod_cast he5
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjr5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  have hmj : (0 : ℝ) < (m : ℝ) + j := by linarith
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have h0 : 0 ≤ ((m : ℝ) + e) * δ := mul_nonneg (by linarith) d0
  have h1 : ((m : ℝ) + e) * δ ≤ 1 / ((m : ℝ) + 5) := by
    have : ((m : ℝ) + e) * δ ≤ ((m : ℝ) + 5) * (1 / ((m : ℝ) + 5) ^ 2) :=
      mul_le_mul (by linarith) d1 d0 hN.le
    refine le_trans this (le_of_eq ?_)
    field_simp
  have hsmall : 1 / ((m : ℝ) + 5) ≤ 1 / 34 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN0 : 0 ≤ 1 / ((m : ℝ) + 5) := by positivity
  have h2N : 2 / ((m : ℝ) + 5) = 2 * (1 / ((m : ℝ) + 5)) := by ring
  rcases lt_or_gt_of_ne hne with h | h
  · have hej : (e : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : e + 2 ≤ j)
    have lo : 2 / ((m : ℝ) + 5) ≤ ((j : ℝ) - e) / ((m : ℝ) + j) :=
      div_le_div₀ (by linarith) (by linarith) hmj (by linarith)
    have hi : ((j : ℝ) - e) / ((m : ℝ) + j) ≤ 1 / 7 := by
      rw [div_le_iff₀ hmj]; linarith
    have neg : ((e : ℝ) - j) / ((m : ℝ) + j) = -(((j : ℝ) - e) / ((m : ℝ) + j)) := by ring
    refine ⟨0, ?_, ?_⟩
    · rw [cast5, Int.cast_zero, neg]; linarith
    · rw [cast5, Int.cast_zero, neg]; linarith
  · have hej : (j : ℝ) + 1 ≤ e := by exact_mod_cast (by omega : j + 1 ≤ e)
    have lo : 1 / ((m : ℝ) + 5) ≤ ((e : ℝ) - j) / ((m : ℝ) + j) :=
      div_le_div₀ (by linarith) (by linarith) hmj (by linarith)
    have hi : ((e : ℝ) - j) / ((m : ℝ) + j) ≤ 1 / 7 := by
      rw [div_le_iff₀ hmj]; linarith
    refine ⟨1, ?_, ?_⟩
    · rw [cast5, Int.cast_one]; linarith
    · rw [cast5, Int.cast_one]; linarith

/-- `m+e` is good to the left of pivot `j` (distance `≤ 1/N²`) if `e ≠ j`, `e ≠ j+1`. -/
theorem near_left {m e j : ℕ} (hm : 29 ≤ m) (he : 1 ≤ e) (he5 : e ≤ 5) (hj : 1 ≤ j)
    (hj5 : j ≤ 5) (hne : e ≠ j) (hne' : e ≠ j + 1) (δ : ℝ) (d0 : δ ≤ 0)
    (d1 : -(1 / ((m : ℝ) + 5) ^ 2) ≤ δ) :
    Good (m + 5) (((m + e : ℕ) : ℝ) * (1 / ((m : ℝ) + j) + δ)) := by
  rw [shift_eq hj]
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have her5 : (e : ℝ) ≤ 5 := by exact_mod_cast he5
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjr5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  have hmj : (0 : ℝ) < (m : ℝ) + j := by linarith
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have h0 : ((m : ℝ) + e) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) d0
  have h1 : -(1 / ((m : ℝ) + 5)) ≤ ((m : ℝ) + e) * δ := by
    have : ((m : ℝ) + e) * (-δ) ≤ ((m : ℝ) + 5) * (1 / ((m : ℝ) + 5) ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hN.le
    have e' : ((m : ℝ) + 5) * (1 / ((m : ℝ) + 5) ^ 2) = 1 / ((m : ℝ) + 5) := by field_simp
    rw [e', mul_neg] at this
    linarith
  have hsmall : 1 / ((m : ℝ) + 5) ≤ 1 / 34 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN0 : 0 ≤ 1 / ((m : ℝ) + 5) := by positivity
  have h2N : 2 / ((m : ℝ) + 5) = 2 * (1 / ((m : ℝ) + 5)) := by ring
  rcases lt_or_gt_of_ne hne with h | h
  · have hej : (e : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : e + 1 ≤ j)
    have lo : 1 / ((m : ℝ) + 5) ≤ ((j : ℝ) - e) / ((m : ℝ) + j) :=
      div_le_div₀ (by linarith) (by linarith) hmj (by linarith)
    have hi : ((j : ℝ) - e) / ((m : ℝ) + j) ≤ 1 / 7 := by
      rw [div_le_iff₀ hmj]; linarith
    have neg : ((e : ℝ) - j) / ((m : ℝ) + j) = -(((j : ℝ) - e) / ((m : ℝ) + j)) := by ring
    refine ⟨0, ?_, ?_⟩
    · rw [cast5, Int.cast_zero, neg]; linarith
    · rw [cast5, Int.cast_zero, neg]; linarith
  · have hej : (j : ℝ) + 2 ≤ e := by exact_mod_cast (by omega : j + 2 ≤ e)
    have lo : 2 / ((m : ℝ) + 5) ≤ ((e : ℝ) - j) / ((m : ℝ) + j) :=
      div_le_div₀ (by linarith) (by linarith) hmj (by linarith)
    have hi : ((e : ℝ) - j) / ((m : ℝ) + j) ≤ 1 / 7 := by
      rw [div_le_iff₀ hmj]; linarith
    refine ⟨1, ?_, ?_⟩
    · rw [cast5, Int.cast_one]; linarith
    · rw [cast5, Int.cast_one]; linarith

/-- Unless `{e1,e2} = {2,4}`, some pivot outside `{e1,e2}` has an unblocked side. -/
theorem skel_side : ∀ e1 e2 : Fin 6, 1 ≤ e1.val → 1 ≤ e2.val →
    ¬ ((e1.val = 2 ∧ e2.val = 4) ∨ (e1.val = 4 ∧ e2.val = 2)) →
    ∃ j : Fin 6, 1 ≤ j.val ∧ e1.val ≠ j.val ∧ e2.val ≠ j.val ∧
      ((2 ≤ j.val ∧ e1.val + 1 ≠ j.val ∧ e2.val + 1 ≠ j.val) ∨
        (j.val ≤ 4 ∧ e1.val ≠ j.val + 1 ∧ e2.val ≠ j.val + 1)) := by
  decide +kernel

/-- **Two big speeds, simple pair other than `{m+2, m+4}`.** -/
theorem two_big_wide {m e1 e2 a b : ℕ} (hm : 29 ≤ m) (h1 : 1 ≤ e1) (h15 : e1 ≤ 5)
    (h2 : 1 ≤ e2) (h25 : e2 ≤ 5) (hne : ¬ ((e1 = 2 ∧ e2 = 4) ∨ (e1 = 4 ∧ e2 = 2)))
    (ha : m * (m + 3) < 4 * a) (hb : m * (m + 3) < 4 * b) :
    Wit4 m [m + e1, m + e2, a, b] := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  obtain ⟨j, j1, n1, n2, hside⟩ := skel_side ⟨e1, by omega⟩ ⟨e2, by omega⟩ h1 h2 hne
  have hj6 := j.isLt
  simp only at n1 n2 hside
  generalize j.val = J at j1 hj6 n1 n2 hside
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast j1
  set l : ℝ := 1 / ((m : ℝ) + 5) ^ 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have mk : ∀ t : ℝ, InI4 m t → Good (m + 5) (((m + e1 : ℕ) : ℝ) * t) →
      Good (m + 5) (((m + e2 : ℕ) : ℝ) * t) → Good (m + 5) ((a : ℝ) * t) →
      Good (m + 5) ((b : ℝ) * t) → Wit4 m [m + e1, m + e2, a, b] := by
    intro t hI g1 g2 g3 g4
    refine ⟨t, hI, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hpm := pivot4_mem (m := m) (j := J) hm0' j1 (by omega)
  rcases hside with ⟨J2, k1, k2⟩ | ⟨J4, k1, k2⟩
  · obtain ⟨t, ht, ga, gb⟩ := short_piece hm ha hb (1 / ((m : ℝ) + J))
    rw [← hl] at ht
    have hI : InI4 m t := by
      refine ⟨le_trans hpm.1 ht.1, le_trans ht.2 ?_⟩
      have hJ2r : (2 : ℝ) ≤ J := by exact_mod_cast J2
      have h3 : 1 / ((m : ℝ) + J) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : l ≤ 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        rw [hl]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have e : 1 / ((m : ℝ) + 1)
          = 1 / ((m : ℝ) + 2) + 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        field_simp; ring
      have h5 := (pivot4_mem (m := m) (j := 1) hm0' le_rfl (by omega)).2
      rw [Nat.cast_one] at h5
      linarith
    have et : t = 1 / ((m : ℝ) + J) + (t - 1 / ((m : ℝ) + J)) := by ring
    have d0 : 0 ≤ t - 1 / ((m : ℝ) + J) := by linarith [ht.1]
    have d1 : t - 1 / ((m : ℝ) + J) ≤ 1 / ((m : ℝ) + 5) ^ 2 := by rw [← hl]; linarith [ht.2]
    refine mk t hI ?_ ?_ ga gb
    · rw [et]; exact near_right hm h1 h15 j1 (by omega) n1 k1 _ d0 d1
    · rw [et]; exact near_right hm h2 h25 j1 (by omega) n2 k2 _ d0 d1
  · obtain ⟨t, ht, ga, gb⟩ := short_piece hm ha hb (1 / ((m : ℝ) + J) - l)
    rw [← hl, sub_add_cancel] at ht
    have hI : InI4 m t := by
      refine ⟨le_trans ?_ ht.1, le_trans ht.2 hpm.2⟩
      have hJ4r : (J : ℝ) ≤ 4 := by exact_mod_cast J4
      have h3 : 1 / ((m : ℝ) + 4) ≤ 1 / ((m : ℝ) + J) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : l ≤ 1 / (((m : ℝ) + 4) * ((m : ℝ) + 5)) := by
        rw [hl]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [sq]
        exact mul_le_mul (by linarith) le_rfl (by positivity) (by positivity)
      have e : 1 / ((m : ℝ) + 4)
          = 1 / ((m : ℝ) + 5) + 1 / (((m : ℝ) + 4) * ((m : ℝ) + 5)) := by
        field_simp; ring
      linarith
    have et : t = 1 / ((m : ℝ) + J) + (t - 1 / ((m : ℝ) + J)) := by ring
    have d0 : t - 1 / ((m : ℝ) + J) ≤ 0 := by linarith [ht.2]
    have d1 : -(1 / ((m : ℝ) + 5) ^ 2) ≤ t - 1 / ((m : ℝ) + J) := by
      rw [← hl]; linarith [ht.1]
    refine mk t hI ?_ ?_ ga gb
    · rw [et]; exact near_left hm h1 h15 j1 (by omega) n1 k1 _ d0 d1
    · rw [et]; exact near_left hm h2 h25 j1 (by omega) n2 k2 _ d0 d1

/-! ### The two-speed witness lemma -/

theorem not_good_of_near {N : ℕ} (hN : 2 ≤ N) {x : ℝ} {z : ℤ} (h1 : (z : ℝ) - 1 / N < x)
    (h2 : x < z + 1 / N) : ¬ Good N x := by
  rintro ⟨z', g1, g2⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : (1 : ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNr
  have he0 : (0 : ℝ) ≤ 1 / N := by positivity
  have a1 : (z' : ℝ) < z := by linarith
  have a2 : (z : ℝ) < z' + 1 := by linarith
  have b1 : z' < z := by exact_mod_cast a1
  have b2 : z < z' + 1 := by exact_mod_cast a2
  omega

/-- The bad set of a speed that is small on `[p,q]` is convex there. -/
theorem convex_bad {N w : ℕ} (hN : 2 ≤ N) (p q : ℝ)
    (hsmall : (w : ℝ) * (q - p) < 1 - 2 / N) {x u y : ℝ} (hx : p ≤ x) (hxu : x ≤ u)
    (huy : u ≤ y) (hy : y ≤ q) (bx : ¬ Good N ((w : ℝ) * x)) (bY : ¬ Good N ((w : ℝ) * y)) :
    ¬ Good N ((w : ℝ) * u) := by
  obtain ⟨z1, a1, a2⟩ := near_of_not_good bx
  obtain ⟨z2, b1, b2⟩ := near_of_not_good bY
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have m1 : (w : ℝ) * x ≤ w * u := mul_le_mul_of_nonneg_left hxu hw0
  have m2 : (w : ℝ) * u ≤ w * y := mul_le_mul_of_nonneg_left huy hw0
  have m3 : (w : ℝ) * (y - x) ≤ w * (q - p) :=
    mul_le_mul_of_nonneg_left (by linarith) hw0
  rw [mul_sub] at m3
  have e2 : (2 : ℝ) / N = 2 * (1 / N) := by ring
  have he0 : (0 : ℝ) ≤ 1 / N := by positivity
  have c1 : (z2 : ℝ) < z1 + 1 := by linarith
  have c2 : (z1 : ℝ) < z2 + 1 := by linarith
  have d1 : z2 < z1 + 1 := by exact_mod_cast c1
  have d2 : z1 < z2 + 1 := by exact_mod_cast c2
  have : z1 = z2 := by omega
  subst this
  exact not_good_of_near hN (z := z1) (by linarith) (by linarith)

/-- A speed with `w t₀ = k` integral is good at `t₀ ± ρ` when `1/N ≤ w ρ ≤ 1 - 1/N`. -/
theorem good_centred {N w : ℕ} {t0 ρ : ℝ} {k : ℤ} (hk : (w : ℝ) * t0 = k)
    (h1 : 1 / (N : ℝ) ≤ w * ρ) (h2 : (w : ℝ) * ρ ≤ 1 - 1 / N) :
    Good N ((w : ℝ) * (t0 + ρ)) ∧ Good N ((w : ℝ) * (t0 - ρ)) := by
  constructor
  · refine ⟨k, ?_, ?_⟩ <;> rw [mul_add, hk] <;> linarith
  · refine ⟨k - 1, ?_, ?_⟩ <;> rw [mul_sub, hk] <;> push_cast <;> linarith

theorem centre_int {w q : ℕ} (hq : 0 < q) (h : q ∣ w) :
    ∃ k : ℤ, (w : ℝ) * (1 / (q : ℝ)) = k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(c : ℤ), ?_⟩
  have : (0 : ℝ) < q := by exact_mod_cast hq
  rw [hc]; push_cast; field_simp

/-- Data of one pivot interval `[1/(m+j) - dl, 1/(m+j) + dr]`. -/
structure PivotData (m j : ℕ) (dl dr : ℝ) : Prop where
  hj : 1 ≤ j
  hj5 : j ≤ 5
  dl0 : 0 < dl
  dr0 : 0 < dr
  le : dl ≤ dr
  w1 : dl + dr ≤ ((m : ℝ) + 3) * dl

/-- `w` is small on an interval of length `lam`. -/
def Small (m w : ℕ) (lam : ℝ) : Prop := (w : ℝ) * lam < 1 - 2 / ((m : ℝ) + 5)

section pivot
variable {m j a b : ℕ} {dl dr : ℝ}

/-- Both speeds small: one of them is divisible by `m+j` and has `N w min < 1`. -/
theorem both_small (hm : 29 ≤ m) (P : PivotData m j dl dr) (ha : 0 < a) (hb : 0 < b)
    (sa : Small m a (dl + dr)) (sb : Small m b (dl + dr))
    (cov : ∀ t, 1 / ((m : ℝ) + j) - dl ≤ t → t ≤ 1 / ((m : ℝ) + j) + dr →
      ¬ Good (m + 5) ((a : ℝ) * t) ∨ ¬ Good (m + 5) ((b : ℝ) * t)) :
    ∃ w, (w = a ∨ w = b) ∧ (m + j) ∣ w ∧
      (((m : ℝ) + 5) * w * dl < 1 ∨ ((m : ℝ) + 5) * w * dr < 1) := by
  by_contra hno
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have hqr : ((m + j : ℕ) : ℝ) = (m : ℝ) + j := by push_cast; ring
  have e2 : (2 : ℝ) / ((m : ℝ) + 5) = 2 * (1 / ((m : ℝ) + 5)) := by ring
  have hN0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 5) := by positivity
  set t0 : ℝ := 1 / ((m : ℝ) + j) with ht0
  have hdl := P.dl0
  have hdr := P.dr0
  -- the radius of a centred speed fits on both sides
  have rad : ∀ w : ℕ, (w = a ∨ w = b) → (m + j) ∣ w → 0 < w →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ = 1 / (((m : ℝ) + 5) * w) ∧ ρ ≤ dl ∧ ρ ≤ dr := by
    intro w hw hd hw0
    have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
    refine ⟨_, by positivity, rfl, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      by_contra h
      exact hno ⟨w, hw, hd, Or.inl (by linear_combination (not_le.1 h))⟩
    · rw [div_le_iff₀ (by positivity)]
      by_contra h
      exact hno ⟨w, hw, hd, Or.inr (by linear_combination (not_le.1 h))⟩
  have wrho : ∀ w : ℕ, 0 < w → (w : ℝ) * (1 / (((m : ℝ) + 5) * w)) = 1 / ((m : ℝ) + 5) := by
    intro w hw0
    have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
    field_simp
  have hsmallN : 1 / ((m : ℝ) + 5) ≤ 1 - 1 / ((m : ℝ) + 5) := by
    have : 1 / ((m : ℝ) + 5) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have gc : ∀ w : ℕ, (m + j) ∣ w → ∀ ρ : ℝ, 1 / ((m : ℝ) + 5) ≤ w * ρ →
      (w : ℝ) * ρ ≤ 1 - 1 / ((m : ℝ) + 5) →
      Good (m + 5) ((w : ℝ) * (t0 + ρ)) ∧ Good (m + 5) ((w : ℝ) * (t0 - ρ)) := by
    intro w hd ρ g1 g2
    obtain ⟨k, hk⟩ := centre_int (q := m + j) (w := w) (by have := P.hj; omega) hd
    rw [hqr, ← ht0] at hk
    exact good_centred (N := m + 5) hk (by rw [cast5]; exact g1) (by rw [cast5]; exact g2)
  -- some speed is bad at the pivot; it is centred, and the other is then bad too
  have main : ∀ x y : ℕ, (x = a ∨ x = b) → (y = a ∨ y = b) → 0 < x → 0 < y →
      Small m x (dl + dr) → Small m y (dl + dr) →
      (∀ t, t0 - dl ≤ t → t ≤ t0 + dr →
        ¬ Good (m + 5) ((x : ℝ) * t) ∨ ¬ Good (m + 5) ((y : ℝ) * t)) →
      ¬ Good (m + 5) ((x : ℝ) * t0) → False := by
    intro x y hx hy x0 y0 sx sy cv bx
    have dx : (m + j) ∣ x := by
      by_contra h
      exact bx (by rw [ht0]; exact pivot4_good P.hj P.hj5 h)
    obtain ⟨ρ, ρ0, eρ, ρl, ρr⟩ := rad x hx dx x0
    have xρ : (x : ℝ) * ρ = 1 / ((m : ℝ) + 5) := by rw [eρ]; exact wrho x x0
    have gx := gc x dx ρ (by rw [xρ]) (by rw [xρ]; exact hsmallN)
    have byP : ¬ Good (m + 5) ((y : ℝ) * (t0 + ρ)) := by
      rcases cv (t0 + ρ) (by linarith) (by linarith) with h | h
      · exact absurd gx.1 h
      · exact h
    have byM : ¬ Good (m + 5) ((y : ℝ) * (t0 - ρ)) := by
      rcases cv (t0 - ρ) (by linarith) (by linarith) with h | h
      · exact absurd gx.2 h
      · exact h
    have by0 : ¬ Good (m + 5) ((y : ℝ) * t0) := by
      refine convex_bad (N := m + 5) (w := y) (by omega) (t0 - dl) (t0 + dr) ?_
        (x := t0 - ρ) (u := t0) (y := t0 + ρ) (by linarith) (by linarith) (by linarith)
        (by linarith) byM byP
      rw [cast5]
      have : (t0 + dr) - (t0 - dl) = dl + dr := by ring
      rw [this]; exact sy
    have dy : (m + j) ∣ y := by
      by_contra h
      exact by0 (by rw [ht0]; exact pivot4_good P.hj P.hj5 h)
    obtain ⟨σ, σ0, eσ, σl, σr⟩ := rad y hy dy y0
    have yσ : (y : ℝ) * σ = 1 / ((m : ℝ) + 5) := by rw [eσ]; exact wrho y y0
    have gy := gc y dy σ (by rw [yσ]) (by rw [yσ]; exact hsmallN)
    have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hyr : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have fin : ∀ u v : ℕ, ∀ r s : ℝ, 0 ≤ r → s ≤ r → (v : ℝ) * s = 1 / ((m : ℝ) + 5) →
        r ≤ dl → r ≤ dr → (m + j) ∣ v → Small m v (dl + dr) →
        1 / ((m : ℝ) + 5) ≤ (v : ℝ) * r ∧ (v : ℝ) * r ≤ 1 - 1 / ((m : ℝ) + 5) := by
      intro u v r s r0 sr vs rl rr _ sv
      have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      constructor
      · rw [← vs]; exact mul_le_mul_of_nonneg_left sr hv
      · have h1 : (v : ℝ) * r ≤ v * (dl + dr) := mul_le_mul_of_nonneg_left (by linarith) hv
        unfold Small at sv
        linarith
    rcases le_total σ ρ with h | h
    · obtain ⟨g1, g2⟩ := fin x y ρ σ ρ0.le h yσ ρl ρr dy sy
      have gy' := gc y dy ρ g1 g2
      rcases cv (t0 + ρ) (by linarith) (by linarith) with h' | h'
      · exact h' gx.1
      · exact h' gy'.1
    · obtain ⟨g1, g2⟩ := fin y x σ ρ σ0.le h xρ σl σr dx sx
      have gx' := gc x dx σ g1 g2
      rcases cv (t0 + σ) (by linarith) (by linarith) with h' | h'
      · exact h' gx'.1
      · exact h' gy.1
  rcases cov t0 (by linarith) (by linarith) with h | h
  · exact main a b (Or.inl rfl) (Or.inr rfl) ha hb sa sb cov h
  · exact main b a (Or.inr rfl) (Or.inl rfl) hb ha sb sa
      (fun t p q => (cov t p q).symm) h

/-- `x` small and `y` large: `x` is divisible by `m+j` and `x` is below the second bound. -/
theorem mixed (hm : 29 ≤ m) (P : PivotData m j dl dr) {x y : ℕ} (x0 : 0 < x) (y0 : 0 < y)
    (sx : Small m x (dl + dr)) (ly : ¬ Small m y (dl + dr))
    (cov : ∀ t, 1 / ((m : ℝ) + j) - dl ≤ t → t ≤ 1 / ((m : ℝ) + j) + dr →
      ¬ Good (m + 5) ((x : ℝ) * t) ∨ ¬ Good (m + 5) ((y : ℝ) * t)) :
    (m + j) ∣ x ∧
      ((m : ℝ) + 5) * x * (dr - 2 * (dl + dr) / ((m : ℝ) + 3)) < 1 := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have hM : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  have hqr : ((m + j : ℕ) : ℝ) = (m : ℝ) + j := by push_cast; ring
  have hxr : (0 : ℝ) < x := by exact_mod_cast x0
  have hyr : (0 : ℝ) < y := by exact_mod_cast y0
  set t0 : ℝ := 1 / ((m : ℝ) + j) with ht0
  have hdl := P.dl0
  have hdr := P.dr0
  have hlam : 0 < dl + dr := by linarith
  -- `1/y` is at most `N lam / (N-2)`
  have eN : (1 : ℝ) - 2 / ((m : ℝ) + 5) = ((m : ℝ) + 3) / ((m : ℝ) + 5) := by
    field_simp; ring
  have ly' : (m : ℝ) + 3 ≤ y * (dl + dr) * ((m : ℝ) + 5) := by
    unfold Small at ly
    rw [eN, not_lt, div_le_iff₀ hN] at ly
    exact ly
  set σ : ℝ := 1 / (((m : ℝ) + 5) * y) with hσ
  have σ0 : 0 < σ := by positivity
  have σle : σ ≤ (dl + dr) / ((m : ℝ) + 3) := by
    rw [hσ, div_le_div_iff₀ (by positivity) hM]
    linear_combination ly'
  have lamdl : (dl + dr) / ((m : ℝ) + 3) ≤ dl := by
    rw [div_le_iff₀ hM, mul_comm]; exact P.w1
  have lamdr : (dl + dr) / ((m : ℝ) + 3) ≤ dr := by
    rw [div_le_iff₀ hM]
    have h1 : dr * 2 ≤ dr * ((m : ℝ) + 3) := mul_le_mul_of_nonneg_left (by linarith) hdr.le
    have h2 := P.le
    linarith
  have hsmallN : 1 / ((m : ℝ) + 5) ≤ 1 - 1 / ((m : ℝ) + 5) := by
    have : 1 / ((m : ℝ) + 5) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have gc : ∀ w : ℕ, (m + j) ∣ w → ∀ ρ : ℝ, 1 / ((m : ℝ) + 5) ≤ w * ρ →
      (w : ℝ) * ρ ≤ 1 - 1 / ((m : ℝ) + 5) →
      Good (m + 5) ((w : ℝ) * (t0 + ρ)) ∧ Good (m + 5) ((w : ℝ) * (t0 - ρ)) := by
    intro w hd ρ g1 g2
    obtain ⟨k, hk⟩ := centre_int (q := m + j) (w := w) (by have := P.hj; omega) hd
    rw [hqr, ← ht0] at hk
    exact good_centred (N := m + 5) hk (by rw [cast5]; exact g1) (by rw [cast5]; exact g2)
  have dx : (m + j) ∣ x := by
    by_contra hnd
    have gx0 : Good (m + 5) ((x : ℝ) * t0) := by rw [ht0]; exact pivot4_good P.hj P.hj5 hnd
    have by0 : ¬ Good (m + 5) ((y : ℝ) * t0) := by
      rcases cov t0 (by linarith) (by linarith) with h | h
      · exact absurd gx0 h
      · exact h
    have dy : (m + j) ∣ y := by
      by_contra h
      exact by0 (by rw [ht0]; exact pivot4_good P.hj P.hj5 h)
    have yσ : (y : ℝ) * σ = 1 / ((m : ℝ) + 5) := by rw [hσ]; field_simp
    have gy := gc y dy σ (by rw [yσ]) (by rw [yσ]; exact hsmallN)
    have bxP : ¬ Good (m + 5) ((x : ℝ) * (t0 + σ)) := by
      rcases cov (t0 + σ) (by linarith) (by linarith) with h | h
      · exact h
      · exact absurd gy.1 h
    have bxM : ¬ Good (m + 5) ((x : ℝ) * (t0 - σ)) := by
      rcases cov (t0 - σ) (by linarith) (by linarith) with h | h
      · exact h
      · exact absurd gy.2 h
    refine convex_bad (N := m + 5) (w := x) (by omega) (t0 - dl) (t0 + dr) ?_
      (x := t0 - σ) (u := t0) (y := t0 + σ) (by linarith) (by linarith) (by linarith)
      (by linarith) bxM bxP gx0
    rw [cast5]
    have : (t0 + dr) - (t0 - dl) = dl + dr := by ring
    rw [this]; exact sx
  refine ⟨dx, ?_⟩
  set ρ : ℝ := 1 / (((m : ℝ) + 5) * x) with hρ
  have ρ0 : 0 < ρ := by positivity
  have xρ : (x : ℝ) * ρ = 1 / ((m : ℝ) + 5) := by rw [hρ]; field_simp
  have e2l : 2 * (dl + dr) / ((m : ℝ) + 3) = 2 * ((dl + dr) / ((m : ℝ) + 3)) := by ring
  have key : dr - 2 * ((dl + dr) / ((m : ℝ) + 3)) < ρ := by
    have hl0 : 0 < (dl + dr) / ((m : ℝ) + 3) := div_pos hlam hM
    by_contra hk
    have hk' : ρ ≤ dr - 2 * ((dl + dr) / ((m : ℝ) + 3)) := not_lt.1 hk
    have hρdr : ρ ≤ dr := by linarith
    have hlen : 0 ≤ dr - ρ := by linarith
    have long : 2 ≤ ((m + 5 : ℕ) : ℝ) * y * (dr - ρ) := by
      rw [cast5]
      have h1 : 2 * ((dl + dr) / ((m : ℝ) + 3)) ≤ dr - ρ := by linarith
      have h2 : 1 ≤ ((m : ℝ) + 5) * y * ((dl + dr) / ((m : ℝ) + 3)) := by
        rw [mul_div_assoc', le_div_iff₀ hM]
        linear_combination ly'
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ ((m:ℝ)+5) * y by positivity)
      linarith
    obtain ⟨t, ht, gy⟩ := lemma6 (N := m + 5) (w := y) (by omega) y0 (t0 + ρ) (dr - ρ) hlen long
    have e : t0 + ρ + (dr - ρ) = t0 + dr := by ring
    rw [e] at ht
    have htρ : ρ ≤ t - t0 := by linarith [ht.1]
    have gx : Good (m + 5) ((x : ℝ) * t) := by
      have g1 : 1 / ((m : ℝ) + 5) ≤ x * (t - t0) := by
        rw [← xρ]; exact mul_le_mul_of_nonneg_left htρ hxr.le
      have g2 : (x : ℝ) * (t - t0) ≤ 1 - 1 / ((m : ℝ) + 5) := by
        have h1 : (x : ℝ) * (t - t0) ≤ x * (dl + dr) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) hxr.le
        unfold Small at sx
        have e2 : (2 : ℝ) / ((m : ℝ) + 5) = 2 * (1 / ((m : ℝ) + 5)) := by ring
        have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 5) := by positivity
        linarith
      have := (gc x dx (t - t0) g1 g2).1
      rwa [add_sub_cancel] at this
    rcases cov t (by linarith [ht.1]) ht.2 with h | h
    · exact h gx
    · exact h gy
  have h1 : dr - 2 * (dl + dr) / ((m : ℝ) + 3) < ρ := by rw [e2l]; exact key
  have h2 := mul_lt_mul_of_pos_left h1 (show (0:ℝ) < ((m:ℝ)+5) * x by positivity)
  have h3 : ((m : ℝ) + 5) * x * ρ = 1 := by rw [hρ]; field_simp
  linarith

/-- Two large speeds cannot cover the interval. -/
theorem both_large (hm : 29 ≤ m) (P : PivotData m j dl dr) (ha : 0 < a) (hb : 0 < b)
    (la : ¬ Small m a (dl + dr)) (lb : ¬ Small m b (dl + dr))
    (cov : ∀ t, 1 / ((m : ℝ) + j) - dl ≤ t → t ≤ 1 / ((m : ℝ) + j) + dr →
      ¬ Good (m + 5) ((a : ℝ) * t) ∨ ¬ Good (m + 5) ((b : ℝ) * t)) : False := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have hM : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  have hdl := P.dl0
  have hdr := P.dr0
  set t0 : ℝ := 1 / ((m : ℝ) + j) with ht0
  set l : ℝ := dl + dr with hl
  have hl0 : 0 < l := by linarith
  have hpos : ∀ w ∈ [a, b], 0 < w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  have h := lt_sum_of_covered (N := m + 5) (by omega) (t0 - dl) l hl0.le [a, b] hpos (by
    intro t ht
    have e : t0 - dl + l = t0 + dr := by rw [hl]; ring
    rcases cov t ht.1 (e ▸ ht.2) with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have eN : (1 : ℝ) - 2 / ((m : ℝ) + 5) = ((m : ℝ) + 3) / ((m : ℝ) + 5) := by
    field_simp; ring
  have bound : ∀ w : ℕ, 0 < w → ¬ Small m w l → Bnd (m + 5) l w ≤ 4 * l / ((m : ℝ) + 3) := by
    intro w w0 lw
    have hwr : (0 : ℝ) < w := by exact_mod_cast w0
    have lw' : (m : ℝ) + 3 ≤ w * l * ((m : ℝ) + 5) := by
      unfold Small at lw
      rw [eN, not_lt, div_le_iff₀ hN] at lw
      exact lw
    unfold Bnd
    rw [cast5]
    have h1 : 2 * ((m : ℝ) + 5 + 2) / (((m : ℝ) + 5) ^ 2 * w)
        ≤ 2 * ((m : ℝ) + 7) * l / (((m : ℝ) + 5) * ((m : ℝ) + 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left lw'
        (show (0:ℝ) ≤ 2 * ((m:ℝ)+7) * ((m:ℝ)+5) by positivity)
      linear_combination h2
    have e : 2 * l / ((m : ℝ) + 5)
        + 2 * ((m : ℝ) + 7) * l / (((m : ℝ) + 5) * ((m : ℝ) + 3))
        = 4 * l / ((m : ℝ) + 3) := by
      field_simp; ring
    linarith
  have Ba := bound a ha la
  have Bb := bound b hb lb
  have fin : 2 * (4 * l / ((m : ℝ) + 3)) ≤ l := by
    have e : 2 * (4 * l / ((m : ℝ) + 3)) = 8 * l / ((m : ℝ) + 3) := by ring
    rw [e, div_le_iff₀ hM, mul_comm l]
    exact mul_le_mul_of_nonneg_right (by linarith) hl0.le
  linarith

/-- **Witness lemma**: if two speeds cover the pivot interval, one of them is divisible by
`m+j` and is small in one of two senses. -/
theorem witness (hm : 29 ≤ m) (P : PivotData m j dl dr) (ha : 0 < a) (hb : 0 < b)
    (cov : ∀ t, 1 / ((m : ℝ) + j) - dl ≤ t → t ≤ 1 / ((m : ℝ) + j) + dr →
      ¬ Good (m + 5) ((a : ℝ) * t) ∨ ¬ Good (m + 5) ((b : ℝ) * t)) :
    ∃ w, (w = a ∨ w = b) ∧ (m + j) ∣ w ∧
      (((m : ℝ) + 5) * w * dl < 1 ∨
        ((m : ℝ) + 5) * w * (dr - 2 * (dl + dr) / ((m : ℝ) + 3)) < 1) := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have conv : ∀ w : ℕ, ((m : ℝ) + 5) * w * dr < 1 →
      ((m : ℝ) + 5) * w * (dr - 2 * (dl + dr) / ((m : ℝ) + 3)) < 1 := by
    intro w h
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
    have := P.dl0
    have := P.dr0
    have : 0 ≤ 2 * (dl + dr) / ((m : ℝ) + 3) := div_nonneg (by linarith) (by linarith)
    linarith
  by_cases sa : Small m a (dl + dr) <;> by_cases sb : Small m b (dl + dr)
  · obtain ⟨w, hw, hd, h | h⟩ := both_small hm P ha hb sa sb cov
    · exact ⟨w, hw, hd, Or.inl h⟩
    · exact ⟨w, hw, hd, Or.inr (conv w h)⟩
  · obtain ⟨hd, h⟩ := mixed hm P ha hb sa sb cov
    exact ⟨a, Or.inl rfl, hd, Or.inr h⟩
  · obtain ⟨hd, h⟩ := mixed hm P hb ha sb sa (fun t p q => (cov t p q).symm)
    exact ⟨b, Or.inr rfl, hd, Or.inr h⟩
  · exact (both_large hm P ha hb sa sb cov).elim

end pivot

/-! ### The near-tiling `{m+2, m+4}` -/

/-- `s = m+e` is good at `1/(m+j) + δ` when `x = (e-j)/(m+j) + (m+e)δ` is in the right range. -/
theorem good_at {m e j : ℕ} (hj : 1 ≤ j) (δ : ℝ) (z : ℤ)
    (h1 : (z : ℝ) + 1 / ((m : ℝ) + 5)
      ≤ 1 + ((e : ℝ) - j) / ((m : ℝ) + j) + ((m : ℝ) + e) * δ)
    (h2 : 1 + ((e : ℝ) - j) / ((m : ℝ) + j) + ((m : ℝ) + e) * δ
      ≤ z + 1 - 1 / ((m : ℝ) + 5)) :
    Good (m + 5) (((m + e : ℕ) : ℝ) * (1 / ((m : ℝ) + j) + δ)) := by
  rw [shift_eq hj]
  exact ⟨z, by rw [cast5]; exact h1, by rw [cast5]; exact h2⟩

/-- Both simple speeds are good on the interval at pivot 1. -/
theorem tile1 {m : ℕ} (hm : 29 ≤ m) (t : ℝ)
    (p : 1 / ((m : ℝ) + (1 : ℕ)) - 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) ≤ t)
    (q : t ≤ 1 / ((m : ℝ) + (1 : ℕ)) + 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5) * (m : ℝ))) :
    InI4 m t ∧ Good (m + 5) (((m + 2 : ℕ) : ℝ) * t) ∧
      Good (m + 5) (((m + 4 : ℕ) : ℝ) * t) := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have h1' : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h2' : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have h3' : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  have h4' : (0 : ℝ) < (m : ℝ) + 4 := by linarith
  set dl1 : ℝ := 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) with hdl1
  set dr1 : ℝ := 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5) * (m : ℝ)) with hdr1
  have hsmallN : 1 / ((m : ℝ) + 5) ≤ 1 / 34 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN0 : 0 ≤ 1 / ((m : ℝ) + 5) := by positivity
  rw [Nat.cast_one] at p q
  have endr : 1 / ((m : ℝ) + 1) + dr1 = ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5)) := by
    rw [hdr1]; field_simp; ring
  have endl : 1 / ((m : ℝ) + 5) ≤ 1 / ((m : ℝ) + 1) - dl1 := by
    have e : 1 / ((m : ℝ) + 1) - dl1 - 1 / ((m : ℝ) + 5)
        = 4 * ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) := by
      rw [hdl1]; field_simp; ring
    have : 0 ≤ 4 * ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) := by
      positivity
    linarith
  have hI : InI4 m t := ⟨le_trans endl p, endr ▸ q⟩
  set δ : ℝ := t - 1 / ((m : ℝ) + 1) with hδ
  have et : t = 1 / ((m : ℝ) + ((1 : ℕ) : ℝ)) + δ := by rw [hδ, Nat.cast_one]; ring
  have δlo : -dl1 ≤ δ := by rw [hδ]; linarith
  have δhi : δ ≤ dr1 := by rw [hδ]; linarith
  -- sizes of `(m+2) δ` and `(m+4) δ`
  have A : (m : ℝ) + 2 ≠ 0 := h2'.ne'
  have lo2 : -(4 / (((m : ℝ) + 1) * ((m : ℝ) + 5))) ≤ ((m : ℝ) + 2) * δ := by
    have := mul_le_mul_of_nonneg_left δlo h2'.le
    have e : ((m : ℝ) + 2) * (-dl1) = -(4 / (((m : ℝ) + 1) * ((m : ℝ) + 5))) := by
      rw [hdl1]; field_simp
    linarith
  have up : ∀ c : ℝ, 0 ≤ c → c ≤ (m : ℝ) + 4 → c * δ ≤ 1 / 34 := by
    intro c c0 cle
    have h1 : c * δ ≤ c * dr1 := mul_le_mul_of_nonneg_left δhi c0
    have h2 : c * dr1 ≤ ((m : ℝ) + 4) * dr1 :=
      mul_le_mul_of_nonneg_right cle (by rw [hdr1]; positivity)
    have h3 : ((m : ℝ) + 4) * dr1 ≤ 1 / 34 := by
      rw [hdr1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have p1 : 0 ≤ (m : ℝ) - 29 := by linarith
      nlinarith [mul_nonneg p1 hm0.le, mul_nonneg (mul_nonneg p1 hm0.le) hm0.le]
    linarith
  have lo4 : -(1 / ((m : ℝ) + 1)) ≤ ((m : ℝ) + 4) * δ := by
    have h1 := mul_le_mul_of_nonneg_left δlo h4'.le
    have h2 : ((m : ℝ) + 4) * dl1 ≤ 1 / ((m : ℝ) + 1) := by
      rw [hdl1, mul_div_assoc', div_le_div_iff₀ (by positivity) h1']
      have h3 : 4 * ((m : ℝ) + 4) ≤ ((m : ℝ) + 5) * ((m : ℝ) + 2) := by
        nlinarith only [hmr]
      have h5 := mul_le_mul_of_nonneg_right h3 h1'.le
      linear_combination h5
    rw [mul_neg] at h1
    linarith only [h1, h2]
  have up2 := up ((m : ℝ) + 2) (by positivity) (by linarith)
  have up4 := up ((m : ℝ) + 4) (by positivity) le_rfl
  have f1 : 1 / ((m : ℝ) + 1) - 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5)) = 1 / ((m : ℝ) + 5) := by
    field_simp; ring
  have f3 : (3 : ℝ) / ((m : ℝ) + 1) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ h1' (by norm_num)]; linarith
  have f4 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / 30 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have f5 : 1 / ((m : ℝ) + 5) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le h1' (by linarith)
  have f6 : (3 : ℝ) / ((m : ℝ) + 1) = 3 * (1 / ((m : ℝ) + 1)) := by ring
  have f7 : 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5)) ≤ 1 / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) h1']
    have h3 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (m : ℝ) + 5 by linarith only [hmr])
      h1'.le
    linear_combination h3
  have f8 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  refine ⟨hI, ?_, ?_⟩
  · rw [et]
    refine good_at le_rfl δ 1 ?_ ?_
    · have e : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((m : ℝ) + ((1 : ℕ) : ℝ))
          = 1 / ((m : ℝ) + 1) := by push_cast; ring
      rw [e]; push_cast; linarith only [lo2, f1]
    · have e : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((m : ℝ) + ((1 : ℕ) : ℝ))
          = 1 / ((m : ℝ) + 1) := by push_cast; ring
      rw [e]; push_cast; linarith only [up2, f4, hsmallN]
  · rw [et]
    refine good_at le_rfl δ 1 ?_ ?_
    · have e : (((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((m : ℝ) + ((1 : ℕ) : ℝ))
          = 3 / ((m : ℝ) + 1) := by push_cast; ring
      rw [e]; push_cast; linarith only [lo4, f5, f6, f8]
    · have e : (((4 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((m : ℝ) + ((1 : ℕ) : ℝ))
          = 3 / ((m : ℝ) + 1) := by push_cast; ring
      rw [e]; push_cast; linarith only [up4, f3, hsmallN]

/-- Both simple speeds are good on the interval at pivot 3. -/
theorem tile3 {m : ℕ} (hm : 29 ≤ m) (t : ℝ)
    (p : 1 / ((m : ℝ) + (3 : ℕ)) - 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4)) ≤ t)
    (q : t ≤ 1 / ((m : ℝ) + (3 : ℕ)) + 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 2))) :
    InI4 m t ∧ Good (m + 5) (((m + 2 : ℕ) : ℝ) * t) ∧
      Good (m + 5) (((m + 4 : ℕ) : ℝ) * t) := by
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have h1' : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h2' : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have h3' : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  have h4' : (0 : ℝ) < (m : ℝ) + 4 := by linarith
  set dl3 : ℝ := 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4)) with hdl3
  set dr3 : ℝ := 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) with hdr3
  have hsmallN : 1 / ((m : ℝ) + 5) ≤ 1 / 34 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN0 : 0 ≤ 1 / ((m : ℝ) + 5) := by positivity
  rw [Nat.cast_ofNat] at p q
  have endl : 1 / ((m : ℝ) + 5) ≤ 1 / ((m : ℝ) + 3) - dl3 := by
    have e : 1 / ((m : ℝ) + 3) - dl3 - 1 / ((m : ℝ) + 5)
        = 2 * ((m : ℝ) + 3) / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4)) := by
      rw [hdl3]; field_simp; ring
    have : 0 ≤ 2 * ((m : ℝ) + 3) / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4)) := by
      positivity
    linarith
  have endr : 1 / ((m : ℝ) + 3) + dr3 ≤ ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5)) := by
    have h5 := (pivot4_mem (m := m) (j := 2) hm0' (by omega) (by omega)).2
    rw [Nat.cast_ofNat] at h5
    have h6 : dr3 ≤ 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
      rw [hdr3, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (((m : ℝ) + 2) * ((m : ℝ) + 3))
          ≤ ((m : ℝ) + 5) * (((m : ℝ) + 2) * ((m : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linear_combination this
    have e : 1 / ((m : ℝ) + 2)
        = 1 / ((m : ℝ) + 3) + 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
      field_simp; ring
    linarith
  have hI : InI4 m t := ⟨le_trans endl p, le_trans q endr⟩
  set δ : ℝ := t - 1 / ((m : ℝ) + 3) with hδ
  have et : t = 1 / ((m : ℝ) + ((3 : ℕ) : ℝ)) + δ := by rw [hδ, Nat.cast_ofNat]; ring
  have δlo : -dl3 ≤ δ := by rw [hδ]; linarith
  have δhi : δ ≤ dr3 := by rw [hδ]; linarith
  have hi2 : ((m : ℝ) + 2) * δ ≤ 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5)) := by
    have := mul_le_mul_of_nonneg_left δhi h2'.le
    have e : ((m : ℝ) + 2) * dr3 = 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5)) := by
      rw [hdr3]; field_simp
    linarith
  have lo4 : -(2 / (((m : ℝ) + 3) * ((m : ℝ) + 5))) ≤ ((m : ℝ) + 4) * δ := by
    have := mul_le_mul_of_nonneg_left δlo h4'.le
    have e : ((m : ℝ) + 4) * (-dl3) = -(2 / (((m : ℝ) + 3) * ((m : ℝ) + 5))) := by
      rw [hdl3]; field_simp
    linarith
  have small3 : ∀ c : ℝ, 0 ≤ c → c ≤ (m : ℝ) + 4 → c * dr3 ≤ 1 / 34 ∧ c * dl3 ≤ 1 / 34 := by
    intro c c0 cle
    have h3 : ((m : ℝ) + 4) * dr3 ≤ 1 / 34 := by
      rw [hdr3, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have p1 : 0 ≤ (m : ℝ) - 29 := by linarith
      nlinarith [mul_nonneg p1 hm0.le, mul_nonneg (mul_nonneg p1 hm0.le) hm0.le]
    have h4 : dl3 ≤ dr3 := by
      rw [hdl3, hdr3]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h5 : c * dr3 ≤ ((m : ℝ) + 4) * dr3 :=
      mul_le_mul_of_nonneg_right cle (by rw [hdr3]; positivity)
    have h6 : c * dl3 ≤ c * dr3 := mul_le_mul_of_nonneg_left h4 c0
    exact ⟨by linarith, by linarith⟩
  have lo2 : -(1 / 34) ≤ ((m : ℝ) + 2) * δ := by
    have h1 := mul_le_mul_of_nonneg_left δlo h2'.le
    have h2 := (small3 ((m : ℝ) + 2) (by positivity) (by linarith)).2
    rw [mul_neg] at h1
    linarith
  have up4 : ((m : ℝ) + 4) * δ ≤ 1 / 34 :=
    le_trans (mul_le_mul_of_nonneg_left δhi h4'.le)
      (small3 ((m : ℝ) + 4) (by positivity) le_rfl).1
  have f1 : 1 / ((m : ℝ) + 3) - 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5)) = 1 / ((m : ℝ) + 5) := by
    field_simp; ring
  have f4 : (1 : ℝ) / ((m : ℝ) + 3) ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have f5 : 1 / ((m : ℝ) + 5) ≤ 1 / ((m : ℝ) + 3) :=
    one_div_le_one_div_of_le h3' (by linarith)
  refine ⟨hI, ?_, ?_⟩
  · rw [et]
    refine good_at (by omega) δ 0 ?_ ?_
    · have e : (((2 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) / ((m : ℝ) + ((3 : ℕ) : ℝ))
          = -(1 / ((m : ℝ) + 3)) := by push_cast; ring
      rw [e]; push_cast; linarith only [lo2, f4, hsmallN]
    · have e : (((2 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) / ((m : ℝ) + ((3 : ℕ) : ℝ))
          = -(1 / ((m : ℝ) + 3)) := by push_cast; ring
      rw [e]; push_cast; linarith only [hi2, f1]
  · rw [et]
    refine good_at (by omega) δ 1 ?_ ?_
    · have e : (((4 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) / ((m : ℝ) + ((3 : ℕ) : ℝ))
          = 1 / ((m : ℝ) + 3) := by push_cast; ring
      rw [e]; push_cast; linarith only [lo4, f1]
    · have e : (((4 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) / ((m : ℝ) + ((3 : ℕ) : ℝ))
          = 1 / ((m : ℝ) + 3) := by push_cast; ring
      rw [e]; push_cast; linarith only [up4, f4, hsmallN]

/-- **Simple speeds `m+2`, `m+4` and two big speeds.** -/
theorem two_big_tiling {m a b : ℕ} (hm : 29 ≤ m) (ha : m * (m + 3) < 4 * a)
    (hb : m * (m + 3) < 4 * b) : Wit4 m [m + 2, m + 4, a, b] := by
  by_contra hno
  have hmr : (29 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by omega
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  have hN : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have h1' : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h2' : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have h3' : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  have h4' : (0 : ℝ) < (m : ℝ) + 4 := by linarith
  have all : ∀ t, InI4 m t → Good (m + 5) (((m + 2 : ℕ) : ℝ) * t) →
      Good (m + 5) (((m + 4 : ℕ) : ℝ) * t) →
      ¬ Good (m + 5) ((a : ℝ) * t) ∨ ¬ Good (m + 5) ((b : ℝ) * t) := by
    intro t hI g1 g2
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    refine hno ⟨t, hI, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [g1, g2, hc.1, hc.2]
  -- the two pivot intervals
  set dl1 : ℝ := 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) with hdl1
  set dr1 : ℝ := 4 / (((m : ℝ) + 1) * ((m : ℝ) + 5) * (m : ℝ)) with hdr1
  set dl3 : ℝ := 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4)) with hdl3
  set dr3 : ℝ := 2 / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 2)) with hdr3
  have lam1 : dl1 + dr1 = 8 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 2))) := by
    rw [hdl1, hdr1]; field_simp; ring
  have lam3 : dl3 + dr3 = 4 / (((m : ℝ) + 5) * (((m : ℝ) + 2) * ((m : ℝ) + 4))) := by
    rw [hdl3, hdr3]; field_simp; ring
  have P1 : PivotData m 1 dl1 dr1 := by
    have hle : dl1 ≤ dr1 := by
      rw [hdl1, hdr1]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine ⟨le_rfl, by omega, by positivity, by positivity, hle, ?_⟩
    have e : ((m : ℝ) + 3) * dl1 - (dl1 + dr1)
        = (4 * ((m : ℝ) * ((m : ℝ) + 3)) - 8 * ((m : ℝ) + 1) - 4 * 0)
          / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2) * m) := by
      rw [hdl1, hdr1]; field_simp; ring
    have : 0 ≤ (4 * ((m : ℝ) * ((m : ℝ) + 3)) - 8 * ((m : ℝ) + 1) - 4 * 0)
          / (((m : ℝ) + 1) * ((m : ℝ) + 5) * ((m : ℝ) + 2) * m) := by
      refine div_nonneg ?_ (by positivity)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ) - 29 by linarith) hm0.le]
    linarith
  have P3 : PivotData m 3 dl3 dr3 := by
    have hle : dl3 ≤ dr3 := by
      rw [hdl3, hdr3]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine ⟨by omega, by omega, by positivity, by positivity, hle, ?_⟩
    have e : ((m : ℝ) + 3) * dl3 - (dl3 + dr3)
        = (2 * (((m : ℝ) + 2) * ((m : ℝ) + 2)) - 2 * ((m : ℝ) + 4))
          / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 2)) := by
      rw [hdl3, hdr3]; field_simp; ring
    have : 0 ≤ (2 * (((m : ℝ) + 2) * ((m : ℝ) + 2)) - 2 * ((m : ℝ) + 4))
          / (((m : ℝ) + 3) * ((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 2)) := by
      refine div_nonneg ?_ (by positivity)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ) - 29 by linarith) hm0.le]
    linarith
  have hsmallN : 1 / ((m : ℝ) + 5) ≤ 1 / 34 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN0 : 0 ≤ 1 / ((m : ℝ) + 5) := by positivity
  -- coverage on the two intervals
  have cov1 : ∀ t, 1 / ((m : ℝ) + (1 : ℕ)) - dl1 ≤ t → t ≤ 1 / ((m : ℝ) + (1 : ℕ)) + dr1 →
      ¬ Good (m + 5) ((a : ℝ) * t) ∨ ¬ Good (m + 5) ((b : ℝ) * t) := fun t p q =>
    have h := tile1 hm t p q
    all t h.1 h.2.1 h.2.2
  have cov3 : ∀ t, 1 / ((m : ℝ) + (3 : ℕ)) - dl3 ≤ t → t ≤ 1 / ((m : ℝ) + (3 : ℕ)) + dr3 →
      ¬ Good (m + 5) ((a : ℝ) * t) ∨ ¬ Good (m + 5) ((b : ℝ) * t) := fun t p q =>
    have h := tile3 hm t p q
    all t h.1 h.2.1 h.2.2
  -- a big speed is too large for the first bound at pivot 1
  have big : ∀ w : ℕ, m * (m + 3) < 4 * w → (m + 1) ∣ w → ¬ (((m : ℝ) + 5) * w * dl1 < 1) := by
    intro w hw hd h
    have e : ((m : ℝ) + 5) * w * dl1 = 4 * w / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      rw [hdl1]; field_simp
    rw [e, div_lt_one (by positivity)] at h
    have h' : 4 * w < (m + 1) * (m + 2) := by exact_mod_cast h
    have e2 : (m + 1) * (m + 2) = m * (m + 3) + 2 := by ring
    have heven : 2 ∣ m * (m + 3) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Dvd.dvd.mul_right ⟨k, by omega⟩ _
      · exact Dvd.dvd.mul_left ⟨k + 2, by omega⟩ _
    omega
  -- pivot 1: exactly the mixed situation
  have step1 : ∀ x y : ℕ, 0 < x → 0 < y → (m * (m + 3) < 4 * x) → Small m x (dl1 + dr1) →
      ¬ Small m y (dl1 + dr1) →
      (∀ t, 1 / ((m : ℝ) + (1 : ℕ)) - dl1 ≤ t → t ≤ 1 / ((m : ℝ) + (1 : ℕ)) + dr1 →
        ¬ Good (m + 5) ((x : ℝ) * t) ∨ ¬ Good (m + 5) ((y : ℝ) * t)) →
      (∀ t, 1 / ((m : ℝ) + (3 : ℕ)) - dl3 ≤ t → t ≤ 1 / ((m : ℝ) + (3 : ℕ)) + dr3 →
        ¬ Good (m + 5) ((x : ℝ) * t) ∨ ¬ Good (m + 5) ((y : ℝ) * t)) → False := by
    intro x y x0 y0 _ sx ly c1 c3
    obtain ⟨d1, h1⟩ := mixed hm P1 x0 y0 sx ly c1
    obtain ⟨w, hw, d3, h3⟩ := witness hm P3 x0 y0 c3
    have hxr : (0 : ℝ) < x := by exact_mod_cast x0
    -- the bound at pivot 1: `x < (m+1)(m+3)/2`
    have ex1 : dr1 - 2 * (dl1 + dr1) / ((m : ℝ) + 3)
        = 4 * ((m : ℝ) ^ 2 + m + 2)
          / (((m : ℝ) + 5) * (m * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3))) := by
      rw [lam1, hdr1]; field_simp; ring
    have xlt : 2 * x < (m + 1) * (m + 3) := by
      have e : ((m : ℝ) + 5) * x * (dr1 - 2 * (dl1 + dr1) / ((m : ℝ) + 3))
          = 4 * ((m : ℝ) ^ 2 + m + 2) * x
            / (m * ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
        rw [ex1]; field_simp
      rw [e, div_lt_one (by positivity)] at h1
      have : 2 * (x : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 3) := by
        by_contra hc
        have hc' : ((m : ℝ) + 1) * ((m : ℝ) + 3) ≤ 2 * x := not_lt.1 hc
        have h4 := mul_le_mul_of_nonneg_left hc'
          (show (0:ℝ) ≤ 2 * ((m : ℝ) ^ 2 + m + 2) by positivity)
        have h5 : (m : ℝ) * ((m : ℝ) + 2) ≤ 2 * ((m : ℝ) ^ 2 + m + 2) := by nlinarith
        have h6 := mul_le_mul_of_nonneg_right h5
          (show (0:ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 3) by positivity)
        linarith
      exact_mod_cast this
    -- `y` is too large to be a witness at pivot 3
    have ylarge : (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 3) ≤ 8 * y := by
      have eN : (1 : ℝ) - 2 / ((m : ℝ) + 5) = ((m : ℝ) + 3) / ((m : ℝ) + 5) := by
        field_simp; ring
      unfold Small at ly
      rw [eN, not_lt, lam1] at ly
      have e : (y : ℝ) * (8 / (((m : ℝ) + 5) * (m * ((m : ℝ) + 2))))
          = (8 * y / (m * ((m : ℝ) + 2))) / ((m : ℝ) + 5) := by field_simp
      rw [e, div_le_div_iff_of_pos_right hN, le_div_iff₀ (by positivity)] at ly
      linear_combination ly
    have wub : (w : ℝ) * (2 * m) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) := by
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      rcases h3 with h | h
      · have e : ((m : ℝ) + 5) * w * dl3 = 2 * w / (((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
          rw [hdl3]; field_simp
        rw [e, div_lt_one (by positivity)] at h
        have h4 := mul_le_mul_of_nonneg_left h.le (show (0:ℝ) ≤ m by positivity)
        have h5 : (m : ℝ) * (((m : ℝ) + 3) * ((m : ℝ) + 4))
            ≤ ((m : ℝ) + 2) * (((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have e : ((m : ℝ) + 5) * w * (dr3 - 2 * (dl3 + dr3) / ((m : ℝ) + 3))
            = 2 * m * w / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
          rw [lam3, hdr3]; field_simp; ring
        rw [e, div_lt_one (by positivity)] at h
        linarith
    have wx : w = x := by
      rcases hw with h | h
      · exact h
      exfalso
      subst h
      have h4 := mul_le_mul_of_nonneg_right ylarge (show (0:ℝ) ≤ 2 * m by positivity)
      have h5 : 8 * (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4))
          < 2 * m * (m * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
        have h6 : 4 * ((m : ℝ) + 4) < m * m := by
          nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ) - 29 by linarith) hm0.le]
        have h7 := mul_lt_mul_of_pos_left h6
          (show (0:ℝ) < 2 * (((m : ℝ) + 2) * ((m : ℝ) + 3)) by positivity)
        linear_combination h7
      linarith
    rw [wx] at d3
    have h := pair_lcm (a := m + 1) (b := m + 3) (by omega) x0 d1 d3
    have e : m + 3 - (m + 1) = 2 := by omega
    rw [e] at h
    omega
  by_cases sa : Small m a (dl1 + dr1) <;> by_cases sb : Small m b (dl1 + dr1)
  · obtain ⟨w, hw, hd, h⟩ := both_small hm P1 a0 b0 sa sb cov1
    have wb : m * (m + 3) < 4 * w := by rcases hw with rfl | rfl <;> assumption
    refine big w wb hd ?_
    rcases h with h | h
    · exact h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left P1.le (by positivity)) h
  · exact step1 a b a0 b0 ha sa sb cov1 cov3
  · exact step1 b a b0 a0 hb sb sa (fun t p q => (cov1 t p q).symm)
      (fun t p q => (cov3 t p q).symm)
  · exact both_large hm P1 a0 b0 sa sb cov1

/-! ### Assembly -/

/-- **Two big speeds.** -/
theorem two_big {m s1 s2 a b : ℕ} (hm : 29 ≤ m) (h1 : m + 1 ≤ s1) (h2 : m + 1 ≤ s2)
    (T1 : 4 * s1 ≤ m * (m + 3)) (T2 : 4 * s2 ≤ m * (m + 3))
    (ha : m * (m + 3) < 4 * a) (hb : m * (m + 3) < 4 * b) : Wit4 m [s1, s2, a, b] := by
  rcases le_or_gt (m + 6) s1 with c1 | c1
  · exact two_big_far hm c1 h2 T1 T2 ha hb
  rcases le_or_gt (m + 6) s2 with c2 | c2
  · exact (two_big_far hm c2 h1 T2 T1 ha hb).perm (List.Perm.swap _ _ _)
  obtain ⟨e1, rfl⟩ : ∃ e, s1 = m + e := ⟨s1 - m, by omega⟩
  obtain ⟨e2, rfl⟩ : ∃ e, s2 = m + e := ⟨s2 - m, by omega⟩
  by_cases h : (e1 = 2 ∧ e2 = 4) ∨ (e1 = 4 ∧ e2 = 2)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two_big_tiling hm ha hb
    · exact (two_big_tiling hm ha hb).perm (List.Perm.swap _ _ _)
  · exact two_big_wide hm (by omega) (by omega) (by omega) (by omega) h ha hb

/-- Four speeds `≥ m+1`, `m ≥ 29`, in any order. -/
theorem wit4_large {m : ℕ} (hm : 29 ≤ m) (ws : List ℕ) (hlen : ws.length = 4)
    (hge : ∀ w ∈ ws, m + 1 ≤ w) : Wit4 m ws := by
  set p : ℕ → Bool := fun w => decide (4 * w ≤ m * (m + 3)) with hp
  have perm : (ws.filter p ++ ws.filter (fun w => !p w)).Perm ws := List.filter_append_perm p ws
  refine Wit4.perm ?_ perm
  have S : ∀ w ∈ ws.filter p, m + 1 ≤ w ∧ 4 * w ≤ m * (m + 3) := by
    intro w hw
    rw [List.mem_filter] at hw
    exact ⟨hge w hw.1, by simpa [hp] using hw.2⟩
  have B : ∀ w ∈ ws.filter (fun w => !p w), m * (m + 3) < 4 * w := by
    intro w hw
    rw [List.mem_filter] at hw
    simpa [hp] using hw.2
  have hl : (ws.filter p).length + (ws.filter (fun w => !p w)).length = 4 := by
    have := perm.length_eq
    rw [List.length_append, hlen] at this
    exact this
  generalize ws.filter p = s at S hl ⊢
  generalize ws.filter (fun w => !p w) = g at B hl ⊢
  have P : ∀ w, m + 1 ≤ w → 0 < w := fun w h => by omega
  rcases s with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, st⟩⟩⟩⟩⟩ <;>
    rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, gt⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hl <;> try omega
  ·
    exact four_big hm (B a (by simp)) (B b (by simp)) (B c (by simp)) (B d (by simp))
  ·
    exact three_big hm (S s1 (by simp)).1 (S s1 (by simp)).2 (B a (by simp)) (B b (by simp))
      (B c (by simp))
  ·
    exact two_big hm (S s1 (by simp)).1 (S s2 (by simp)).1 (S s1 (by simp)).2
      (S s2 (by simp)).2 (B a (by simp)) (B b (by simp))
  ·
    exact one_big hm (P _ (S s1 (by simp)).1) (P _ (S s2 (by simp)).1)
      (P _ (S s3 (by simp)).1) (S s1 (by simp)).2 (S s2 (by simp)).2 (S s3 (by simp)).2
      (B a (by simp))
  ·
    -- four simple speeds: four of them cover at most four of the five pivots
    have key : ∃ i : Fin 5, ∀ s ∈ [s1, s2, s3, s4], ¬ (m + (i.val + 1)) ∣ s := by
      obtain ⟨c1, n1, _⟩ := cover_data m s1 (P _ (S s1 (by simp)).1) (S s1 (by simp)).2
      obtain ⟨c2, n2, _⟩ := cover_data m s2 (P _ (S s2 (by simp)).1) (S s2 (by simp)).2
      obtain ⟨c3, n3, _⟩ := cover_data m s3 (P _ (S s3 (by simp)).1) (S s3 (by simp)).2
      obtain ⟨c4, n4, _⟩ := cover_data m s4 (P _ (S s4 (by simp)).1) (S s4 (by simp)).2
      obtain ⟨i, a1, a2, a3, a4⟩ := skel4 c1 c2 c3 c4
      refine ⟨i, fun s hs => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      exacts [n1 i a1, n2 i a2, n3 i a3, n4 i a4]
    obtain ⟨i, hi⟩ := key
    have hi5 := i.isLt
    rw [List.append_nil]
    exact ⟨_, pivot4_mem (j := i.val + 1) (by omega) (by omega) (by omega),
      fun w hw => pivot4_good (by omega) (by omega) (hi w hw)⟩

/-- **J(4) for `m ≥ 29`.** -/
theorem J4_large : J4Large := by
  intro m hm a b c d ha hb hc hd
  have W := wit4_large hm [max a (m + 1), max b (m + 1), max c (m + 1), max d (m + 1)] rfl (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact le_max_right _ _)
  obtain ⟨t, hI, hg⟩ := W
  have back : ∀ w, 0 < w → Good (m + 5) (((max w (m + 1) : ℕ) : ℝ) * t) →
      1 / ((m : ℝ) + 5) ≤ nearestIntDist ((w : ℝ) * t) := by
    intro w hw g
    have g' : Good (m + 5) ((w : ℝ) * t) := by
      rcases le_or_gt w m with h | h
      · have eN : ((m + 4 + 1 : ℕ) : ℝ) = (m : ℝ) + 5 := by push_cast; ring
        have e4 : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
        have eD : ((m * (m + 4 + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 5) := by
          push_cast; ring
        exact lemma1k (k := 4) (m := m) (j := w) (by omega) (by omega) hw h (t := t)
          (by rw [eN]; exact hI.1) (by rw [e4, eD]; exact hI.2)
      · rwa [max_eq_left (by omega : m + 1 ≤ w)] at g
    have := le_nid_of_good (by omega : 0 < m + 5) g'
    rwa [cast5] at this
  exact ⟨t, hI.1, hI.2, back a ha (hg _ (by simp)), back b hb (hg _ (by simp)),
    back c hc (hg _ (by simp)), back d hd (hg _ (by simp))⟩

/-- **J(4)**: for every `m ≥ 4` and all positive integers `a, b, c, d` there is
`t ∈ [1/(m+5), (m+4)/(m(m+5))]` with `‖at‖, ‖bt‖, ‖ct‖, ‖dt‖ ≥ 1/(m+5)`. No hypotheses. -/
theorem J4 : J4Statement := J4_of_large J4_large

/-- `ML ≥ 1/(m+5)` for the speed vector `(1, …, m, a, b, c, d)`, every `m ≥ 4`. -/
theorem ML_speeds4 {m a b c d : ℕ} (hm : 4 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 1 / ((m : ℝ) + 5) ≤ ML (speeds4 m a b c d) :=
  ML4_of_large J4_large hm ha hb hc hd

/-- `ML ≥ 1/(m+5)` for every vector with entries in `[1,m] ∪ {a,b,c,d}`, every `m ≥ 4`. -/
theorem ML4_ge {n : ℕ} (v : Fin (n + 1) → ℤ) {m a b c d : ℕ} (hm : 4 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ v i = a ∨ v i = b ∨ v i = c ∨ v i = d) :
    1 / ((m : ℝ) + 5) ≤ ML v :=
  ML_ge_of_J4At v (by omega) (J4 m hm a b c d ha hb hc hd) hv

/-- Non-vacuity in the hand range. -/
theorem J4_instance_large : J4At 1000 1002 1004 300001 500000 :=
  J4 1000 (by omega) 1002 1004 300001 500000 (by omega) (by omega) (by omega) (by omega)

end LRSpectrumFull.J45
