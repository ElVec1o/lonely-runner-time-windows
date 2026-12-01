/- **J(1) and J(2)**, from the kernel-checked J(3): the step `J(k+1, m-1) ⇒ J(k, m)` for
`m ≥ k+2`, and four small cases `(k,m) = (2,2), (2,3), (1,1), (1,2)` by hand. -/
import LRSpectrumFull.J9.AllK
import LRSpectrumFull.J3.Main

namespace LRSpectrumFull.J12

open LRSpectrumFull.J9 LRSpectrumFull.J3

/-- `JAt` from a point of the window at which every speed is good, `N = m+k+1`. -/
theorem JAt_of_good {k m N : ℕ} (hN : N = m + k + 1) {w : Fin k → ℕ} {t : ℝ}
    (h1 : 1 / (N : ℝ) ≤ t) (h2 : t ≤ ((N : ℝ) - 1) / ((m : ℝ) * N))
    (g : ∀ i, Good N ((w i : ℝ) * t)) : JAt k m w := by
  have e : (N : ℝ) = (m : ℝ) + k + 1 := by rw [hN]; push_cast; ring
  refine ⟨t, ?_, ?_, fun i => ?_⟩
  · rwa [← e]
  · have e' : (m : ℝ) + k = (N : ℝ) - 1 := by rw [e]; ring
    rwa [← e, e']
  · rw [← e]
    exact le_nid_of_good (by omega) (g i)

/-- A speed not divisible by `q ≤ N` is good at the pivot `1/q`. -/
theorem good_pivot {N q w : ℕ} (hq : 0 < q) (hqN : q ≤ N) (h : ¬ q ∣ w) :
    Good N ((w : ℝ) * (1 / (q : ℝ))) := by
  rw [mul_one_div]
  have hr : 0 < w % q := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
  have hrq : w % q < q := Nat.mod_lt _ hq
  have ew := Nat.div_add_mod w q
  generalize hz : w / q = z at ew
  generalize w % q = r at ew hr hrq
  refine good_of_nat (z := z) (by omega) hq ?_ ?_
  · have a : q ≤ r * N := le_trans hqN (Nat.le_mul_of_pos_left N hr)
    rw [← ew]; nlinarith
  · have a : q ≤ (q - r) * N := le_trans hqN (Nat.le_mul_of_pos_left N (by omega))
    obtain ⟨d, hd⟩ : ∃ d, q = r + d := ⟨q - r, by omega⟩
    have e : q - r = d := by omega
    rw [e] at a
    have b : (z + 1) * N * q = z * q * N + r * N + d * N := by
      rw [hd]; ring
    rw [b, ← ew]; nlinarith

/-- The pivot `1/q`, `m < q ≤ N = m+k+1`, gives `JAt` if `q` divides no speed. -/
theorem JAt_of_pivot {k m q : ℕ} (hm : 0 < m) (hmq : m < q) (hq : q ≤ m + k + 1)
    {w : Fin k → ℕ} (h : ∀ i, ¬ q ∣ w i) : JAt k m w := by
  have hq0 : 0 < q := by omega
  refine JAt_of_good (N := m + k + 1) (t := 1 / (q : ℝ)) rfl ?_ ?_
    (fun i => good_pivot hq0 hq (h i))
  · exact one_div_le_one_div_of_le (by exact_mod_cast hq0) (by exact_mod_cast hq)
  · have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hNr : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k + 1)
    have hmq' : (m : ℝ) + 1 ≤ q := by exact_mod_cast hmq
    have hq' : (q : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by exact_mod_cast hq
    rw [div_le_div_iff₀ hqr (mul_pos hmr hNr)]
    nlinarith

/-- **Monotonicity**: `J(k+1, m-1)` implies `J(k, m)` for `m ≥ k+2` (same `N = m+k+1`). -/
theorem JAt_step {k m : ℕ} (hmk : k + 2 ≤ m)
    (H : ∀ w' : Fin (k + 1) → ℕ, (∀ i, 0 < w' i) → JAt (k + 1) (m - 1) w')
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) : JAt k m w := by
  have hm0 : 0 < m := by omega
  obtain ⟨t, h1, h2, g⟩ := H (Fin.snoc w m) (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact hm0
    · rw [Fin.snoc_castSucc]; exact hw j)
  have em : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have eN : (m : ℝ) - 1 + ((k + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + k + 1 := by push_cast; ring
  have eN' : (m : ℝ) - 1 + ((k + 1 : ℕ) : ℝ) = (m : ℝ) + k := by push_cast; ring
  rw [em, eN] at h1
  rw [em, eN, eN'] at h2
  have gm : 1 / ((m : ℝ) + k + 1) ≤ nearestIntDist ((m : ℝ) * t) := by
    have := g (Fin.last k)
    rwa [Fin.snoc_last, em, eN] at this
  have gw : ∀ i, 1 / ((m : ℝ) + k + 1) ≤ nearestIntDist ((w i : ℝ) * t) := by
    intro i
    have := g i.castSucc
    rwa [Fin.snoc_castSucc, em, eN] at this
  have hmr : (k : ℝ) + 2 ≤ m := by exact_mod_cast hmk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmp : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hNp : (0 : ℝ) < (m : ℝ) + k + 1 := by linarith
  by_cases c : t ≤ ((m : ℝ) + k) / ((m : ℝ) * ((m : ℝ) + k + 1))
  · exact ⟨t, h1, c, gw⟩
  have c' : (m : ℝ) + k < t * ((m : ℝ) * ((m : ℝ) + k + 1)) :=
    (div_lt_iff₀ (mul_pos hmp hNp)).1 (not_le.1 c)
  have h2' : t * (((m : ℝ) - 1) * ((m : ℝ) + k + 1)) ≤ (m : ℝ) + k :=
    (le_div_iff₀ (mul_pos hm1 hNp)).1 h2
  have hlow : (m : ℝ) + k + 2 ≤ (m : ℝ) * t * ((m : ℝ) + k + 1) := by
    by_contra hc
    have hc' := not_le.1 hc
    have a : ((1 : ℤ) : ℝ) - 1 / ((m : ℝ) + k + 1) < (m : ℝ) * t := by
      have e : ((1 : ℤ) : ℝ) - 1 / ((m : ℝ) + k + 1) = ((m : ℝ) + k) / ((m : ℝ) + k + 1) := by
        rw [Int.cast_one]; field_simp; ring
      rw [e, div_lt_iff₀ hNp]; linarith
    have b : (m : ℝ) * t < ((1 : ℤ) : ℝ) + 1 / ((m : ℝ) + k + 1) := by
      have e : ((1 : ℤ) : ℝ) + 1 / ((m : ℝ) + k + 1)
          = ((m : ℝ) + k + 2) / ((m : ℝ) + k + 1) := by
        rw [Int.cast_one]; field_simp; ring
      rw [e, lt_div_iff₀ hNp]; linarith
    have half : 1 / ((m : ℝ) + k + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    exact absurd gm (not_le.2 (nid_lt_near 1 half a b))
  -- only possible at the endpoint `m = k+2`, `t = 2/N`
  have hle : (m : ℝ) ≤ k + 2 := by
    have a := mul_le_mul_of_nonneg_right hlow hm1.le
    have b := mul_le_mul_of_nonneg_left h2' hmp.le
    nlinarith
  have emk : m = k + 2 := by
    have : m ≤ k + 2 := by exact_mod_cast hle
    omega
  have emkr : (m : ℝ) = k + 2 := by rw [emk]; push_cast; ring
  have ht : t * ((m : ℝ) + k + 1) = 2 := by
    have a : t * ((m : ℝ) + k + 1) ≤ 2 := by
      refine le_of_mul_le_mul_right (a := (m : ℝ) - 1) ?_ hm1
      have e : t * ((m : ℝ) + k + 1) * ((m : ℝ) - 1)
          = t * (((m : ℝ) - 1) * ((m : ℝ) + k + 1)) := by ring
      rw [e]; linarith
    have b : 2 ≤ t * ((m : ℝ) + k + 1) := by
      refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ hmp
      have e : (m : ℝ) * (t * ((m : ℝ) + k + 1)) = (m : ℝ) * t * ((m : ℝ) + k + 1) := by ring
      rw [e]; linarith
    linarith
  refine JAt_of_pivot (q := m + k + 1) hm0 (by omega) le_rfl (fun i hd => ?_)
  obtain ⟨d, hd⟩ := hd
  have e : (w i : ℝ) * t = ((2 * d : ℤ) : ℝ) := by
    rw [hd]; push_cast
    linear_combination (d : ℝ) * ht
  have z : nearestIntDist ((w i : ℝ) * t) = 0 := by
    rw [e]
    have := nearestIntDist_add_int 0 (2 * d : ℤ)
    rw [zero_add] at this
    rw [this]; simp [nearestIntDist]
  have p := gw i
  rw [z] at p
  exact absurd p (not_le.2 (by positivity))

/-- A closed interval of length `≥ 2/(N a)` contains a point at which speed `a` is good. -/
theorem good_hit {N a : ℕ} (hN : 2 ≤ N) (ha : 0 < a) {u v : ℝ}
    (huv : 2 / (N : ℝ) ≤ (a : ℝ) * v - (a : ℝ) * u) :
    ∃ t : ℝ, u ≤ t ∧ t ≤ v ∧ Good N ((a : ℝ) * t) := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have half : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN2
  have two : 2 / (N : ℝ) = 1 / N + 1 / N := by ring
  have key : ∀ y : ℝ, (a : ℝ) * u ≤ y → y ≤ (a : ℝ) * v → Good N y →
      ∃ t : ℝ, u ≤ t ∧ t ≤ v ∧ Good N ((a : ℝ) * t) := by
    intro y y1 y2 g
    have e : (a : ℝ) * (y / a) = y := by field_simp
    refine ⟨y / a, ?_, ?_, by rwa [e]⟩
    · rw [le_div_iff₀ har, mul_comm]; exact y1
    · rw [div_le_iff₀ har, mul_comm v]; exact y2
  have f1 := Int.floor_le ((a : ℝ) * u)
  have f2 := Int.lt_floor_add_one ((a : ℝ) * u)
  generalize ⌊(a : ℝ) * u⌋ = z at f1 f2
  by_cases c1 : (a : ℝ) * u < z + 1 / N
  · refine key (z + 1 / N) c1.le (by linarith) ⟨z, le_rfl, by linarith⟩
  by_cases c2 : (a : ℝ) * u ≤ z + 1 - 1 / N
  · exact key _ le_rfl (by linarith) ⟨z, not_lt.1 c1, c2⟩
  have c2' := not_le.1 c2
  refine key (z + 1 + 1 / N) (by linarith) (by linarith) ⟨z + 1, ?_, ?_⟩
  · push_cast; exact le_rfl
  · push_cast; linarith

/-- Two speeds: if `b` is good on all of `[u,v]` (inside the window) and `a` is at least `A`
with `v - u ≥ 2/(N A)`, then there is a common good point. -/
theorem two_of_interval {m a b A : ℕ} {u v : ℝ} (hA : 0 < A) (hAa : A ≤ a)
    (hlo : 1 / ((m + 3 : ℕ) : ℝ) ≤ u)
    (hhi : v ≤ (((m + 3 : ℕ) : ℝ) - 1) / ((m : ℝ) * ((m + 3 : ℕ) : ℝ)))
    (hlen : 2 / ((m + 3 : ℕ) : ℝ) ≤ (A : ℝ) * (v - u))
    (hb : ∀ t, u ≤ t → t ≤ v → Good (m + 3) ((b : ℝ) * t))
    (w : Fin 2 → ℕ) (hw : (w 0 = a ∧ w 1 = b) ∨ (w 0 = b ∧ w 1 = a)) : JAt 2 m w := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hAar : (A : ℝ) ≤ a := by exact_mod_cast hAa
  have hpos : (0 : ℝ) < 2 / ((m + 3 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 3)
    positivity
  have hvu : 0 ≤ v - u := by
    by_contra h
    have : (A : ℝ) * (v - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAr.le (not_le.1 h).le
    linarith
  obtain ⟨t, t1, t2, ga⟩ := good_hit (N := m + 3) (a := a) (u := u) (v := v) (by omega)
    (by omega) (by
      have := mul_le_mul_of_nonneg_right hAar hvu
      rw [← mul_sub]; linarith)
  have gb := hb t t1 t2
  refine JAt_of_good (N := m + 3) (t := t) rfl (le_trans hlo t1) (le_trans t2 hhi) ?_
  rw [Fin.forall_fin_two]
  rcases hw with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
  · exact ⟨ga, gb⟩
  · exact ⟨gb, ga⟩

/-- If `m (2N-3) ≤ k b`, a whole good interval of speed `b` lies in the window. -/
theorem exists_block {k m N b : ℕ} (hN : N = m + k + 1) (hb : m * (2 * N - 3) ≤ k * b)
    (hb1 : 1 ≤ b) (hN2 : 2 ≤ N) : ∃ z : ℕ, b ≤ N * z + 1 ∧ m * (N * z + N - 1) ≤ (N - 1) * b := by
  have hN0 : 0 < N := by omega
  refine ⟨(b + N - 2) / N, ?_⟩
  have e := Nat.div_add_mod (b + N - 2) N
  have r := Nat.mod_lt (b + N - 2) hN0
  generalize N * ((b + N - 2) / N) = P at e ⊢
  generalize (b + N - 2) % N = s at e r
  refine ⟨by omega, ?_⟩
  have a : P + N - 1 ≤ b + (2 * N - 3) := by omega
  have c : N - 1 = m + k := by omega
  calc m * (P + N - 1) ≤ m * (b + (2 * N - 3)) := Nat.mul_le_mul_left _ a
    _ = m * b + m * (2 * N - 3) := by ring
    _ ≤ m * b + k * b := Nat.add_le_add_left hb _
    _ = (N - 1) * b := by rw [c]; ring

/-- Real form of `exists_block`: endpoints of the block and their properties. -/
theorem block_real {m N b z : ℕ} (hm : 0 < m) (hN : 2 ≤ N) (hb : 0 < b)
    (h1 : b ≤ N * z + 1) (h2 : m * (N * z + N - 1) ≤ (N - 1) * b) :
    1 / (N : ℝ) ≤ ((N : ℝ) * z + 1) / ((N : ℝ) * b) ∧
    ((N : ℝ) * z + N - 1) / ((N : ℝ) * b) ≤ ((N : ℝ) - 1) / ((m : ℝ) * N) ∧
    ∀ t : ℝ, ((N : ℝ) * z + 1) / ((N : ℝ) * b) ≤ t →
      t ≤ ((N : ℝ) * z + N - 1) / ((N : ℝ) * b) → Good N ((b : ℝ) * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1r : (b : ℝ) ≤ (N : ℝ) * z + 1 := by exact_mod_cast h1
  have h2r : (m : ℝ) * ((N : ℝ) * z + N - 1) ≤ ((N : ℝ) - 1) * b := by
    have : ((m * (N * z + N - 1) : ℕ) : ℝ) ≤ (((N - 1) * b : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N * z + N),
      Nat.cast_sub (by omega : 1 ≤ N)] at this
    push_cast at this
    linarith
  refine ⟨?_, ?_, fun t t1 t2 => ?_⟩
  · rw [div_le_div_iff₀ hNr (mul_pos hNr hbr)]
    nlinarith [mul_le_mul_of_nonneg_left h1r hNr.le]
  · rw [div_le_div_iff₀ (mul_pos hNr hbr) (mul_pos hmr hNr)]
    nlinarith [mul_le_mul_of_nonneg_left h2r hNr.le]
  · rw [div_le_iff₀ (mul_pos hNr hbr)] at t1
    rw [le_div_iff₀ (mul_pos hNr hbr)] at t2
    refine ⟨(z : ℤ), ?_, ?_⟩
    · have e : ((z : ℤ) : ℝ) + 1 / (N : ℝ) = ((N : ℝ) * z + 1) / N := by
        rw [Int.cast_natCast]; field_simp
      rw [e, div_le_iff₀ hNr]; linarith
    · have e : ((z : ℤ) : ℝ) + 1 - 1 / (N : ℝ) = ((N : ℝ) * z + N - 1) / N := by
        rw [Int.cast_natCast]; field_simp
      rw [e, le_div_iff₀ hNr]; linarith

/-- Two speeds `b ≤ a`, the smaller having a whole good interval in the window. -/
theorem two_of_block {m a b z : ℕ} (hm : 0 < m) (hb : 0 < b) (hba : b ≤ a)
    (h1 : b ≤ (m + 3) * z + 1) (h2 : m * ((m + 3) * z + (m + 3) - 1) ≤ ((m + 3) - 1) * b)
    (w : Fin 2 → ℕ) (hw : (w 0 = a ∧ w 1 = b) ∨ (w 0 = b ∧ w 1 = a)) : JAt 2 m w := by
  obtain ⟨p1, p2, p3⟩ := block_real (N := m + 3) hm (by omega) hb h1 h2
  refine two_of_interval (A := b) hb hba p1 p2 ?_ p3 w hw
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hNr : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 3)
  have h4 : (4 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 3)
  have e : (b : ℝ) * ((((m + 3 : ℕ) : ℝ) * z + ((m + 3 : ℕ) : ℝ) - 1) / (((m + 3 : ℕ) : ℝ) * b)
      - (((m + 3 : ℕ) : ℝ) * z + 1) / (((m + 3 : ℕ) : ℝ) * b))
      = (((m + 3 : ℕ) : ℝ) - 2) / ((m + 3 : ℕ) : ℝ) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hNr.le

/-- Explicit interval for a small speed `b` (the other speed being `≥ 12`):
`[p/q, r/s]` inside the window, `b t ∈ [z + 1/N, z + 1 - 1/N]` on it. -/
theorem two_small {m a b z : ℕ} (u v : ℝ) (ha : 12 ≤ a)
    (hlo : 1 / ((m : ℝ) + 3) ≤ u)
    (hhi : v ≤ ((m : ℝ) + 3 - 1) / ((m : ℝ) * ((m : ℝ) + 3)))
    (hlen : 2 / ((m : ℝ) + 3) ≤ 12 * (v - u))
    (g1 : (z : ℝ) + 1 / ((m : ℝ) + 3) ≤ (b : ℝ) * u)
    (g2 : (b : ℝ) * v ≤ z + 1 - 1 / ((m : ℝ) + 3))
    (w : Fin 2 → ℕ) (hw : (w 0 = a ∧ w 1 = b) ∨ (w 0 = b ∧ w 1 = a)) : JAt 2 m w := by
  have e : ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
  refine two_of_interval (A := 12) (u := u) (v := v) (by omega) ha (by rwa [e]) (by rwa [e])
    (by rw [e]; exact_mod_cast hlen) (fun t t1 t2 => ?_) w hw
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [e, Int.cast_natCast]
    exact le_trans g1 (mul_le_mul_of_nonneg_left t1 hb0)
  · rw [e, Int.cast_natCast]
    exact le_trans (mul_le_mul_of_nonneg_left t2 hb0) g2

/-- **J(2, 2)** when one speed is `≥ 12`. -/
theorem two_two_aux {a b : ℕ} (ha : 12 ≤ a) (hb : 0 < b)
    (w : Fin 2 → ℕ) (hw : (w 0 = a ∧ w 1 = b) ∨ (w 0 = b ∧ w 1 = a)) : JAt 2 2 w := by
  by_cases big : 7 ≤ b
  · rcases le_total b a with h | h
    · obtain ⟨z, z1, z2⟩ := exists_block (k := 2) (m := 2) (N := 5) (b := b) rfl
        (by omega) (by omega) (by omega)
      exact two_of_block (z := z) (by omega) hb h z1 z2 w hw
    · obtain ⟨z, z1, z2⟩ := exists_block (k := 2) (m := 2) (N := 5) (b := a) rfl
        (by omega) (by omega) (by omega)
      exact two_of_block (z := z) (by omega) (by omega) h z1 z2 w hw.symm
  · have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact two_small (z := 0) (1/5) (2/5) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 0) (1/5) (2/5) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 0) (1/5) (4/15) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (3/10) (2/5) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (6/25) (9/25) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (1/5) (3/10) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw

/-- **J(2, 3)** when one speed is `≥ 12`. -/
theorem two_three_aux {a b : ℕ} (ha : 12 ≤ a) (hb : 0 < b)
    (w : Fin 2 → ℕ) (hw : (w 0 = a ∧ w 1 = b) ∨ (w 0 = b ∧ w 1 = a)) : JAt 2 3 w := by
  by_cases big : 14 ≤ b
  · rcases le_total b a with h | h
    · obtain ⟨z, z1, z2⟩ := exists_block (k := 2) (m := 3) (N := 6) (b := b) rfl
        (by omega) (by omega) (by omega)
      exact two_of_block (z := z) (by omega) hb h z1 z2 w hw
    · by_cases big' : 14 ≤ a
      · obtain ⟨z, z1, z2⟩ := exists_block (k := 2) (m := 3) (N := 6) (b := a) rfl
          (by omega) (by omega) (by omega)
        exact two_of_block (z := z) (by omega) (by omega) h z1 z2 w hw.symm
      · have : a = 12 ∨ a = 13 := by omega
        rcases this with rfl | rfl
        · exact two_of_block (z := 2) (by omega) (by omega) h (by omega) (by omega) w hw.symm
        · exact two_of_block (z := 2) (by omega) (by omega) h (by omega) (by omega) w hw.symm
  · have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨
        b = 11 ∨ b = 12 ∨ b = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact two_small (z := 0) (1/6) (5/18) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 0) (1/6) (5/18) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 0) (1/6) (5/18) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 0) (1/6) (5/24) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (7/30) (5/18) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (7/36) (5/18) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (1/6) (11/42) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (1/6) (11/48) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 1) (1/6) (11/54) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 2) (13/60) (5/18) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 2) (13/66) (17/66) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 2) (13/72) (17/72) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw
    · exact two_small (z := 2) (1/6) (17/78) ha (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) w hw

theorem ge12 {p q x : ℕ} (hx : 0 < x) (hp : p ∣ x) (hq : q ∣ x) (h : 12 ≤ Nat.lcm p q) :
    12 ≤ x := le_trans h (Nat.le_of_dvd hx (Nat.lcm_dvd hp hq))

/-- Three pivots, two speeds: either a pivot is free or one speed takes two pivots. -/
theorem two_pivots {m p q r : ℕ} (hm : 0 < m) (hp : m < p ∧ p ≤ m + 3)
    (hq : m < q ∧ q ≤ m + 3) (hr : m < r ∧ r ≤ m + 3)
    (l1 : 12 ≤ Nat.lcm p q) (l2 : 12 ≤ Nat.lcm p r) (l3 : 12 ≤ Nat.lcm q r)
    (w : Fin 2 → ℕ) (hw : ∀ i, 0 < w i)
    (H : ∀ a b : ℕ, 12 ≤ a → 0 < b →
      (w 0 = a ∧ w 1 = b) ∨ (w 0 = b ∧ w 1 = a) → JAt 2 m w) : JAt 2 m w := by
  have piv : ∀ s, m < s ∧ s ≤ m + 3 → ¬ s ∣ w 0 → ¬ s ∣ w 1 → JAt 2 m w := by
    intro s hs n0 n1
    exact JAt_of_pivot (q := s) hm hs.1 hs.2 (Fin.forall_fin_two.2 ⟨n0, n1⟩)
  have h0 := hw 0
  have h1 := hw 1
  have A0 : 12 ≤ w 0 → JAt 2 m w := fun c => H _ _ c h1 (Or.inl ⟨rfl, rfl⟩)
  have A1 : 12 ≤ w 1 → JAt 2 m w := fun c => H _ _ c h0 (Or.inr ⟨rfl, rfl⟩)
  have occ : ∀ s, m < s ∧ s ≤ m + 3 → ¬ JAt 2 m w → s ∣ w 0 ∨ s ∣ w 1 := by
    intro s hs n
    by_contra c
    rw [not_or] at c
    exact n (piv s hs c.1 c.2)
  by_contra n
  rcases occ p hp n with a | a <;> rcases occ q hq n with b | b <;>
    rcases occ r hr n with c | c
  · exact n (A0 (ge12 h0 a b l1))
  · exact n (A0 (ge12 h0 a b l1))
  · exact n (A0 (ge12 h0 a c l2))
  · exact n (A1 (ge12 h1 b c l3))
  · exact n (A0 (ge12 h0 b c l3))
  · exact n (A1 (ge12 h1 a c l2))
  · exact n (A1 (ge12 h1 a b l1))
  · exact n (A1 (ge12 h1 a b l1))

theorem JAt_two_two (w : Fin 2 → ℕ) (hw : ∀ i, 0 < w i) : JAt 2 2 w :=
  two_pivots (p := 3) (q := 4) (r := 5) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) w hw (fun _ _ ha hb h => two_two_aux ha hb w h)

theorem JAt_two_three (w : Fin 2 → ℕ) (hw : ∀ i, 0 < w i) : JAt 2 3 w :=
  two_pivots (p := 4) (q := 5) (r := 6) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) w hw (fun _ _ ha hb h => two_three_aux ha hb w h)

/-- One speed, `m = 1, 2`. -/
theorem JAt_one_small {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 2) (w : Fin 1 → ℕ) (hw : ∀ i, 0 < w i) :
    JAt 1 m w := by
  have piv : ∀ s, m < s → s ≤ m + 2 → ¬ s ∣ w 0 → JAt 1 m w := by
    intro s s1 s2 n
    exact JAt_of_pivot (q := s) (by omega) s1 s2 (Fin.forall_fin_one.2 n)
  by_cases a : (m + 1) ∣ w 0
  swap
  · exact piv _ (by omega) (by omega) a
  by_cases b : (m + 2) ∣ w 0
  swap
  · exact piv _ (by omega) (by omega) b
  have big : m * (2 * (m + 2) - 3) ≤ 1 * w 0 := by
    have hco : Nat.Coprime (m + 1) (m + 2) := by
      show Nat.Coprime (m + 1) (m + 1 + 1)
      simp
    have := Nat.le_of_dvd (hw 0) (hco.mul_dvd_of_dvd_of_dvd a b)
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl <;> omega
  obtain ⟨z, z1, z2⟩ := exists_block (k := 1) (m := m) (N := m + 2) (b := w 0) rfl big (hw 0) (by omega)
  obtain ⟨p1, p2, p3⟩ := block_real (N := m + 2) (by omega) (by omega) (hw 0) z1 z2
  have hbr : (0 : ℝ) < w 0 := by exact_mod_cast hw 0
  have hNr : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2)
  have h2N : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
  have uv : (((m + 2 : ℕ) : ℝ) * z + 1) / (((m + 2 : ℕ) : ℝ) * w 0)
      ≤ (((m + 2 : ℕ) : ℝ) * z + ((m + 2 : ℕ) : ℝ) - 1) / (((m + 2 : ℕ) : ℝ) * w 0) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hNr hbr).le
  refine JAt_of_good (N := m + 2) rfl p1 (le_trans uv p2) (Fin.forall_fin_one.2 ?_)
  exact p3 _ le_rfl uv

/-- **J(2)**, no hypotheses. -/
theorem JStatement_two : JStatement 2 := by
  intro m hm w hw
  by_cases h4 : 4 ≤ m
  · refine JAt_step (k := 2) h4 (fun w' hw' => ?_) w hw
    exact JStatement_three_iff.2 J3.J3 (m - 1) (by omega) w' hw'
  have : m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl
  · exact JAt_two_two w hw
  · exact JAt_two_three w hw

/-- **J(1)**, no hypotheses. -/
theorem JStatement_one : JStatement 1 := by
  intro m hm w hw
  by_cases h3 : 3 ≤ m
  · exact JAt_step (k := 1) h3 (fun w' hw' => JStatement_two (m - 1) (by omega) w' hw') w hw
  exact JAt_one_small hm (by omega) w hw

/-- Monotonicity at the level of statements (all `m ≥ k+2` of `J(k)` come from `J(k+1)`). -/
theorem JStatement_step {k : ℕ} (H : JStatement (k + 1)) :
    ∀ m : ℕ, k + 2 ≤ m → ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w :=
  fun m hm w hw => JAt_step hm (fun w' hw' => H (m - 1) (by omega) w' hw') w hw

end LRSpectrumFull.J12
