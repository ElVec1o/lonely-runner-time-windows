/- J(8), module 3, second part: Lemma `lem:holes` and Proposition `prop:nf`. -/
import LRSpectrumFull.J8.Normal

set_option autoImplicit false

namespace J8

open MeasureTheory Filter

structure Pre (N : ℕ) (V : Finset ℕ) : Prop where
  card : V.card ≤ 8
  cov : Covers N V
  std : ∀ v ∈ V, Std N v

def Pv (N : ℕ) (V : Finset ℕ) : Finset ℕ := (Finset.range 9).filter (fun a => N - a ∈ V)

def Hv (N : ℕ) (V : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 7).filter (fun a => 2 * N - 2 * a - 1 ∈ V)

theorem mem_Pv {N : ℕ} {V : Finset ℕ} {a : ℕ} : a ∈ Pv N V ↔ a ≤ 8 ∧ N - a ∈ V := by
  unfold Pv; rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem mem_Hv {N : ℕ} {V : Finset ℕ} {a : ℕ} :
    a ∈ Hv N V ↔ (1 ≤ a ∧ a ≤ 7) ∧ 2 * N - 2 * a - 1 ∈ V := by
  unfold Hv; rw [Finset.mem_filter, Finset.mem_Icc]

theorem big_gt (N v : ℕ) (hN : 297 ≤ N) (h : IsBig N v) : 2 * N < v := by
  unfold IsBig at h
  have a : 24 * (N - 2) ≤ (N - 9) * (N - 2) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Lemma `lem:holes`(a). -/
theorem seg_lemma (N : ℕ) (hN : 297 ≤ N) (V : Finset ℕ) (pre : Pre N V) (c : ℕ) (hc : c < 8) :
    c ∈ Pv N V ∨ c + 1 ∈ Pv N V ∨ c ∈ Hv N V := by
  classical
  by_contra no
  push Not at no
  obtain ⟨n1, n2, n3⟩ := no
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have cr : (c : ℝ) ≤ 7 := by exact_mod_cast (by omega : c ≤ 7)
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have d0 : (0 : ℝ) < (N : ℝ) - c := by linarith
  have d1 : (0 : ℝ) < (N : ℝ) - c - 1 := by linarith
  set lo : ℝ := 1 / ((N : ℝ) - c) with hlo
  set hi : ℝ := 1 / ((N : ℝ) - c - 1) with hhi
  have h9 : (0 : ℝ) < (N : ℝ) - 9 := by linarith
  set L : ℝ := 8 / (((N : ℝ) - 9) * N) with hL
  have L0 : 0 ≤ L := by rw [hL]; exact div_nonneg (by norm_num) (mul_nonneg h9.le h1.le)
  have win : window N = Set.Icc (1 / (N : ℝ)) (1 / (N : ℝ) + L) := by
    unfold window
    congr 1
    rw [hL]; field_simp; ring
  have sub : Set.Ioo lo hi ⊆
      ⋃ v ∈ V.filter (IsBig N), ({t | Bad N v t} ∩ Set.Icc (1 / (N : ℝ)) (1 / (N : ℝ) + L)) := by
    rintro t ⟨t1, t2⟩
    have tp : 0 < t := lt_trans (by rw [hlo]; exact one_div_pos.2 d0) t1
    set X : ℝ := (N : ℝ) - 1 / t with hX
    have a1 : (c : ℝ) < X := by
      have : 1 / t < (N : ℝ) - c := by
        have := one_div_lt_one_div_of_lt (by rw [hlo]; exact one_div_pos.2 d0) t1
        rwa [hlo, one_div_one_div] at this
      linarith
    have a2 : X < c + 1 := by
      have : (N : ℝ) - c - 1 < 1 / t := by
        have := one_div_lt_one_div_of_lt tp t2
        rwa [hhi, one_div_one_div] at this
      linarith
    have inx : InX N X := by
      refine ⟨by linarith, ?_⟩
      have : X * ((N : ℝ) - 1) ≤ 8 * ((N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have te : t = tX N X := by
      unfold tX; rw [hX, sub_sub_cancel, one_div_one_div]
    have tw : t ∈ window N := te ▸ tX_window N hN X inx
    obtain ⟨v, hv, bad⟩ := pre.cov t tw
    have vbig : IsBig N v := by
      rcases pre.std v hv with ⟨a, a8, rfl⟩ | ⟨a, a1', a7, rfl⟩ | h
      · exfalso
        have aP : a ∈ Pv N V := mem_Pv.2 ⟨a8, hv⟩
        rw [te, pivot_X N a hN a8 X inx] at bad
        have : a < c ∨ c + 1 < a := by
          have : a ≠ c := fun e => n1 (e ▸ aP)
          have : a ≠ c + 1 := fun e => n2 (e ▸ aP)
          omega
        rcases this with k | k
        · have : (a : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : a + 1 ≤ c)
          have := mul_le_mul_of_nonneg_left this h1.le
          have := mul_lt_mul_of_pos_right a1 (show (0 : ℝ) < (N : ℝ) + 1 by linarith)
          nlinarith [bad.2]
        · have : (c : ℝ) + 2 ≤ a := by exact_mod_cast (by omega : c + 2 ≤ a)
          have := mul_le_mul_of_nonneg_left this h1.le
          have := mul_lt_mul_of_pos_right a2 (show (0 : ℝ) < (N : ℝ) - 1 by linarith)
          nlinarith [bad.1]
      · exfalso
        have aH : a ∈ Hv N V := mem_Hv.2 ⟨⟨a1', a7⟩, hv⟩
        rw [te, half_X N a hN a1' a7 X inx] at bad
        have : a < c ∨ c < a := by
          have : a ≠ c := fun e => n3 (e ▸ aH)
          omega
        rcases this with k | k
        · have : (a : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : a + 1 ≤ c)
          have := mul_le_mul_of_nonneg_left this h1.le
          have := mul_lt_mul_of_pos_right a1 (show (0 : ℝ) < 2 * (N : ℝ) + 1 by linarith)
          nlinarith [bad.2]
        · have : (c : ℝ) + 1 ≤ a := by exact_mod_cast (by omega : c + 1 ≤ a)
          have := mul_le_mul_of_nonneg_left this h1.le
          have := mul_lt_mul_of_pos_right a2 (show (0 : ℝ) < 2 * (N : ℝ) - 1 by linarith)
          nlinarith [bad.1]
      · exact h
    refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hv, vbig⟩) ⟨bad, ?_⟩
    rw [← win]; exact tw
  have each : ∀ v ∈ V.filter (IsBig N),
      volume ({t | Bad N v t} ∩ Set.Icc (1 / (N : ℝ)) (1 / (N : ℝ) + L)) ≤
        ENNReal.ofReal (32 / (((N : ℝ) - 9) * (N : ℝ) ^ 2)) := by
    intro v hv
    have vb := (Finset.mem_filter.1 hv).2
    have v1 : 1 ≤ v := by
      have := big_gt N v hN vb; omega
    have vr : (0 : ℝ) < v := by exact_mod_cast v1
    refine (bad_measure N v (by omega) v1 _ L L0).trans (ENNReal.ofReal_le_ofReal ?_)
    have bb := bigR N v hN vb
    have s : 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * v) ≤ 16 / (((N : ℝ) - 9) * (N : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos h1 2) vr) (mul_pos h9 (pow_pos h1 2))]
      have := mul_le_mul_of_nonneg_left bb.le (show (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2 by positivity)
      nlinarith
    have f : 2 * L / N = 16 / (((N : ℝ) - 9) * (N : ℝ) ^ 2) := by
      rw [hL]; field_simp; ring
    have g : (32 : ℝ) / (((N : ℝ) - 9) * (N : ℝ) ^ 2)
        = 16 / (((N : ℝ) - 9) * (N : ℝ) ^ 2) + 16 / (((N : ℝ) - 9) * (N : ℝ) ^ 2) := by ring
    rw [f, g]; linarith
  have m := (measure_mono (μ := volume) sub).trans (measure_biUnion_finset_le _ _)
  have m2 := m.trans (Finset.sum_le_card_nsmul _ _ _ each)
  have card8 : (V.filter (IsBig N)).card ≤ 8 := (Finset.card_filter_le _ _).trans pre.card
  have m3 := m2.trans (nsmul_le_nsmul_left bot_le card8)
  rw [Real.volume_Ioo, ← ENNReal.ofReal_nsmul, nsmul_eq_mul,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (by norm_num) (mul_nonneg h9.le (sq_nonneg _))))] at m3
  have len : 1 / (N : ℝ) ^ 2 ≤ hi - lo := by
    have e : hi - lo = 1 / (((N : ℝ) - c - 1) * ((N : ℝ) - c)) := by
      rw [hhi, hlo, div_sub_div _ _ d1.ne' d0.ne']; congr 1; ring
    rw [e]
    refine one_div_le_one_div_of_le (mul_pos d1 d0) ?_
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) d0.le h1.le
  have fin : ((8 : ℕ) : ℝ) * (32 / (((N : ℝ) - 9) * (N : ℝ) ^ 2)) < 1 / (N : ℝ) ^ 2 := by
    rw [Nat.cast_ofNat, ← mul_div_assoc,
      div_lt_div_iff₀ (mul_pos h9 (pow_pos h1 2)) (pow_pos h1 2)]
    have : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos h1 2
    nlinarith
  linarith

theorem hole_X (N : ℕ) (hN : 297 ≤ N) (H : Finset ℕ) (x : ℕ) (hx : x ≤ 8) (u : ℝ)
    (hu : u ∈ UN N H x) :
    InX N (x + u / N) ∧ (x : ℝ) * N ≤ (x + u / N) * ((N : ℝ) + 1) ∧
      (x + u / N) * ((N : ℝ) - 1) ≤ x * N ∧
      (x : ℝ) * (zL H x * N) ≤ (x + u / N) * (zL H x * (N : ℝ) + 1) ∧
      (x + u / N) * (zR H x * (N : ℝ) - 1) ≤ x * (zR H x * N) := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have xr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
  set X : ℝ := x + u / N with hX
  have uX : u = (X - x) * N := by rw [hX]; field_simp; ring
  have zl : (1 : ℝ) ≤ zL H x ∧ (zL H x : ℝ) ≤ 2 := by
    rcases zL_cases H x with e | e <;> rw [e] <;> norm_num
  have zr : (1 : ℝ) ≤ zR H x ∧ (zR H x : ℝ) ≤ 2 := by
    rcases zR_cases H x with e | e <;> rw [e] <;> norm_num
  have pl : (0 : ℝ) < zL H x * N + 1 := by nlinarith [zl.1]
  have pr : (0 : ℝ) < zR H x * N - 1 := by nlinarith [zr.1]
  have A : (x : ℝ) * (zL H x * N) ≤ X * (zL H x * (N : ℝ) + 1) := by
    have a := hu.1
    rw [div_le_iff₀ pl, uX] at a
    have : (-(x : ℝ)) * N ≤ ((X - x) * (zL H x * N + 1)) * N := by linarith
    have := le_of_mul_le_mul_right this h1
    linarith
  have B : X * (zR H x * (N : ℝ) - 1) ≤ x * (zR H x * N) := by
    have a := hu.2
    rw [le_div_iff₀ pr, uX] at a
    have : ((X - x) * (zR H x * N - 1)) * N ≤ (x : ℝ) * N := by linarith
    have := le_of_mul_le_mul_right this h1
    linarith
  have X0 : 0 ≤ X := by
    have : 0 ≤ X * (zL H x * (N : ℝ) + 1) :=
      le_trans (mul_nonneg x0 (mul_nonneg (by linarith [zl.1]) h1.le)) A
    exact nonneg_of_mul_nonneg_left this pl
  have C : (x : ℝ) * N ≤ X * ((N : ℝ) + 1) := by
    have : (x * N) * (zL H x : ℝ) ≤ (X * ((N : ℝ) + 1)) * zL H x := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ zL H x from zl.1) X0
      nlinarith
    exact le_of_mul_le_mul_right this (by linarith [zl.1])
  have E : X * ((N : ℝ) - 1) ≤ x * N := by
    have : (X * ((N : ℝ) - 1)) * (zR H x : ℝ) ≤ (x * N) * zR H x := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ zR H x from zr.1) X0
      nlinarith
    exact le_of_mul_le_mul_right this (by linarith [zr.1])
  refine ⟨⟨X0, E.trans ?_⟩, C, E, A, B⟩
  exact mul_le_mul_of_nonneg_right xr h1.le

/-- Lemma `lem:holes`(b), first half: on a hole piece only big speeds are bad. -/
theorem hole_good (N : ℕ) (hN : 297 ≤ N) (V : Finset ℕ) (pre : Pre N V) (x : ℕ)
    (hx : IsHole (Pv N V) x) (u : ℝ) (hu : u ∈ UN N (Hv N V) x) (v : ℕ) (hv : v ∈ V)
    (bad : Bad N v (holeT N x u)) : IsBig N v := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have xr : (x : ℝ) ≤ 8 := by exact_mod_cast hx.1
  obtain ⟨inx, lb, ub, A, B⟩ := hole_X N hN (Hv N V) x hx.1 u hu
  rw [holeT_tX] at bad
  set X : ℝ := x + u / N with hX
  rcases pre.std v hv with ⟨a, a8, rfl⟩ | ⟨a, a1, a7, rfl⟩ | h
  · exfalso
    have aP : a ∈ Pv N V := mem_Pv.2 ⟨a8, hv⟩
    rw [pivot_X N a hN a8 X inx] at bad
    have : a < x ∨ x < a := by
      have : a ≠ x := fun e => hx.2 (e ▸ aP)
      omega
    rcases this with k | k
    · have : (a : ℝ) + 1 ≤ x := by exact_mod_cast (by omega : a + 1 ≤ x)
      have := mul_le_mul_of_nonneg_left this h1.le
      nlinarith [bad.2]
    · have : (x : ℝ) + 1 ≤ a := by exact_mod_cast (by omega : x + 1 ≤ a)
      have := mul_le_mul_of_nonneg_left this h1.le
      nlinarith [bad.1]
  · exfalso
    have aH : a ∈ Hv N V := mem_Hv.2 ⟨⟨a1, a7⟩, hv⟩
    rw [half_X N a hN a1 a7 X inx] at bad
    have : a + 2 ≤ x ∨ a + 1 = x ∨ a = x ∨ x + 1 ≤ a := by omega
    rcases this with k | k | k | k
    · have : (a : ℝ) + 2 ≤ x := by exact_mod_cast k
      have c1 : N * (2 * (a : ℝ) + 2) ≤ N * (2 * x - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h1.le
      have c2 : (N * (2 * (x : ℝ) - 2)) * ((N : ℝ) + 1)
          ≤ (X * (2 * (N : ℝ) + 1)) * ((N : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_right lb (show (0 : ℝ) ≤ 2 * (N : ℝ) + 1 by linarith)
        nlinarith
      have := le_of_mul_le_mul_right c2 (show (0 : ℝ) < (N : ℝ) + 1 by linarith)
      linarith [bad.2]
    · have z : zL (Hv N V) x = 2 := by
        unfold zL
        rw [if_pos]
        have : x - 1 = a := by omega
        exact ⟨by omega, this ▸ aH⟩
      rw [z] at A
      push_cast at A
      have : (a : ℝ) + 1 = x := by exact_mod_cast k
      have e : N * (2 * (a : ℝ) + 2) = x * (2 * N) := by rw [← this]; ring
      linarith [bad.2]
    · have z : zR (Hv N V) x = 2 := by
        unfold zR
        rw [if_pos (k ▸ aH)]
      rw [z] at B
      push_cast at B
      have e : 2 * (a : ℝ) * N = x * (2 * N) := by rw [k]; ring
      linarith [bad.1]
    · have : (x : ℝ) + 1 ≤ a := by exact_mod_cast k
      have c1 : 2 * ((x : ℝ) + 1) * N ≤ 2 * a * N :=
        mul_le_mul_of_nonneg_right (by linarith) h1.le
      have c2 : (X * (2 * (N : ℝ) - 1)) * ((N : ℝ) - 1)
          ≤ (2 * ((x : ℝ) + 1) * N) * ((N : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_right ub (show (0 : ℝ) ≤ 2 * (N : ℝ) - 1 by linarith)
        have : (x : ℝ) * N * (2 * N - 1) ≤ 2 * ((x : ℝ) + 1) * N * (N - 1) := by
          have : 0 ≤ (N : ℝ) * (2 * N - 2 - x) := mul_nonneg h1.le (by linarith)
          nlinarith
        nlinarith
      have := le_of_mul_le_mul_right c2 (show (0 : ℝ) < (N : ℝ) - 1 by linarith)
      linarith [bad.1]
  · exact h

/-- Lemma `lem:holes`(c): the pivot of a hole is bad on the whole hole piece. -/
theorem hole_pivot (N : ℕ) (hN : 297 ≤ N) (H : Finset ℕ) (x : ℕ) (hx : x ≤ 8) (u : ℝ)
    (hu : u ∈ UN N H x) : Bad N (N - x) (holeT N x u) := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have xr : (x : ℝ) ≤ 8 := by exact_mod_cast hx
  obtain ⟨inx, lb, ub, _, _⟩ := hole_X N hN H x hx u hu
  rw [holeT_tX, pivot_X N x hN hx _ inx]
  set X : ℝ := x + u / N with hX
  constructor
  · have c : (N * ((x : ℝ) - 1)) * ((N : ℝ) + 1) < (X * ((N : ℝ) - 1)) * ((N : ℝ) + 1) := by
      have a := mul_le_mul_of_nonneg_right lb (show (0 : ℝ) ≤ (N : ℝ) - 1 by linarith)
      have : 0 < (N : ℝ) * (N + 1 - 2 * x) := mul_pos h1 (by linarith)
      nlinarith
    exact lt_of_mul_lt_mul_right c (by linarith)
  · have c : (X * ((N : ℝ) + 1)) * ((N : ℝ) - 1) < (N * ((x : ℝ) + 1)) * ((N : ℝ) - 1) := by
      have a := mul_le_mul_of_nonneg_right ub (show (0 : ℝ) ≤ (N : ℝ) + 1 by linarith)
      have : 0 < (N : ℝ) * (N - 1 - 2 * x) := mul_pos h1 (by linarith)
      nlinarith
    exact lt_of_mul_lt_mul_right c (by linarith)

theorem zero_mem_UN (N : ℕ) (hN : 297 ≤ N) (H : Finset ℕ) (x : ℕ) : (0 : ℝ) ∈ UN N H x := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ N := by linarith
  refine ⟨?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg x0 h1)) (by positivity)
  · refine div_nonneg (mul_nonneg x0 h1) ?_
    have : (1 : ℝ) ≤ zR H x := by
      rcases zR_cases H x with e | e <;> rw [e] <;> norm_num
    nlinarith

/-- Lemma `lem:holes`(b), second half: a time of the window at which no pivot and no half-pivot
of `V` is bad lies on a hole piece. -/
theorem outside (N : ℕ) (hN : 297 ≤ N) (V : Finset ℕ) (pre : Pre N V) (t : ℝ)
    (ht : t ∈ window N) (good : ∀ v ∈ V, ¬ IsBig N v → ¬ Bad N v t) :
    ∃ x, IsHole (Pv N V) x ∧ ∃ u ∈ UN N (Hv N V) x, t = holeT N x u := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  obtain ⟨inx, te⟩ := window_tX N hN t ht
  set X : ℝ := (N : ℝ) - 1 / t with hX
  have X0 := inx.1
  have noP : ∀ a ∈ Pv N V, ¬ ((N : ℝ) * ((a : ℝ) - 1) < X * ((N : ℝ) - 1) ∧
      X * ((N : ℝ) + 1) < N * ((a : ℝ) + 1)) := by
    intro a ha h
    obtain ⟨a8, av⟩ := mem_Pv.1 ha
    refine good _ av (fun b => ?_) ?_
    · have := big_gt N _ hN b; omega
    · rw [te, pivot_X N a hN a8 X inx]; exact h
  have noH : ∀ a ∈ Hv N V, ¬ (2 * (a : ℝ) * N < X * (2 * (N : ℝ) - 1) ∧
      X * (2 * (N : ℝ) + 1) < N * (2 * (a : ℝ) + 2)) := by
    intro a ha h
    obtain ⟨⟨a1, a7⟩, av⟩ := mem_Hv.1 ha
    refine good _ av (fun b => ?_) ?_
    · have := big_gt N _ hN b; omega
    · rw [te, half_X N a hN a1 a7 X inx]; exact h
  have fin : ∀ x : ℕ, x ≤ 8 → x ∉ Pv N V →
      (x : ℝ) * (zL (Hv N V) x * N) ≤ X * (zL (Hv N V) x * (N : ℝ) + 1) →
      X * (zR (Hv N V) x * (N : ℝ) - 1) ≤ x * (zR (Hv N V) x * N) →
      ∃ x, IsHole (Pv N V) x ∧ ∃ u ∈ UN N (Hv N V) x, t = holeT N x u := by
    intro x x8 xP A B
    refine ⟨x, ⟨x8, xP⟩, (X - x) * N, ⟨?_, ?_⟩, ?_⟩
    · have : (1 : ℝ) ≤ zL (Hv N V) x := by
        rcases zL_cases (Hv N V) x with e | e <;> rw [e] <;> norm_num
      rw [div_le_iff₀ (by nlinarith)]
      have := mul_le_mul_of_nonneg_right A h1.le
      nlinarith
    · have : (1 : ℝ) ≤ zR (Hv N V) x := by
        rcases zR_cases (Hv N V) x with e | e <;> rw [e] <;> norm_num
      rw [le_div_iff₀ (by nlinarith)]
      have := mul_le_mul_of_nonneg_right B h1.le
      nlinarith
    · rw [holeT_tX, mul_div_cancel_right₀ _ h1.ne', add_sub_cancel]; exact te
  set k := ⌊X⌋₊ with hk
  have k1 : (k : ℝ) ≤ X := Nat.floor_le X0
  have k2 : X < k + 1 := Nat.lt_floor_add_one X
  have X9 : X < 9 := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (not_lt.1 c) (show (0 : ℝ) ≤ (N : ℝ) - 1 by linarith)
    have := inx.2
    linarith
  have k8 : k ≤ 8 := by
    have : (k : ℝ) < 9 := by linarith
    have : k < 9 := by exact_mod_cast this
    omega
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have kr : (k : ℝ) ≤ 8 := by exact_mod_cast k8
  have zl1 : ∀ x : ℕ, (1 : ℝ) ≤ zL (Hv N V) x := by
    intro x; rcases zL_cases (Hv N V) x with e | e <;> rw [e] <;> norm_num
  have zr1 : ∀ x : ℕ, (1 : ℝ) ≤ zR (Hv N V) x := by
    intro x; rcases zR_cases (Hv N V) x with e | e <;> rw [e] <;> norm_num
  rcases eq_or_lt_of_le k8 with e8 | lt8
  · have e8r : (k : ℝ) = 8 := by rw [e8]; norm_num
    by_cases c : 8 ∈ Pv N V
    · refine absurd ⟨?_, ?_⟩ (noP 8 c)
      · have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ X by linarith)
          (show (0 : ℝ) ≤ (N : ℝ) - 1 by linarith)
        push_cast; linarith
      · have a : (X * ((N : ℝ) + 1)) * ((N : ℝ) - 1) < (N * (8 + 1)) * ((N : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_right inx.2 (show (0 : ℝ) ≤ (N : ℝ) + 1 by linarith)
          have : 0 < (N : ℝ) * (N - 17) := mul_pos h1 (by linarith)
          nlinarith
        push_cast
        exact lt_of_mul_lt_mul_right a (by linarith)
    · have zr : zR (Hv N V) 8 = 1 := by
        unfold zR
        rw [if_neg]
        intro h
        have := (mem_Hv.1 h).1
        omega
      refine fin 8 le_rfl c ?_ ?_
      · have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ X by linarith)
          (show (0 : ℝ) ≤ zL (Hv N V) 8 * (N : ℝ) + 1 from by
            have := zl1 8; nlinarith)
        push_cast at this ⊢; linarith
      · rw [zr]; push_cast; linarith [inx.2]
  · set z : ℕ := zR (Hv N V) k with hz
    have zL' : zL (Hv N V) (k + 1) = z := by
      rw [hz]; unfold zL zR
      by_cases c : k ∈ Hv N V
      · rw [if_pos c, if_pos ⟨by omega, by simpa using c⟩]
      · rw [if_neg c, if_neg (fun h => c (by simpa using h.2))]
    have z1 : (1 : ℝ) ≤ z := by rw [hz]; exact zr1 k
    have lt8r : (k : ℝ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
    by_cases low : X * ((z : ℝ) * N - 1) ≤ k * (z * N)
    · by_cases c : k ∈ Pv N V
      · have X1 : X * ((N : ℝ) - 1) ≤ k * N := by
          have : (X * ((N : ℝ) - 1)) * (z : ℝ) ≤ (k * N) * z := by
            have := mul_le_mul_of_nonneg_left z1 X0
            nlinarith
          exact le_of_mul_le_mul_right this (by linarith)
        refine absurd ⟨?_, ?_⟩ (noP k c)
        · have := mul_le_mul_of_nonneg_right k1 (show (0 : ℝ) ≤ (N : ℝ) - 1 by linarith)
          nlinarith
        · have a : (X * ((N : ℝ) + 1)) * ((N : ℝ) - 1)
              < (N * ((k : ℝ) + 1)) * ((N : ℝ) - 1) := by
            have := mul_le_mul_of_nonneg_right X1 (show (0 : ℝ) ≤ (N : ℝ) + 1 by linarith)
            have : 0 < (N : ℝ) * (N - 1 - 2 * k) := mul_pos h1 (by linarith)
            nlinarith
          exact lt_of_mul_lt_mul_right a (by linarith)
      · refine fin k k8 c ?_ low
        have := zl1 k
        have := mul_le_mul_of_nonneg_right k1
          (show (0 : ℝ) ≤ zL (Hv N V) k * (N : ℝ) + 1 by nlinarith)
        nlinarith
    · by_cases high : ((k : ℝ) + 1) * (z * N) ≤ X * ((z : ℝ) * N + 1)
      · by_cases c : k + 1 ∈ Pv N V
        · have X1 : ((k : ℝ) + 1) * N ≤ X * ((N : ℝ) + 1) := by
            have : (((k : ℝ) + 1) * N) * (z : ℝ) ≤ (X * ((N : ℝ) + 1)) * z := by
              have := mul_le_mul_of_nonneg_left z1 X0
              nlinarith
            exact le_of_mul_le_mul_right this (by linarith)
          refine absurd ⟨?_, ?_⟩ (noP (k + 1) c)
          · have a : (N * (((k + 1 : ℕ) : ℝ) - 1)) * ((N : ℝ) + 1)
                < (X * ((N : ℝ) - 1)) * ((N : ℝ) + 1) := by
              have := mul_le_mul_of_nonneg_right X1
                (show (0 : ℝ) ≤ (N : ℝ) - 1 by linarith)
              have : 0 < (N : ℝ) * (N - 1 - 2 * k) := mul_pos h1 (by linarith)
              push_cast; nlinarith
            exact lt_of_mul_lt_mul_right a (by linarith)
          · have := mul_lt_mul_of_pos_right k2 (show (0 : ℝ) < (N : ℝ) + 1 by linarith)
            push_cast; nlinarith
        · refine fin (k + 1) (by omega) c ?_ ?_
          · rw [zL']; push_cast; exact high
          · have := zr1 (k + 1)
            have := mul_le_mul_of_nonneg_right k2.le
              (show (0 : ℝ) ≤ zR (Hv N V) (k + 1) * (N : ℝ) - 1 by nlinarith)
            push_cast at this ⊢; nlinarith
      · have lo := not_le.1 low
        have hi := not_le.1 high
        by_cases c : k ∈ Hv N V
        · have z2 : z = 2 := by rw [hz]; unfold zR; rw [if_pos c]
          rw [z2] at lo hi
          push_cast at lo hi
          exact absurd ⟨by linarith, by linarith⟩ (noH k c)
        · have z2 : z = 1 := by rw [hz]; unfold zR; rw [if_neg c]
          rw [z2] at lo hi
          push_cast at lo hi
          rcases seg_lemma N hN V pre k lt8 with s | s | s
          · exact absurd ⟨by nlinarith, by nlinarith⟩ (noP k s)
          · refine absurd ⟨?_, ?_⟩ (noP (k + 1) s)
            · push_cast; nlinarith
            · push_cast; nlinarith
          · exact absurd s c

/-- Lemma `lem:holes`(d): a big speed bad on two holes has increasing indices there. -/
theorem two_index (N : ℕ) (hN : 297 ≤ N) (H : Finset ℕ) (v : ℕ) (hv : IsBig N v) (x y : ℕ)
    (hxy : x < y) (hy : y ≤ 8) (u u' : ℝ) (hu : u ∈ UN N H x) (hu' : u' ∈ UN N H y)
    (j j' : ℤ) (h : |(v : ℝ) * holeT N x u - j| < 1 / N)
    (h' : |(v : ℝ) * holeT N y u' - j'| < 1 / N) : j < j' := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have yr : (y : ℝ) ≤ 8 := by exact_mod_cast hy
  have xr : (x : ℝ) ≤ 7 := by exact_mod_cast (by omega : x ≤ 7)
  have xy : (x : ℝ) + 1 ≤ y := by exact_mod_cast (by omega : x + 1 ≤ y)
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  obtain ⟨inx, _, ub, _, _⟩ := hole_X N hN H x (by omega) u hu
  obtain ⟨inx', lb', _, _, _⟩ := hole_X N hN H y hy u' hu'
  rw [holeT_tX] at h h'
  set X : ℝ := x + u / N with hX
  set X' : ℝ := y + u' / N with hX'
  have Xu : X ≤ x + 1 / 4 := by
    have a : X * ((N : ℝ) - 1) ≤ (x + 1 / 4) * ((N : ℝ) - 1) := by nlinarith
    exact le_of_mul_le_mul_right a (by linarith)
  have Xl : (y : ℝ) - 1 / 4 ≤ X' := by
    have a : ((y : ℝ) - 1 / 4) * ((N : ℝ) + 1) ≤ X' * ((N : ℝ) + 1) := by nlinarith
    exact le_of_mul_le_mul_right a (by linarith)
  have X9 := inx.bounds hN
  have X9' := inx'.bounds hN
  have d : (0 : ℝ) < (N : ℝ) - X := by linarith
  have d' : (0 : ℝ) < (N : ℝ) - X' := by linarith
  have gap : 1 / (2 * (N : ℝ) ^ 2) ≤ tX N X' - tX N X := by
    have e : tX N X' - tX N X = (X' - X) / (((N : ℝ) - X') * ((N : ℝ) - X)) := by
      unfold tX; rw [div_sub_div _ _ d'.ne' d.ne']; congr 1; ring
    have e' : 1 / (2 * (N : ℝ) ^ 2) = (1 / 2) / ((N : ℝ) * N) := by
      rw [div_div, sq]
    rw [e, e']
    refine div_le_div₀ (by linarith) (by linarith) (mul_pos d' d) ?_
    exact mul_le_mul (by linarith [inx'.1]) (by linarith [inx.1]) d.le h1.le
  have vr : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have big := bigR N v hN hv
  have far : 2 / (N : ℝ) < v * (tX N X' - tX N X) := by
    have a : (v : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) ≤ v * (tX N X' - tX N X) :=
      mul_le_mul_of_nonneg_left gap vr
    refine lt_of_lt_of_le ?_ a
    rw [mul_one_div, div_lt_div_iff₀ h1 (by positivity)]
    have : 32 * (N : ℝ) < ((N : ℝ) - 9) * ((N : ℝ) - 2) := by nlinarith
    have := mul_lt_mul_of_pos_right (this.trans big) h1
    nlinarith
  have two : (2 : ℝ) / N = 1 / N + 1 / N := by ring
  have : (j : ℝ) < j' := by
    have a := (abs_lt.1 h).1
    have b := (abs_lt.1 h').2
    rw [mul_sub] at far
    linarith
  exact_mod_cast this

theorem nf_step (N : ℕ) (hN : 297 ≤ N) (n : ℕ) :
    ∀ V : Finset ℕ, Pre N V → (V.filter (fun v => (N - 9) * (N - 2) < 8 * v)).card = n →
      Nonempty (NormalForm N) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V pre hn
    set Bg : Finset ℕ := V.filter (fun v => (N - 9) * (N - 2) < 8 * v) with hBg
    have memB : ∀ v, v ∈ Bg ↔ v ∈ V ∧ IsBig N v := fun v => by
      rw [hBg, Finset.mem_filter]; rfl
    set Hit : ℕ → ℕ → Prop := fun v c => IsHole (Pv N V) c ∧
      ∃ u ∈ UN N (Hv N V) c, Bad N v (holeT N c u) with hHit
    by_cases all : ∀ v ∈ Bg, ∃ c c', c < c' ∧ Hit v c ∧ Hit v c'
    · refine ⟨⟨Pv N V, Hv N V, Bg, ?_, ?_, fun w hw => ((memB w).1 hw).2, ?_, ?_, ?_, ?_⟩⟩
      · refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, fun c hc => ?_⟩
        exact seg_lemma N hN V pre c hc
      · have i1 : Set.InjOn (fun a => N - a) (Pv N V : Set ℕ) := by
          intro a ha b hb e
          have a8 := (mem_Pv.1 ha).1
          have b8 := (mem_Pv.1 hb).1
          dsimp only at e; omega
        have i2 : Set.InjOn (fun a => 2 * N - 2 * a - 1) (Hv N V : Set ℕ) := by
          intro a ha b hb e
          have a7 := (mem_Hv.1 ha).1
          have b7 := (mem_Hv.1 hb).1
          dsimp only at e; omega
        set A := (Pv N V).image (fun a => N - a) with hA
        set C := (Hv N V).image (fun a => 2 * N - 2 * a - 1) with hC
        have AC : Disjoint A C := by
          rw [Finset.disjoint_left]
          intro v hv hv'
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hv'
          have a8 := (mem_Pv.1 ha).1
          have b7 := (mem_Hv.1 hb).1
          omega
        have ACB : Disjoint (A ∪ C) Bg := by
          rw [Finset.disjoint_left]
          intro v hv hb
          have g := big_gt N v hN ((memB v).1 hb).2
          rcases Finset.mem_union.1 hv with h | h
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h; omega
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h; omega
        have sub : A ∪ C ∪ Bg ⊆ V := by
          refine Finset.union_subset (Finset.union_subset ?_ ?_) (Finset.filter_subset _ _)
          · intro v hv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
            exact (mem_Pv.1 ha).2
          · intro v hv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
            exact (mem_Hv.1 ha).2
        have := Finset.card_le_card sub
        rw [Finset.card_union_of_disjoint ACB, Finset.card_union_of_disjoint AC,
          Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2] at this
        exact this.trans pre.card
      · intro t ht
        obtain ⟨v, hv, bad⟩ := pre.cov t ht
        refine ⟨v, ?_, bad⟩
        unfold speedsOf
        rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        rcases pre.std v hv with ⟨a, a8, e⟩ | ⟨a, a1, a7, e⟩ | h
        · exact Or.inl (Or.inl ⟨a, mem_Pv.2 ⟨a8, e ▸ hv⟩, e.symm⟩)
        · exact Or.inl (Or.inr ⟨a, mem_Hv.2 ⟨⟨a1, a7⟩, e ▸ hv⟩, e.symm⟩)
        · exact Or.inr ((memB v).2 ⟨hv, h⟩)
      · intro w hw
        obtain ⟨c, c', cc, ⟨hc, u, hu, b⟩, ⟨hc', u', hu', b'⟩⟩ := all w hw
        obtain ⟨j, hj⟩ := (bad_iff _ _ _).1 b
        obtain ⟨j', hj'⟩ := (bad_iff _ _ _).1 b'
        have jj := two_index N hN (Hv N V) w ((memB w).1 hw).2 c c' cc hc'.1 u u' hu hu' j j'
          hj hj'
        exact ⟨c, c', j, j', cc, jj, hc, hc', ⟨u, hu, hj⟩, ⟨u', hu', hj'⟩⟩
      · intro x hx
        have u0 := zero_mem_UN N hN (Hv N V) x
        have e : holeT N x 0 = tX N (x + 0 / N) := holeT_tX N x 0
        have tw : holeT N x 0 ∈ window N := by
          rw [e]; exact tX_window N hN _ (hole_X N hN _ x hx.1 0 u0).1
        obtain ⟨v, hv, bad⟩ := pre.cov _ tw
        have vb := hole_good N hN V pre x hx 0 u0 v hv bad
        refine ⟨v, (memB v).2 ⟨hv, vb⟩, ?_⟩
        have x8 := hx.1
        have e2 : holeT N x 0 = 1 / (((N - x : ℕ)) : ℝ) := by
          unfold holeT; rw [Nat.cast_sub (by omega), zero_div, sub_zero]
        rw [e2] at bad
        exact (bad_point N (N - x) v (by omega) (by omega)).1 bad
      · intro x hx u hu
        have tw : holeT N x u ∈ window N := by
          rw [holeT_tX]; exact tX_window N hN _ (hole_X N hN _ x hx.1 u hu).1
        obtain ⟨v, hv, bad⟩ := pre.cov _ tw
        have vb := hole_good N hN V pre x hx u hu v hv bad
        exact ⟨v, (memB v).2 ⟨hv, vb⟩, bad⟩
    · push Not at all
      obtain ⟨v, hvB, one⟩ := all
      obtain ⟨hvV, vbig⟩ := (memB v).1 hvB
      -- the speeds added in place of `v`: the pivot of the single hole it meets, if any
      obtain ⟨R, Rc, Rstd, Rcov, Rsm⟩ : ∃ R : Finset ℕ, R.card ≤ 1 ∧
          (∀ w ∈ R, Std N w) ∧ (∀ c, Hit v c → N - c ∈ R) ∧
          (∀ w ∈ R, ¬ (N - 9) * (N - 2) < 8 * w) := by
        by_cases h : ∃ c, Hit v c
        · obtain ⟨c, hc⟩ := h
          have c8 : c ≤ 8 := hc.1.1
          refine ⟨{N - c}, by simp, fun w hw => ?_, fun d hd => ?_, fun w hw b => ?_⟩
          · rw [Finset.mem_singleton] at hw
            exact Or.inl ⟨c, c8, hw⟩
          · have : d = c := by
              rcases lt_trichotomy d c with k | k | k
              · exact absurd hc (one d c k hd)
              · exact k
              · exact absurd hd (one c d k hc)
            rw [this]; exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton] at hw
            have := big_gt N w hN b
            omega
        · refine ⟨∅, by simp, by simp, fun c hc => absurd ⟨c, hc⟩ h, by simp⟩
      set V' := V.erase v ∪ R with hV'
      have pre' : Pre N V' := by
        refine ⟨?_, ?_, ?_⟩
        · have a := Finset.card_union_le (V.erase v) R
          have b := Finset.card_erase_of_mem hvV
          have c : 0 < V.card := Finset.card_pos.2 ⟨v, hvV⟩
          have := pre.card
          rw [hV']; omega
        · intro t ht
          by_cases other : ∃ w ∈ V, w ≠ v ∧ Bad N w t
          · obtain ⟨w, hw, ne, b⟩ := other
            exact ⟨w, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨ne, hw⟩), b⟩
          · obtain ⟨w, hw, b⟩ := pre.cov t ht
            have wv : w = v := by
              by_contra c; exact other ⟨w, hw, c, b⟩
            have bv : Bad N v t := wv ▸ b
            have good : ∀ w ∈ V, ¬ IsBig N w → ¬ Bad N w t := by
              intro w hw nb bw
              exact other ⟨w, hw, fun e => nb (e ▸ vbig), bw⟩
            obtain ⟨x, hx, u, hu, te⟩ := outside N hN V pre t ht good
            have hit : Hit v x := ⟨hx, u, hu, te ▸ bv⟩
            refine ⟨N - x, Finset.mem_union_right _ (Rcov x hit), ?_⟩
            rw [te]; exact hole_pivot N hN _ x hx.1 u hu
        · intro w hw
          rcases Finset.mem_union.1 hw with h | h
          · exact pre.std w (Finset.mem_of_mem_erase h)
          · exact Rstd w h
      refine ih _ ?_ V' pre' rfl
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨v, hvB, ?_⟩)
      · intro w hw
        obtain ⟨h, b⟩ := Finset.mem_filter.1 hw
        rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, b⟩
        · exact absurd b (Rsm w h)
      · intro hw
        obtain ⟨h, b⟩ := Finset.mem_filter.1 hw
        rcases Finset.mem_union.1 h with h | h
        · exact (Finset.mem_erase.1 h).1 rfl
        · exact Rsm v h b

/-- **Module 3** (`prop:nf`): a cover of the window by at most eight speeds gives a cover in
normal form. -/
theorem normal_form (N : ℕ) (hN : 297 ≤ N) (W : Finset ℕ) (hW : W.card ≤ 8)
    (hpos : ∀ w ∈ W, 0 < w) (hc : Covers N W) : Nonempty (NormalForm N) := by
  classical
  have rep : ∀ w : ℕ, ∃ w' : ℕ, w ∈ W → (∃ t ∈ window N, Bad N w t) →
      Std N w' ∧ ∀ t ∈ window N, Bad N w t → Bad N w' t := by
    intro w
    by_cases h : w ∈ W ∧ ∃ t ∈ window N, Bad N w t
    · obtain ⟨hw, t0, ht0, b0⟩ := h
      rcases domination N w hN (hpos w hw) t0 ht0 b0 with s | ⟨a, a8, d⟩
      · exact ⟨w, fun _ _ => ⟨s, fun _ _ b => b⟩⟩
      · exact ⟨N - a, fun _ _ => ⟨Or.inl ⟨a, a8, rfl⟩, d⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose f hf using rep
  set V := (W.filter (fun w => ∃ t ∈ window N, Bad N w t)).image f with hV
  have pre : Pre N V := by
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hW)
    · intro t ht
      obtain ⟨w, hw, b⟩ := hc t ht
      have e : ∃ t ∈ window N, Bad N w t := ⟨t, ht, b⟩
      exact ⟨f w, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, e⟩),
        (hf w hw e).2 t ht b⟩
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨hw, e⟩ := Finset.mem_filter.1 hw
      exact (hf w hw e).1
  exact nf_step N hN _ V pre rfl

/-- Modules 3 and 4 together: covers of the window for infinitely many `N` give a limit
configuration. -/
theorem limit_of_covers (h : ∃ᶠ N : ℕ in atTop, ∃ W : Finset ℕ, W.card ≤ 8 ∧
    (∀ w ∈ W, 0 < w) ∧ Covers N W) :
    ∃ (P H : Finset ℕ) (T : Finset Data) (d nbar : ℕ), LimitCfg P H T d nbar := by
  refine limit_config ((h.and_eventually (eventually_ge_atTop 297)).mono ?_)
  rintro N ⟨⟨W, a, b, c⟩, hN⟩
  exact ⟨hN, normal_form N hN W a b c⟩

end J8
