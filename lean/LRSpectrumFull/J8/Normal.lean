/- J(8), module 3: the normal form (J8.tex, Lemma `lem:dom`, Lemma `lem:holes`,
Proposition `prop:nf`).  The coordinate is `X = N - 1/t`, that is `t = 1/(N - X)`. -/
import LRSpectrumFull.J8.Limit

set_option autoImplicit false

namespace J8

open MeasureTheory Filter

/-- `t ∈ I` in real form. -/
theorem mem_window (N : ℕ) (hN : 297 ≤ N) (t : ℝ) :
    t ∈ window N ↔ 1 ≤ t * N ∧ t * (((N : ℝ) - 9) * N) ≤ (N : ℝ) - 1 := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have h2 : (0 : ℝ) < ((N : ℝ) - 9) * N := mul_pos (by linarith) h1
  unfold window
  rw [Set.mem_Icc, div_le_iff₀ h1, le_div_iff₀ h2]

theorem window_pos (N : ℕ) (hN : 297 ≤ N) (t : ℝ) (ht : t ∈ window N) : 0 < t := by
  have := ((mem_window N hN t).1 ht).1
  have h1 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  by_contra c
  have : t * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) h1
  linarith

/-- A speed bad at a time of the window with index `1` is a pivot. -/
theorem index_one (N : ℕ) (hN : 297 ≤ N) (p : ℕ) (t : ℝ) (ht : t ∈ window N)
    (h : |(p : ℝ) * t - 1| < 1 / N) : ∃ a ≤ 8, p = N - a := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have t0 := window_pos N hN t ht
  obtain ⟨w1, w2⟩ := (mem_window N hN t).1 ht
  have e : 1 / (N : ℝ) * N = 1 := by field_simp
  rw [abs_lt] at h
  have a := mul_lt_mul_of_pos_right h.2 h1
  have b := mul_lt_mul_of_pos_right h.1 h1
  rw [e] at a
  rw [neg_mul, e] at b
  have up : (p : ℝ) < N + 1 := by
    have : (p : ℝ) * 1 ≤ p * (t * N) := mul_le_mul_of_nonneg_left w1 (Nat.cast_nonneg _)
    nlinarith
  have lo : (N : ℝ) - 9 < p := by
    have c : (p : ℝ) * (t * (((N : ℝ) - 9) * N)) ≤ p * ((N : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg _)
    have d : ((N : ℝ) - 1) * ((N : ℝ) - 9) < p * (t * (((N : ℝ) - 9) * N)) := by
      have : ((N : ℝ) - 1) < p * t * N := by linarith
      have := mul_lt_mul_of_pos_right this (show (0 : ℝ) < (N : ℝ) - 9 by linarith)
      nlinarith
    have : ((N : ℝ) - 9) * ((N : ℝ) - 1) < p * ((N : ℝ) - 1) := by nlinarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have u : p < N + 1 := by exact_mod_cast up
  have l : N < p + 9 := by
    have : (N : ℝ) < p + 9 := by linarith
    exact_mod_cast this
  exact ⟨N - p, by omega, by omega⟩

def IsBig (N v : ℕ) : Prop := (N - 9) * (N - 2) < 8 * v

def Std (N v : ℕ) : Prop :=
  (∃ a ≤ 8, v = N - a) ∨ (∃ a, 1 ≤ a ∧ a ≤ 7 ∧ v = 2 * N - 2 * a - 1) ∨ IsBig N v

theorem bigR (N v : ℕ) (hN : 297 ≤ N) (h : IsBig N v) :
    ((N : ℝ) - 9) * ((N : ℝ) - 2) < 8 * v := by
  unfold IsBig at h
  have : (((N - 9) * (N - 2) : ℕ) : ℝ) < ((8 * v : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul] at this

/-- A speed that is not big has only one index on the window. -/
theorem one_index (N v : ℕ) (hN : 297 ≤ N) (nb : ¬ IsBig N v) (t t' : ℝ)
    (ht : t ∈ window N) (ht' : t' ∈ window N) (z z' : ℤ)
    (h : |(v : ℝ) * t - z| < 1 / N) (h' : |(v : ℝ) * t' - z'| < 1 / N) : z = z' := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have vle : 8 * (v : ℝ) ≤ ((N : ℝ) - 9) * ((N : ℝ) - 2) := by
    have : 8 * v ≤ (N - 9) * (N - 2) := not_lt.1 nb
    have : ((8 * v : ℕ) : ℝ) ≤ (((N - 9) * (N - 2) : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)] at this
  have m0 : (0 : ℝ) < ((N : ℝ) - 9) * N := mul_pos (by linarith) h1
  have len : ∀ s s' : ℝ, s ∈ window N → s' ∈ window N →
      (s - s') * (((N : ℝ) - 9) * N) ≤ 8 := by
    intro s s' hs hs'
    obtain ⟨_, a⟩ := (mem_window N hN s).1 hs
    obtain ⟨b, _⟩ := (mem_window N hN s').1 hs'
    have := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ (N : ℝ) - 9 by linarith)
    nlinarith
  have d : |t - t'| * (((N : ℝ) - 9) * N) ≤ 8 := by
    rcases le_total t' t with c | c
    · rw [abs_of_nonneg (by linarith)]; exact len t t' ht ht'
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact len t' t ht' ht
  have vd : (v : ℝ) * |t - t'| ≤ ((N : ℝ) - 2) / N := by
    rw [le_div_iff₀ h1]
    have a1 : (v : ℝ) * (|t - t'| * (((N : ℝ) - 9) * N)) ≤ v * 8 :=
      mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)
    have a2 : ((v : ℝ) * |t - t'| * N) * ((N : ℝ) - 9) ≤ ((N : ℝ) - 2) * ((N : ℝ) - 9) := by
      nlinarith
    exact le_of_mul_le_mul_right a2 (by linarith)
  have tri : |(z : ℝ) - z'| < 1 := by
    have e : (z : ℝ) - z' = -((v : ℝ) * t - z) + v * (t - t') + ((v : ℝ) * t' - z') := by ring
    have a : |(z : ℝ) - z'| ≤ |(v : ℝ) * t - z| + |(v : ℝ) * (t - t')|
        + |(v : ℝ) * t' - z'| := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
      rw [abs_neg]
    rw [abs_mul, Nat.abs_cast] at a
    have : ((N : ℝ) - 2) / N = 1 - 1 / N - 1 / N := by field_simp; ring
    linarith
  have : |z - z'| < 1 := by exact_mod_cast tri
  have := Int.abs_lt_one_iff.1 this; omega

theorem contain (v p : ℕ) (j : ℤ) (N : ℕ) (t : ℝ) (hv : 0 < v) (hp : 0 < p) (hN : 0 < N)
    (lo : ((N : ℝ) - 1) * v ≤ p * ((j : ℝ) * N - 1))
    (hi : (p : ℝ) * ((j : ℝ) * N + 1) ≤ ((N : ℝ) + 1) * v)
    (h : |(v : ℝ) * t - j| < 1 / N) : |(p : ℝ) * t - 1| < 1 / N := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : 1 / (N : ℝ) * N = 1 := by field_simp
  rw [abs_lt] at h ⊢
  have a := mul_lt_mul_of_pos_right h.1 hN'
  have b := mul_lt_mul_of_pos_right h.2 hN'
  rw [neg_mul, e] at a
  rw [e] at b
  have a' := mul_lt_mul_of_pos_left a hp'
  have b' := mul_lt_mul_of_pos_left b hp'
  have l : (N : ℝ) - 1 < p * t * N := by
    have : ((N : ℝ) - 1) * v < (p * t * N) * v := by nlinarith
    exact lt_of_mul_lt_mul_right this hv'.le
  have u : (p : ℝ) * t * N < N + 1 := by
    have : (p * t * N) * v < ((N : ℝ) + 1) * v := by nlinarith
    exact lt_of_mul_lt_mul_right this hv'.le
  constructor
  · have : -(1 / (N : ℝ)) * N < ((p : ℝ) * t - 1) * N := by
      rw [neg_mul, e]; linarith
    exact lt_of_mul_lt_mul_right this hN'.le
  · have : ((p : ℝ) * t - 1) * N < 1 / (N : ℝ) * N := by rw [e]; linarith
    exact lt_of_mul_lt_mul_right this hN'.le

/-- Lemma `lem:dom`. -/
theorem domination (N v : ℕ) (hN : 297 ≤ N) (hv : 0 < v) (t0 : ℝ) (ht0 : t0 ∈ window N)
    (b0 : Bad N v t0) :
    Std N v ∨ ∃ a ≤ 8, ∀ t ∈ window N, Bad N v t → Bad N (N - a) t := by
  by_cases big : IsBig N v
  · exact Or.inl (Or.inr (Or.inr big))
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  obtain ⟨j, hj⟩ := (bad_iff _ _ _).1 b0
  have idx : ∀ t ∈ window N, Bad N v t → |(v : ℝ) * t - j| < 1 / N := by
    intro t ht b
    obtain ⟨z, hz⟩ := (bad_iff _ _ _).1 b
    rwa [one_index N v hN big t t0 ht ht0 z j hz hj] at hz
  have e : 1 / (N : ℝ) * N = 1 := by field_simp
  have small : 1 / (N : ℝ) < 1 := by rw [div_lt_one h1]; linarith
  obtain ⟨w1, w2⟩ := (mem_window N hN t0).1 ht0
  have tpos := window_pos N hN t0 ht0
  have hj' := abs_lt.1 hj
  have vup : (v : ℝ) < (j : ℝ) * N + 1 := by
    have a := mul_lt_mul_of_pos_right hj'.2 h1
    rw [e] at a
    have : (v : ℝ) * 1 ≤ v * (t0 * N) := mul_le_mul_of_nonneg_left w1 hvr.le
    nlinarith
  have vlo : ((j : ℝ) * N - 1) * ((N : ℝ) - 9) < v * ((N : ℝ) - 1) := by
    have a := mul_lt_mul_of_pos_right hj'.1 h1
    rw [neg_mul, e] at a
    have b : (j : ℝ) * N - 1 < v * t0 * N := by linarith
    have c := mul_lt_mul_of_pos_right b (show (0 : ℝ) < (N : ℝ) - 9 by linarith)
    have d : (v : ℝ) * (t0 * (((N : ℝ) - 9) * N)) ≤ v * ((N : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left w2 hvr.le
    nlinarith
  have j1 : 1 ≤ j := by
    by_contra c
    have : j ≤ 0 := by omega
    have : (j : ℝ) ≤ 0 := by exact_mod_cast this
    have : (j : ℝ) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this h1.le
    have : (v : ℝ) < 1 := by linarith
    have : v < 1 := by exact_mod_cast this
    omega
  rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | j3
  · rw [Int.cast_one] at hj
    exact Or.inl (Or.inl (index_one N hN v t0 ht0 hj))
  · push_cast at vup vlo
    have v2 : v < 2 * N + 1 := by exact_mod_cast vup
    have v17 : 2 * N < v + 18 := by
      have : (2 * (N : ℝ) - 18) * ((N : ℝ) - 1) < v * ((N : ℝ) - 1) := by nlinarith
      have := lt_of_mul_lt_mul_right this (by linarith : (0 : ℝ) ≤ (N : ℝ) - 1)
      have : (2 * N : ℝ) < v + 18 := by linarith
      exact_mod_cast this
    -- reduction to a pivot `p` containing the whole bad set
    have fin : ∀ p : ℕ, 0 < p →
        (∀ t ∈ window N, |(v : ℝ) * t - 2| < 1 / N → |(p : ℝ) * t - 1| < 1 / N) →
        ∃ a ≤ 8, ∀ t ∈ window N, Bad N v t → Bad N (N - a) t := by
      intro p _ hc
      have at0 := hc t0 ht0 (by simpa using idx t0 ht0 b0)
      obtain ⟨a, a8, pa⟩ := index_one N hN p t0 ht0 at0
      refine ⟨a, a8, fun t ht b => ?_⟩
      rw [← pa]
      exact (bad_iff _ _ _).2 ⟨1, by
        rw [Int.cast_one]; exact hc t ht (by simpa using idx t ht b)⟩
    rcases Nat.even_or_odd' v with ⟨q, hq | hq⟩
    · refine Or.inr (fin q (by omega) (fun t _ h => ?_))
      have : (v : ℝ) * t - 2 = 2 * ((q : ℝ) * t - 1) := by rw [hq]; push_cast; ring
      rw [this, abs_mul, abs_two] at h
      have := abs_nonneg ((q : ℝ) * t - 1)
      linarith
    · have : v + 1 = 2 * N ∨ v + 17 = 2 * N ∨
          (∃ a, 1 ≤ a ∧ a ≤ 7 ∧ v = 2 * N - 2 * a - 1) := by
        by_cases c1 : v + 1 = 2 * N
        · exact Or.inl c1
        by_cases c2 : v + 17 = 2 * N
        · exact Or.inr (Or.inl c2)
        exact Or.inr (Or.inr ⟨N - q - 1, by omega, by omega, by omega⟩)
      rcases this with c | c | c
      · refine Or.inr (fin (N - 1) (by omega) (fun t _ h => ?_))
        have vr : (v : ℝ) = 2 * N - 1 := by
          have : ((v + 1 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by rw [c]
          push_cast at this; linarith
        refine contain v (N - 1) 2 N t hv (by omega) (by omega) ?_ ?_ (by simpa using h)
        · rw [Nat.cast_sub (by omega), vr]; push_cast; nlinarith
        · rw [Nat.cast_sub (by omega), vr]; push_cast; nlinarith
      · refine Or.inr (fin (N - 8) (by omega) (fun t ht h => ?_))
        have vr : (v : ℝ) = 2 * N - 17 := by
          have : ((v + 17 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by rw [c]
          push_cast at this; linarith
        obtain ⟨_, u2⟩ := (mem_window N hN t).1 ht
        have pr : ((N - 8 : ℕ) : ℝ) = (N : ℝ) - 8 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [pr]
        have a := mul_lt_mul_of_pos_right (abs_lt.1 h).1 h1
        rw [neg_mul, e, vr] at a
        rw [abs_lt]
        have lo : (N : ℝ) - 1 < ((N : ℝ) - 8) * t * N := by
          have : (2 * (N : ℝ) - 17) * ((N : ℝ) - 1)
              < (2 * (N : ℝ) - 17) * (((N : ℝ) - 8) * t * N) := by
            have b : 2 * (N : ℝ) - 1 < (2 * (N : ℝ) - 17) * t * N := by linarith
            have := mul_lt_mul_of_pos_left b (show (0 : ℝ) < (N : ℝ) - 8 by linarith)
            nlinarith
          exact lt_of_mul_lt_mul_left this (by linarith)
        have hi : ((N : ℝ) - 8) * t * N < N + 1 := by
          have : ((N : ℝ) - 9) * (((N : ℝ) - 8) * t * N)
              < ((N : ℝ) - 9) * (N + 1) := by
            have := mul_le_mul_of_nonneg_left u2 (show (0 : ℝ) ≤ (N : ℝ) - 8 by linarith)
            nlinarith
          exact lt_of_mul_lt_mul_left this (by linarith)
        constructor
        · have : -(1 / (N : ℝ)) * N < (((N : ℝ) - 8) * t - 1) * N := by
            rw [neg_mul, e]; linarith
          exact lt_of_mul_lt_mul_right this h1.le
        · have : (((N : ℝ) - 8) * t - 1) * N < 1 / (N : ℝ) * N := by rw [e]; linarith
          exact lt_of_mul_lt_mul_right this h1.le
      · exact Or.inl (Or.inr (Or.inl c))
  · right
    have j3r : (3 : ℝ) ≤ j := by exact_mod_cast j3
    have jN : (3 * N : ℝ) ≤ (j : ℝ) * N := mul_le_mul_of_nonneg_right j3r h1.le
    have d1 : (0 : ℝ) < (j : ℝ) * N - 1 := by linarith
    have d2 : (0 : ℝ) < (j : ℝ) * N + 1 := by linarith
    set x : ℝ := ((N : ℝ) - 1) * v / ((j : ℝ) * N - 1) with hx
    set p : ℕ := ⌈x⌉₊ with hp
    have x0 : 0 < x := div_pos (mul_pos (by linarith) hvr) d1
    have p0 : 0 < p := Nat.ceil_pos.2 x0
    have pge : x ≤ p := Nat.le_ceil _
    have plt : (p : ℝ) < x + 1 := Nat.ceil_lt_add_one x0.le
    have lo : ((N : ℝ) - 1) * v ≤ p * ((j : ℝ) * N - 1) := (div_le_iff₀ d1).1 pge
    have core : (j * (N : ℝ) - 1) * ((j : ℝ) * N + 1) ≤ 2 * N * ((j : ℝ) - 1) * v := by
      have poly : ((N : ℝ) - 1) * ((j : ℝ) * N + 1) ≤ 2 * N * ((j : ℝ) - 1) * ((N : ℝ) - 9) := by
        have a1 : (0 : ℝ) ≤ ((j : ℝ) - 3) * ((N : ℝ) ^ 2 - 17 * N) :=
          mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      have a := mul_le_mul_of_nonneg_left poly d1.le
      have b : 2 * N * ((j : ℝ) - 1) * (((j : ℝ) * N - 1) * ((N : ℝ) - 9))
          ≤ 2 * N * ((j : ℝ) - 1) * (v * ((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left vlo.le (mul_nonneg (by linarith) (by linarith))
      have : ((j * (N : ℝ) - 1) * ((j : ℝ) * N + 1)) * ((N : ℝ) - 1)
          ≤ (2 * N * ((j : ℝ) - 1) * v) * ((N : ℝ) - 1) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hi : (p : ℝ) * ((j : ℝ) * N + 1) ≤ ((N : ℝ) + 1) * v := by
      have a := mul_lt_mul_of_pos_right plt (mul_pos d1 d2)
      have xe : x * ((j : ℝ) * N - 1) = ((N : ℝ) - 1) * v := by
        rw [hx, div_mul_cancel₀ _ d1.ne']
      have : ((p : ℝ) * ((j : ℝ) * N + 1)) * ((j : ℝ) * N - 1)
          ≤ (((N : ℝ) + 1) * v) * ((j : ℝ) * N - 1) := by
        have e2 : (x + 1) * (((j : ℝ) * N - 1) * ((j : ℝ) * N + 1))
            = ((N : ℝ) - 1) * v * ((j : ℝ) * N + 1)
              + ((j : ℝ) * N - 1) * ((j : ℝ) * N + 1) := by
          rw [← xe]; ring
        nlinarith
      exact le_of_mul_le_mul_right this d1
    have cont : ∀ t ∈ window N, Bad N v t → |(p : ℝ) * t - 1| < 1 / N := fun t ht b =>
      contain v p j N t hv p0 (by omega) lo hi (idx t ht b)
    obtain ⟨a, a8, pa⟩ := index_one N hN p t0 ht0 (cont t0 ht0 b0)
    refine ⟨a, a8, fun t ht b => ?_⟩
    rw [← pa]
    exact (bad_iff _ _ _).2 ⟨1, by rw [Int.cast_one]; exact cont t ht b⟩

/-! ### Pivots and half-pivots in the coordinate `X` -/

/-- `t = 1/(N - X)`. -/
noncomputable def tX (N : ℕ) (X : ℝ) : ℝ := 1 / ((N : ℝ) - X)

theorem holeT_tX (N x : ℕ) (u : ℝ) : holeT N x u = tX N (x + u / N) := by
  unfold holeT tX; rw [sub_add_eq_sub_sub]

theorem ratio (N : ℕ) (w k X : ℝ) (hN : (0 : ℝ) < N) (h : (0 : ℝ) < (N : ℝ) - X) :
    |w * tX N X - k| < 1 / N ↔
      -((N : ℝ) - X) < (w - k * ((N : ℝ) - X)) * N ∧
        (w - k * ((N : ℝ) - X)) * N < (N : ℝ) - X := by
  have e : w * tX N X - k = (w - k * ((N : ℝ) - X)) / ((N : ℝ) - X) := by
    unfold tX; rw [mul_one_div, eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
  rw [e, abs_div, abs_of_pos h, div_lt_iff₀ h, one_div_mul_eq_div, lt_div_iff₀ hN]
  have : |w - k * ((N : ℝ) - X)| * N = |(w - k * ((N : ℝ) - X)) * N| := by
    rw [abs_mul, Nat.abs_cast]
  rw [this, abs_lt]

/-- `X` ranges over the window. -/
def InX (N : ℕ) (X : ℝ) : Prop := 0 ≤ X ∧ X * ((N : ℝ) - 1) ≤ 8 * N

theorem InX.bounds {N : ℕ} {X : ℝ} (hN : 297 ≤ N) (h : InX N X) : X ≤ 9 := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  by_contra c
  have := mul_lt_mul_of_pos_right (not_le.1 c) (show (0 : ℝ) < (N : ℝ) - 1 by linarith)
  have := h.2
  linarith

theorem tX_window (N : ℕ) (hN : 297 ≤ N) (X : ℝ) (h : InX N X) : tX N X ∈ window N := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have X9 := h.bounds hN
  have d : (0 : ℝ) < (N : ℝ) - X := by linarith
  rw [mem_window N hN]
  unfold tX
  rw [one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀ d, div_le_iff₀ d]
  exact ⟨by linarith [h.1], by nlinarith [h.2]⟩

theorem window_tX (N : ℕ) (hN : 297 ≤ N) (t : ℝ) (ht : t ∈ window N) :
    InX N ((N : ℝ) - 1 / t) ∧ t = tX N ((N : ℝ) - 1 / t) := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have t0 := window_pos N hN t ht
  obtain ⟨a, b⟩ := (mem_window N hN t).1 ht
  have inv : 1 / t * t = 1 := by field_simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : 1 / t ≤ N := by rw [div_le_iff₀ t0]; linarith
    linarith
  · have : ((N : ℝ) - 9) * N ≤ ((N : ℝ) - 1) * (1 / t) := by
      rw [mul_one_div, le_div_iff₀ t0]; linarith
    nlinarith
  · unfold tX; rw [sub_sub_cancel, one_div_one_div]

theorem pivot_X (N a : ℕ) (hN : 297 ≤ N) (ha : a ≤ 8) (X : ℝ) (h : InX N X) :
    Bad N (N - a) (tX N X) ↔
      (N : ℝ) * ((a : ℝ) - 1) < X * ((N : ℝ) - 1) ∧
        X * ((N : ℝ) + 1) < N * ((a : ℝ) + 1) := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have X9 := h.bounds hN
  have d : (0 : ℝ) < (N : ℝ) - X := by linarith
  have ar : (a : ℝ) ≤ 8 := by exact_mod_cast ha
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have cst : ((N - a : ℕ) : ℝ) = (N : ℝ) - a := by rw [Nat.cast_sub (by omega)]
  have key : |((N - a : ℕ) : ℝ) * tX N X - 1| < 1 / N ↔
      (N : ℝ) * ((a : ℝ) - 1) < X * ((N : ℝ) - 1) ∧
        X * ((N : ℝ) + 1) < N * ((a : ℝ) + 1) := by
    rw [ratio N _ 1 X h1 d, cst]
    constructor <;> rintro ⟨p, q⟩ <;> constructor <;> linarith
  rw [← key, bad_iff]
  constructor
  · rintro ⟨z, hz⟩
    have : z = 1 := by
      have w := tX_window N hN X h
      obtain ⟨u1, u2⟩ := (mem_window N hN _).1 w
      have tp := window_pos N hN _ w
      have hz' := abs_lt.1 hz
      have e : 1 / (N : ℝ) * N = 1 := by field_simp
      have lo := mul_lt_mul_of_pos_right hz'.2 h1
      have hi := mul_lt_mul_of_pos_right hz'.1 h1
      rw [e] at lo
      rw [neg_mul, e, cst] at hi
      rw [cst] at lo
      have z0 : (0 : ℝ) < z := by
        have : (N : ℝ) - 8 ≤ ((N : ℝ) - a) * (tX N X * N) := by
          have := le_mul_of_one_le_right (show (0 : ℝ) ≤ (N : ℝ) - a by linarith) u1
          linarith
        have : 0 < (z : ℝ) * N := by nlinarith
        exact pos_of_mul_pos_left this h1.le
      have z2 : (z : ℝ) < 2 := by
        have a1 : ((N : ℝ) - a) * (tX N X * (((N : ℝ) - 9) * N))
            ≤ (N : ℝ) * ((N : ℝ) - 1) :=
          mul_le_mul (by linarith) u2 (mul_nonneg tp.le (mul_nonneg (by linarith) h1.le))
            h1.le
        have a2 : ((N : ℝ) - a) * tX N X * N * ((N : ℝ) - 9)
            ≤ (N : ℝ) * ((N : ℝ) - 1) := by linarith
        have a3 : ((z : ℝ) * N - 1) * ((N : ℝ) - 9)
            < (N : ℝ) * ((N : ℝ) - 1) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by linarith)) a2
        by_contra c
        have : (2 : ℝ) * N ≤ z * N := mul_le_mul_of_nonneg_right (not_lt.1 c) h1.le
        have : (2 * (N : ℝ) - 1) * ((N : ℝ) - 9) ≤ ((z : ℝ) * N - 1) * ((N : ℝ) - 9) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      have : 0 < z := by exact_mod_cast z0
      have : z < 2 := by exact_mod_cast z2
      omega
    rw [this, Int.cast_one] at hz
    exact hz
  · exact fun hh => ⟨1, by rwa [Int.cast_one]⟩

theorem half_X (N a : ℕ) (hN : 297 ≤ N) (ha1 : 1 ≤ a) (ha : a ≤ 7) (X : ℝ) (h : InX N X) :
    Bad N (2 * N - 2 * a - 1) (tX N X) ↔
      2 * (a : ℝ) * N < X * (2 * (N : ℝ) - 1) ∧
        X * (2 * (N : ℝ) + 1) < N * (2 * (a : ℝ) + 2) := by
  have hNr : (297 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N := by linarith
  have X9 := h.bounds hN
  have d : (0 : ℝ) < (N : ℝ) - X := by linarith
  have ar : (a : ℝ) ≤ 7 := by exact_mod_cast ha
  have a0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have cst : ((2 * N - 2 * a - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 * a - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have key : |((2 * N - 2 * a - 1 : ℕ) : ℝ) * tX N X - 2| < 1 / N ↔
      2 * (a : ℝ) * N < X * (2 * (N : ℝ) - 1) ∧
        X * (2 * (N : ℝ) + 1) < N * (2 * (a : ℝ) + 2) := by
    rw [ratio N _ 2 X h1 d, cst]
    constructor <;> rintro ⟨p, q⟩ <;> constructor <;> linarith
  rw [← key, bad_iff]
  constructor
  · rintro ⟨z, hz⟩
    have : z = 2 := by
      have w := tX_window N hN X h
      obtain ⟨u1, u2⟩ := (mem_window N hN _).1 w
      have tp := window_pos N hN _ w
      have hz' := abs_lt.1 hz
      have e : 1 / (N : ℝ) * N = 1 := by field_simp
      have lo := mul_lt_mul_of_pos_right hz'.2 h1
      have hi := mul_lt_mul_of_pos_right hz'.1 h1
      rw [e] at lo
      rw [neg_mul, e, cst] at hi
      rw [cst] at lo
      have v0 : (0 : ℝ) ≤ 2 * (N : ℝ) - 2 * a - 1 := by linarith
      have z0 : (1 : ℝ) < z := by
        have : 2 * (N : ℝ) - 15 ≤ (2 * (N : ℝ) - 2 * a - 1) * (tX N X * N) := by
          have := le_mul_of_one_le_right v0 u1
          linarith
        have : (1 : ℝ) * N < (z : ℝ) * N := by nlinarith
        exact lt_of_mul_lt_mul_right this h1.le
      have z2 : (z : ℝ) < 3 := by
        have a1 : (2 * (N : ℝ) - 2 * a - 1) * (tX N X * (((N : ℝ) - 9) * N))
            ≤ (2 * (N : ℝ) - 3) * ((N : ℝ) - 1) :=
          mul_le_mul (by linarith) u2 (mul_nonneg tp.le (mul_nonneg (by linarith) h1.le))
            (by linarith)
        have a2 : (2 * (N : ℝ) - 2 * a - 1) * tX N X * N * ((N : ℝ) - 9)
            ≤ (2 * (N : ℝ) - 3) * ((N : ℝ) - 1) := by linarith
        have a3 : ((z : ℝ) * N - 1) * ((N : ℝ) - 9)
            < (2 * (N : ℝ) - 3) * ((N : ℝ) - 1) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by linarith)) a2
        by_contra c
        have : (3 : ℝ) * N ≤ z * N := mul_le_mul_of_nonneg_right (not_lt.1 c) h1.le
        have : (3 * (N : ℝ) - 1) * ((N : ℝ) - 9) ≤ ((z : ℝ) * N - 1) * ((N : ℝ) - 9) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      have : 1 < z := by exact_mod_cast z0
      have : z < 3 := by exact_mod_cast z2
      omega
    rw [this] at hz
    exact_mod_cast hz
  · exact fun hh => ⟨2, by exact_mod_cast hh⟩

end J8
