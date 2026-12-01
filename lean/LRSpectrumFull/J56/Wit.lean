/- The two-speed witness lemma (Lemma W, stated per pivot), general k. -/
import LRSpectrumFull.J56.Core

namespace LRSpectrumFull.J56

open LRSpectrumFull.J3 MeasureTheory Set

/-- A closed interval on which `w` is always bad is shorter than `2/(N w)`. -/
theorem bad_len {N w : ℕ} (hN : 2 ≤ N) (hw : 0 < w) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ¬ Good N (w * t)) : (b - a) * (N * w) < 2 := by
  by_contra hc
  obtain ⟨t, ht, hg⟩ := lemma6 hN hw a (b - a) (by linarith) (by nlinarith)
  rw [add_sub_cancel] at ht
  exact h t ht hg

/-- Two bad points closer than `1 - 2/N` (in the image) lie in one bad interval, so every
point between them is bad. -/
theorem bad_between {N : ℕ} (hN : 0 < N) {x y u : ℝ} (hx : ¬ Good N x) (hy : ¬ Good N y)
    (h1 : x ≤ u) (h2 : u ≤ y) (hd : y - x + 2 / N < 1) : ¬ Good N u := by
  obtain ⟨z, z1, z2⟩ := near_of_not_good hx
  obtain ⟨z', z3, z4⟩ := near_of_not_good hy
  have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
  have hz : z = z' := by
    have a : ((z' : ℝ) - z) < 1 := by linarith
    have b : (-1 : ℝ) < (z' : ℝ) - z := by linarith
    have a' : z' - z < 1 := by exact_mod_cast a
    have b' : -1 < z' - z := by exact_mod_cast b
    omega
  subst hz
  rintro ⟨k, k1, k2⟩
  have a : (k : ℝ) < z := by linarith
  have b : (z : ℝ) < (k : ℝ) + 1 := by linarith
  have a' : k < z := by exact_mod_cast a
  have b' : z < k + 1 := by exact_mod_cast b
  omega

/-- An integer is bad, as is anything within `1/N` of it. -/
theorem bad_near {N : ℕ} (hN : 0 < N) {x : ℝ} {z : ℤ} (h1 : (z : ℝ) - 1 / N < x)
    (h2 : x < z + 1 / N) : ¬ Good N x := by
  rintro ⟨k, k1, k2⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have he : (0 : ℝ) < 1 / N := by positivity
  have a : (k : ℝ) < z := by linarith
  have b : (z : ℝ) < (k : ℝ) + 1 := by linarith
  have a' : k < z := by exact_mod_cast a
  have b' : z < k + 1 := by exact_mod_cast b
  omega

/-- A point at distance exactly `1/N` from an integer, either side, is good. -/
theorem good_edge {N : ℕ} (hN : 2 ≤ N) (z : ℤ) :
    Good N ((z : ℝ) + 1 / N) ∧ Good N ((z : ℝ) - 1 / N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (1 : ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNr
  refine ⟨⟨z, le_rfl, by linarith⟩, ⟨z - 1, ?_, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

section
variable {N q x y : ℕ} {t0 dm dp : ℝ}

/-- Data of the pivot `t0` with the interval `[t0 - dm, t0 + dp]`, covered by two speeds. -/
structure Cover (N x y : ℕ) (t0 dm dp : ℝ) : Prop where
  hN : 11 ≤ N
  hx : 0 < x
  hy : 0 < y
  hm : 0 < dm
  hp : 0 < dp
  cov : ∀ t, t0 - dm ≤ t → t ≤ t0 + dp → ¬ (Good N (x * t) ∧ Good N (y * t))

theorem Cover.swap {N x y : ℕ} {t0 dm dp : ℝ} (c : Cover N x y t0 dm dp) :
    Cover N y x t0 dm dp :=
  ⟨c.hN, c.hy, c.hx, c.hm, c.hp, fun t a b g => c.cov t a b ⟨g.2, g.1⟩⟩

/-- "Small": at most one bad interval of the speed meets the interval. -/
def Small (N s : ℕ) (dm dp : ℝ) : Prop := (s : ℝ) * (dm + dp) + 2 / N < 1

theorem not_two_big (c : Cover N x y t0 dm dp) (bx : ¬ Small N x dm dp)
    (by' : ¬ Small N y dm dp) : False := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) c.hN
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast c.hN
  have hN0 : (0 : ℝ) < N := by linarith
  set l := dm + dp with hl
  have hl0 : 0 < l := by have := c.hm; have := c.hp; positivity
  have key : ∀ s : ℕ, 0 < s → ¬ Small N s dm dp → BndS N s l ≤ 4 * l / N := by
    intro s hs hb
    have hsr : (0 : ℝ) < s := by exact_mod_cast hs
    unfold Small at hb
    rw [← hl] at hb
    have h1 : (N : ℝ) - 2 ≤ s * l * N := by
      have := mul_le_mul_of_nonneg_right (not_lt.1 hb) hN0.le
      have e : ((s : ℝ) * l + 2 / N) * N = s * l * N + 2 := by field_simp
      rw [e, one_mul] at this; linarith
    have h2 : 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * s) ≤ 2 * l / N := by
      rw [div_le_div_iff₀ (by positivity) hN0]
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * N by positivity)
      linear_combination this
    unfold BndS
    have e : 4 * l / (N : ℝ) = 2 * l / N + 2 * l / N := by ring
    rw [e]; linarith
  have h := le_sum_of_coveredS hN2 (t0 - dm) l hl0.le [x, y]
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [c.hx, c.hy])
    (by
      intro t ht
      have := c.cov t ht.1 (by have := ht.2; rw [hl] at this; linarith)
      by_contra hc
      push Not at hc
      exact this ⟨hc x (by simp), hc y (by simp)⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have hx := key x c.hx bx
  have hy := key y c.hy by'
  have : 4 * l / (N : ℝ) + 4 * l / N < l := by
    rw [← add_div, div_lt_iff₀ hN0]
    nlinarith
  linarith

/-- The pivot `t0` is good for the speeds not divisible by `q`. -/
def Pivot (N q : ℕ) (t0 : ℝ) : Prop :=
  0 < q ∧ q < N ∧ t0 = 1 / (q : ℝ)

theorem pivot_nd {s : ℕ} (p : Pivot N q t0) (h : ¬ q ∣ s) : Good N (s * t0) := by
  rw [p.2.2]; exact pivot_good p.1 p.2.1.le h

/-- At least one of the two speeds is divisible by the pivot modulus. -/
theorem one_dvd (p : Pivot N q t0) (c : Cover N x y t0 dm dp) : q ∣ x ∨ q ∣ y := by
  by_contra h
  push Not at h
  exact c.cov t0 (by have := c.hm; linarith) (by have := c.hp; linarith)
    ⟨pivot_nd p h.1, pivot_nd p h.2⟩

/-- At `t0` a multiple of `q` is an integer. -/
theorem pivot_int {s : ℕ} (p : Pivot N q t0) (h : q ∣ s) : ∃ z : ℤ, (s : ℝ) * t0 = z := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ), ?_⟩
  have : (q : ℝ) ≠ 0 := by
    have : 0 < q := p.1
    positivity
  rw [p.2.2, hk]; push_cast; field_simp

/-- Radius of the centred bad interval. -/
theorem rad_spec {N s : ℕ} (hN : 0 < N) (hs : 0 < s) :
    (s : ℝ) * (1 / ((N : ℝ) * s)) = 1 / N ∧ 0 < 1 / ((N : ℝ) * s) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  exact ⟨by field_simp, by positivity⟩

theorem edge_good {N s : ℕ} (p : Pivot N q t0) (hN : 11 ≤ N) (hs : 0 < s) (h : q ∣ s) :
    Good N (s * (t0 - 1 / ((N : ℝ) * s))) ∧ Good N (s * (t0 + 1 / ((N : ℝ) * s))) := by
  obtain ⟨z, hz⟩ := pivot_int p h
  have r := (rad_spec (N := N) (s := s) (by omega) hs).1
  rw [mul_sub, mul_add, hz, r]
  exact ⟨(good_edge (le_trans (by norm_num) hN) z).2,
    (good_edge (le_trans (by norm_num) hN) z).1⟩

/-- The mixed case: `x` large, `y` small. Then `q ∣ y` and `y` is below the witness bound. -/
theorem mixed (p : Pivot N q t0) (c : Cover N x y t0 dm dp) (bx : ¬ Small N x dm dp)
    (sy : Small N y dm dp) (h1 : dm + dp ≤ ((N : ℝ) - 2) * dm)
    (h2 : dm + dp ≤ ((N : ℝ) - 2) * dp) :
    q ∣ y ∧ ((y : ℝ) * (N * min dm dp) ≤ 1 ∨
      (y : ℝ) * (N * (max dm dp - 2 * (dm + dp) / ((N : ℝ) - 2))) ≤ 1) := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) c.hN
  have hN0 : 0 < N := by omega
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast c.hN
  have hNr0 : (0 : ℝ) < N := by linarith
  have hxr : (0 : ℝ) < x := by exact_mod_cast c.hx
  have hyr : (0 : ℝ) < y := by exact_mod_cast c.hy
  have hm := c.hm
  have hp := c.hp
  set l := dm + dp with hl
  have hN2r : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  -- the radius of the large speed
  set ρ : ℝ := 1 / ((N : ℝ) * x) with hρ
  have hρ0 : 0 < ρ := (rad_spec hN0 c.hx).2
  have hbig : (N : ℝ) - 2 ≤ x * l * N := by
    unfold Small at bx
    rw [← hl] at bx
    have := mul_le_mul_of_nonneg_right (not_lt.1 bx) hNr0.le
    have e : ((x : ℝ) * l + 2 / N) * N = x * l * N + 2 := by field_simp
    rw [e, one_mul] at this; linarith
  have hρl : ρ * ((N : ℝ) - 2) ≤ l := by
    rw [hρ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linear_combination hbig
  have hρm : ρ ≤ dm := by
    refine le_of_mul_le_mul_right (a := (N : ℝ) - 2) ?_ hN2r
    nlinarith [hρl]
  have hρp : ρ ≤ dp := by
    refine le_of_mul_le_mul_right (a := (N : ℝ) - 2) ?_ hN2r
    nlinarith [hρl]
  have hsmall : (y : ℝ) * l + 2 / N < 1 := by
    unfold Small at sy; rwa [← hl] at sy
  have hy : q ∣ y := by
    by_contra hy
    have gy := pivot_nd p hy
    have hx : q ∣ x := (one_dvd p c).resolve_right hy
    obtain ⟨e1, e2⟩ := edge_good p c.hN c.hx hx
    rw [← hρ] at e1 e2
    have by1 : ¬ Good N (y * (t0 - ρ)) := fun g =>
      c.cov (t0 - ρ) (by linarith) (by linarith) ⟨e1, g⟩
    have by2 : ¬ Good N (y * (t0 + ρ)) := fun g =>
      c.cov (t0 + ρ) (by linarith) (by linarith) ⟨e2, g⟩
    refine bad_between hN0 by1 by2 (u := y * t0)
      (mul_le_mul_of_nonneg_left (by linarith) hyr.le)
      (mul_le_mul_of_nonneg_left (by linarith) hyr.le) ?_ gy
    have e : (y : ℝ) * (t0 + ρ) - y * (t0 - ρ) = y * (2 * ρ) := by ring
    rw [e]
    have h3 : 2 * ρ ≤ l := by rw [hl]; linarith
    have := mul_le_mul_of_nonneg_left h3 hyr.le
    linarith
  refine ⟨hy, ?_⟩
  set σ : ℝ := 1 / ((N : ℝ) * y) with hσ
  have hσ0 : 0 < σ := (rad_spec hN0 c.hy).2
  have hσy : (y : ℝ) * σ = 1 / N := (rad_spec hN0 c.hy).1
  rcases le_or_gt (min dm dp) σ with hcase | hcase
  · left
    rw [hσ, le_div_iff₀ (by positivity)] at hcase
    linear_combination hcase
  right
  have hσm : σ < dm := lt_of_lt_of_le hcase (min_le_left _ _)
  have hσp : σ < dp := lt_of_lt_of_le hcase (min_le_right _ _)
  -- `max - σ < 2 l / (N - 2)`
  suffices H : ∀ d, (d = dm ∨ d = dp) → (d - σ) * ((N : ℝ) - 2) < 2 * l by
    have hmax : (max dm dp - σ) * ((N : ℝ) - 2) < 2 * l := by
      rcases max_choice dm dp with h | h <;> rw [h]
      exacts [H _ (Or.inl rfl), H _ (Or.inr rfl)]
    have e1 : max dm dp - 2 * l / ((N : ℝ) - 2) ≤ σ := by
      have : max dm dp - σ < 2 * l / ((N : ℝ) - 2) := by
        rw [lt_div_iff₀ hN2r]; exact hmax
      linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hNr0.le) hyr.le
    have e : (y : ℝ) * (N * σ) = 1 := by
      have : (y : ℝ) * (N * σ) = N * (y * σ) := by ring
      rw [this, hσy]; field_simp
    linarith
  intro d hd
  have gy_edge := edge_good p c.hN c.hy hy
  rw [← hσ] at gy_edge
  obtain ⟨z, hz⟩ := pivot_int p hy
  have hyl : (y : ℝ) * l < 1 - 2 / N := by linarith
  have hlen : (d - σ) * (N * x) < 2 → (d - σ) * ((N : ℝ) - 2) < 2 * l := by
    intro h
    rcases le_or_gt (d - σ) 0 with h0 | h0
    · have := mul_nonpos_of_nonpos_of_nonneg h0 hN2r.le
      have : 0 < l := by rw [hl]; linarith
      linarith
    have h1 : (d - σ) * ((N : ℝ) - 2) ≤ (d - σ) * (x * l * N) :=
      mul_le_mul_of_nonneg_left hbig h0.le
    have h2 : (d - σ) * (N * x) * l < 2 * l :=
      mul_lt_mul_of_pos_right h (by rw [hl]; linarith)
    nlinarith
  apply hlen
  -- `y` is good on the whole side beyond its centred bad interval
  have gside : ∀ s, σ ≤ s → s ≤ l → Good N (y * (t0 + s)) ∧ Good N (y * (t0 - s)) := by
    intro s s1 s2
    have a1 : 1 / (N : ℝ) ≤ y * s := by
      rw [← hσy]; exact mul_le_mul_of_nonneg_left s1 hyr.le
    have a2 : (y : ℝ) * s ≤ 1 - 1 / N := by
      have := mul_le_mul_of_nonneg_left s2 hyr.le
      have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
      have : (0 : ℝ) < 1 / N := by positivity
      linarith
    constructor
    · rw [mul_add, hz]
      exact ⟨z, by linarith, by linarith⟩
    · rw [mul_sub, hz]
      refine ⟨z - 1, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
  rcases hd with rfl | rfl
  · have := bad_len hN2 c.hx (t0 - d) (t0 - σ) (by linarith) (by
      intro t ht gx
      have h := (gside (t0 - t) (by have := ht.2; linarith)
        (by have := ht.1; rw [hl]; linarith)).2
      rw [sub_sub_cancel] at h
      exact c.cov t ht.1 (by have := ht.2; linarith) ⟨gx, h⟩)
    have e : t0 - σ - (t0 - d) = d - σ := by ring
    rwa [e] at this
  · have := bad_len hN2 c.hx (t0 + σ) (t0 + d) (by linarith) (by
      intro t ht gx
      have h := (gside (t - t0) (by have := ht.1; linarith)
        (by have := ht.2; rw [hl]; linarith)).1
      rw [add_sub_cancel] at h
      exact c.cov t (by have := ht.1; linarith) ht.2 ⟨gx, h⟩)
    have e : t0 + d - (t0 + σ) = d - σ := by ring
    rwa [e] at this

/-- Both small: some multiple of `q` among the two has centred radius at least `min dm dp`. -/
theorem both_small (p : Pivot N q t0) (c : Cover N x y t0 dm dp) (sx : Small N x dm dp)
    (sy : Small N y dm dp) :
    (q ∣ x ∧ (x : ℝ) * (N * min dm dp) ≤ 1) ∨ (q ∣ y ∧ (y : ℝ) * (N * min dm dp) ≤ 1) := by
  have hN2 : 2 ≤ N := le_trans (by norm_num) c.hN
  have hN0 : 0 < N := by omega
  have hNr : (11 : ℝ) ≤ N := by exact_mod_cast c.hN
  have hNr0 : (0 : ℝ) < N := by linarith
  have hm := c.hm
  have hp := c.hp
  set d := min dm dp with hd
  have hd0 : 0 < d := lt_min hm hp
  have hdm : d ≤ dm := min_le_left _ _
  have hdp : d ≤ dp := min_le_right _ _
  by_contra hno
  rw [not_or] at hno
  -- if `q ∣ a` with small radius, then `b` is also a multiple of `q` with a larger radius
  have key : ∀ a b : ℕ, Cover N a b t0 dm dp → Small N b dm dp → q ∣ a →
      ¬ (a : ℝ) * (N * d) ≤ 1 → q ∣ b ∧ b < a := by
    intro a b c sb qa big
    have har : (0 : ℝ) < a := by exact_mod_cast c.hx
    have hbr : (0 : ℝ) < b := by exact_mod_cast c.hy
    set ρ : ℝ := 1 / ((N : ℝ) * a) with hρ
    have hρ0 : 0 < ρ := (rad_spec hN0 c.hx).2
    have hρd : ρ < d := by
      rw [hρ, div_lt_iff₀ (by positivity)]
      have := not_le.1 big
      linear_combination this
    obtain ⟨e1, e2⟩ := edge_good p c.hN c.hx qa
    rw [← hρ] at e1 e2
    have b1 : ¬ Good N (b * (t0 - ρ)) := fun g =>
      c.cov (t0 - ρ) (by linarith) (by linarith) ⟨e1, g⟩
    have b2 : ¬ Good N (b * (t0 + ρ)) := fun g =>
      c.cov (t0 + ρ) (by linarith) (by linarith) ⟨e2, g⟩
    have hsb : (b : ℝ) * (dm + dp) + 2 / N < 1 := sb
    have h2ρ : (b : ℝ) * (2 * ρ) ≤ b * (dm + dp) :=
      mul_le_mul_of_nonneg_left (by linarith) hbr.le
    have bb : ¬ Good N (b * t0) :=
      bad_between hN0 b1 b2 (u := b * t0)
        (mul_le_mul_of_nonneg_left (by linarith) hbr.le)
        (mul_le_mul_of_nonneg_left (by linarith) hbr.le) (by
          have e : (b : ℝ) * (t0 + ρ) - b * (t0 - ρ) = b * (2 * ρ) := by ring
          rw [e]; linarith)
    have qb : q ∣ b := by
      by_contra h
      exact bb (pivot_nd p h)
    refine ⟨qb, ?_⟩
    obtain ⟨z, hz⟩ := pivot_int p qb
    by_contra hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast not_lt.1 hab
    have : 1 / (N : ℝ) ≤ b * ρ := by
      rw [← (rad_spec (N := N) (s := a) hN0 c.hx).1, ← hρ]
      exact mul_le_mul_of_nonneg_right hab' hρ0.le
    have h2 : (b : ℝ) * ρ ≤ 1 - 1 / N := by
      have h3 : (b : ℝ) * ρ ≤ b * (dm + dp) :=
        mul_le_mul_of_nonneg_left (by linarith) hbr.le
      have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
      have : (0 : ℝ) < 1 / N := by positivity
      linarith
    apply b2
    rw [mul_add, hz]
    exact ⟨z, by linarith, by linarith⟩
  rcases one_dvd p c with h | h
  · have nx : ¬ (x : ℝ) * (N * d) ≤ 1 := fun a => hno.1 ⟨h, a⟩
    obtain ⟨qy, lt1⟩ := key x y c sy h nx
    have ny : ¬ (y : ℝ) * (N * d) ≤ 1 := fun a => hno.2 ⟨qy, a⟩
    obtain ⟨_, lt2⟩ := key y x c.swap sx qy ny
    omega
  · have ny : ¬ (y : ℝ) * (N * d) ≤ 1 := fun a => hno.2 ⟨h, a⟩
    obtain ⟨qx, lt1⟩ := key y x c.swap sx h ny
    have nx : ¬ (x : ℝ) * (N * d) ≤ 1 := fun a => hno.1 ⟨qx, a⟩
    obtain ⟨_, lt2⟩ := key x y c sy qx nx
    omega

/-- The witness property. -/
def IsWit (N q s : ℕ) (dm dp : ℝ) : Prop :=
  q ∣ s ∧ ((s : ℝ) * (N * min dm dp) ≤ 1 ∨
    (s : ℝ) * (N * (max dm dp - 2 * (dm + dp) / ((N : ℝ) - 2))) ≤ 1)

/-- **Lemma W** (one pivot): one of the two speeds is a witness. -/
theorem witness (p : Pivot N q t0) (c : Cover N x y t0 dm dp)
    (h1 : dm + dp ≤ ((N : ℝ) - 2) * dm) (h2 : dm + dp ≤ ((N : ℝ) - 2) * dp) :
    IsWit N q x dm dp ∨ IsWit N q y dm dp := by
  by_cases sx : Small N x dm dp <;> by_cases sy : Small N y dm dp
  · rcases both_small p c sx sy with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, Or.inl b⟩
    · exact Or.inr ⟨a, Or.inl b⟩
  · exact Or.inl (mixed p c.swap sy sx h1 h2)
  · exact Or.inr (mixed p c sx sy h1 h2)
  · exact (not_two_big c sx sy).elim

end

end LRSpectrumFull.J56
