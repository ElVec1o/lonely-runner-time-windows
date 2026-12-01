/- J(6), two big speeds, every `m ≥ 141`: classification of the four simple speeds. -/
import LRSpectrumFull.J6.Two6E
import LRSpectrumFull.J6.Assembly6

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

/-- Speeds in `[m+8, 2m]` or `[2m+15, 3m]` are good on the whole window. -/
theorem harmless2 {m s : ℕ} (hm : 141 ≤ m)
    (h : (m + 8 ≤ s ∧ s ≤ 2 * m) ∨ (2 * m + 15 ≤ s ∧ s ≤ 3 * m)) {t : ℝ}
    (ht : InW m t) : Good (m + 7) ((s : ℝ) * t) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  obtain ⟨t1, t2⟩ := ht
  have t0 : 0 ≤ t := le_trans (by positivity) t1
  have gen : ∀ k : ℕ, (k : ℝ) * (m + 7) + 1 ≤ s →
      (s : ℝ) * (m + 6) ≤ m * ((k + 1) * (m + 7) - 1) → Good (m + 7) ((s : ℝ) * t) := by
    intro k a b
    refine ⟨(k : ℤ), ?_, ?_⟩
    · rw [cast7, Int.cast_natCast]
      have h1 := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg (α := ℝ) s)
      refine le_trans ?_ h1
      have e : (k : ℝ) + 1 / ((m : ℝ) + 7) = (k * (m + 7) + 1) * (1 / (m + 7)) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    · rw [cast7, Int.cast_natCast]
      refine le_trans (mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg (α := ℝ) s)) ?_
      have e : (k : ℝ) + 1 - 1 / ((m : ℝ) + 7)
          = (m * ((k + 1) * (m + 7) - 1)) / (m * (m + 7)) := by field_simp
      rw [e, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right b (by positivity)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have ar : (m : ℝ) + 8 ≤ s := by exact_mod_cast a
    have br : (s : ℝ) ≤ 2 * m := by exact_mod_cast b
    refine gen 1 (by push_cast; linarith) ?_
    have := mul_le_mul_of_nonneg_right br (show (0:ℝ) ≤ (m : ℝ) + 6 by linarith)
    push_cast; nlinarith
  · have ar : 2 * (m : ℝ) + 15 ≤ s := by exact_mod_cast a
    have br : (s : ℝ) ≤ 3 * m := by exact_mod_cast b
    refine gen 2 (by push_cast; linarith) ?_
    have := mul_le_mul_of_nonneg_right br (show (0:ℝ) ≤ (m : ℝ) + 6 by linarith)
    push_cast; nlinarith

/-- A segment between adjacent pivots, good for all speeds but one far simple speed `x`,
cannot be covered with two big speeds. -/
theorem seg_far {m j x y z : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hj6 : j ≤ 6) (S : List ℕ)
    (hbx : m * (m + 5) < 6 * y) (hby : m * (m + 5) < 6 * z)
    (hx : 3 * m + 1 ≤ x) (hxT : 6 * x ≤ m * (m + 5))
    (hS : ∀ t : ℝ, 1 / ((m : ℝ) + j + 1) ≤ t → t ≤ 1 / ((m : ℝ) + j) →
      ∀ s ∈ S, s = x ∨ Good (m + 7) (s * t)) : Wit6 m (S ++ [y, z]) := by
  by_contra hno
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj6r : (j : ℝ) ≤ 6 := by exact_mod_cast hj6
  have xr : 3 * (m : ℝ) + 1 ≤ x := by exact_mod_cast hx
  have m0 : (0 : ℝ) < m := by linarith
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  set a : ℝ := 1 / ((m : ℝ) + j + 1) with ha
  set l : ℝ := 1 / (((m : ℝ) + j) * ((m : ℝ) + j + 1)) with hl
  have hal : a + l = 1 / ((m : ℝ) + j) := by rw [ha, hl]; field_simp
  have l0 : 0 ≤ l := by positivity
  have inw : ∀ t ∈ Icc a (a + l), InW m t := by
    intro t ht
    have p1 := pivot_inW (m := m) (j := j + 1) (by omega) (by omega) (by omega)
    have p2 := pivot_inW (m := m) (j := j) (by omega) hj (by omega)
    have e : (m : ℝ) + ((j + 1 : ℕ) : ℝ) = (m : ℝ) + j + 1 := by push_cast; ring
    rw [e] at p1
    exact ⟨le_trans p1.1 ht.1, le_trans (hal ▸ ht.2) p2.2⟩
  obtain ⟨E, e1, e2⟩ := zone_set6 (m := m) (s := x) (by omega) (by omega) hxT
  obtain ⟨F, f1, f0, f2⟩ := union_badS (N := m + 7) (by omega) a l l0 [y, z] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega)
  have hsub : Icc a (a + l) ⊆ E ∪ F := by
    intro t ht
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hno ⟨t, inw t ht, fun w hw => ?_⟩
    by_contra hb
    rcases List.mem_append.1 hw with hw | hw
    · rcases hS t ht.1 (hal ▸ ht.2) w hw with r | r
      · exact h.1 (e2 t (inw t ht) (r ▸ hb))
      · exact hb r
    · exact h.2 (f2 t ht ⟨w, hw, hb⟩)
  have e0 : (0 : ℝ) ≤ 2 / (((m : ℝ) + 7) * x) := by positivity
  have hv := le_trans (measure_mono (μ := volume) hsub)
    (le_trans (measure_union_le E F) (add_le_add e1 f1))
  rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_add e0 f0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg e0 f0)] at hv
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hv
  have b1 := bnd_big (m := m) (w := y) (by omega) hbx l
  have b2 := bnd_big (m := m) (w := z) (by omega) hby l
  have xb : 2 / (((m : ℝ) + 7) * x) ≤ 2 / (((m : ℝ) + 7) * (3 * m + 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left xr n0.le)
  have lb : 1 / (((m : ℝ) + 6) * ((m : ℝ) + 7)) ≤ l := by
    rw [hl]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  -- the numerical inequality
  have num : 2 / (((m : ℝ) + 7) * (3 * m + 1)) + 24 / (((m : ℝ) + 7) ^ 2 * m)
      < 1 / (((m : ℝ) + 6) * ((m : ℝ) + 7)) * (((m : ℝ) + 3) / ((m : ℝ) + 7)) := by
    have e : 1 / (((m : ℝ) + 6) * ((m : ℝ) + 7)) * (((m : ℝ) + 3) / ((m : ℝ) + 7))
          - (2 / (((m : ℝ) + 7) * (3 * m + 1)) + 24 / (((m : ℝ) + 7) ^ 2 * m))
        = (((m : ℝ) + 3) * (3 * m + 1) * m - 2 * ((m + 7) * (m + 6) * m)
            - 24 * ((m + 6) * (3 * m + 1)))
          / ((m + 6) * (m + 7) ^ 2 * (3 * m + 1) * m) := by
      field_simp; ring
    have p : 0 < ((m : ℝ) + 3) * (3 * m + 1) * m - 2 * ((m + 7) * (m + 6) * m)
            - 24 * ((m + 6) * (3 * m + 1)) := by
      obtain ⟨u, hu, hm'⟩ : ∃ u : ℝ, 0 ≤ u ∧ (m : ℝ) = u + 141 :=
        ⟨(m : ℝ) - 141, by linarith, by ring⟩
      rw [hm']; ring_nf; positivity
    have : 0 < (((m : ℝ) + 3) * (3 * m + 1) * m - 2 * ((m + 7) * (m + 6) * m)
            - 24 * ((m + 6) * (3 * m + 1)))
          / ((m + 6) * (m + 7) ^ 2 * (3 * m + 1) * m) := div_pos p (by positivity)
    linarith
  have scale : l * (((m : ℝ) + 3) / ((m : ℝ) + 7)) = l - 4 * l / ((m : ℝ) + 7) := by
    field_simp; ring
  have mono := mul_le_mul_of_nonneg_right lb
    (show (0:ℝ) ≤ ((m : ℝ) + 3) / ((m : ℝ) + 7) by positivity)
  have e24 : 24 / (((m : ℝ) + 7) ^ 2 * m)
      = 12 / (((m : ℝ) + 7) ^ 2 * m) + 12 / (((m : ℝ) + 7) ^ 2 * m) := by ring
  have e4 : 4 * l / ((m : ℝ) + 7) = 2 * l / ((m : ℝ) + 7) + 2 * l / ((m : ℝ) + 7) := by ring
  linarith

/-- The four pieces left by `m+2, m+4, m+6`: three full holes and the point `1/(m+7)`. -/
def Pc (m j : ℕ) (t : ℝ) : Prop :=
  (j = 7 ∧ t = 1 / ((m : ℝ) + 7)) ∨ (j ≤ 5 ∧ HoleSet m j (m + j + 1) (m + j - 1) t)

def pcs : List ℕ := [1, 3, 5, 7]

theorem full_ends {m j : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) (hj5 : j ≤ 5) {t : ℝ}
    (h : HoleSet m j (m + j + 1) (m + j - 1) t) :
    ((m : ℝ) + 7 + 1) / (((m : ℝ) + 7) * ((m : ℝ) + j + 1)) ≤ t ∧
      t ≤ ((m : ℝ) + 7 - 1) / (((m : ℝ) + 7) * ((m : ℝ) + j - 1)) := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
  have e1 : ((m + j + 1 : ℕ) : ℝ) = ((m : ℝ) + j) + 1 := by push_cast; ring
  have e2 : ((m + j - 1 : ℕ) : ℝ) = ((m : ℝ) + j) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : ((m + j : ℕ) : ℝ) = (m : ℝ) + j := by push_cast; ring
  refine hole_ends (n := (m : ℝ) + 7) (q := (m : ℝ) + j) (a := 7 - j) (by linarith)
    (by linarith) (by ring) ?_
  unfold HoleSet at h
  rw [e1, e2, e3, cast7] at h
  exact h

theorem pc_inW {m j : ℕ} (hm : 141 ≤ m) (hj : 1 ≤ j) {t : ℝ} (h : Pc m j t) : InW m t := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  rcases h with ⟨_, rfl⟩ | ⟨h5, h⟩
  · have := pivot_inW (m := m) (j := 7) (by omega) (by norm_num) le_rfl
    simpa using this
  · have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj5r : (j : ℝ) ≤ 5 := by exact_mod_cast h5
    exact hole_inW (by omega) (q := (m : ℝ) + j) (by linarith) (by linarith)
      (full_ends hm hj h5 h)

/-- Distinct pieces are farther apart than `2/((m+7)(m+6))`. -/
theorem pc_sep {m i k : ℕ} (hm : 141 ≤ m) (hi : 1 ≤ i) (hik : i + 2 ≤ k) (hk : k ≤ 7)
    (hi5 : i ≤ 5) {t t' : ℝ} (h : Pc m i t) (h' : Pc m k t') :
    2 / (((m : ℝ) + 7) * ((m : ℝ) + 6)) ≤ t - t' := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have hir : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi5r : (i : ℝ) ≤ 5 := by exact_mod_cast hi5
  have ikr : (i : ℝ) + 2 ≤ k := by exact_mod_cast hik
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  have q0 : (0 : ℝ) < (m : ℝ) + i + 1 := by linarith
  have lo : ((m : ℝ) + 7 + 1) / (((m : ℝ) + 7) * ((m : ℝ) + i + 1)) ≤ t := by
    rcases h with ⟨e, _⟩ | ⟨_, h⟩
    · omega
    · exact (full_ends hm hi hi5 h).1
  have sep : 2 / (((m : ℝ) + 7) * ((m : ℝ) + 6))
      ≤ 2 / (((m : ℝ) + 7) * ((m : ℝ) + i + 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos n0 q0)
      (mul_le_mul_of_nonneg_left (by linarith) n0.le)
  have hi' : t' ≤ ((m : ℝ) + 7 - 1) / (((m : ℝ) + 7) * ((m : ℝ) + i + 1)) := by
    rcases h' with ⟨e, rfl⟩ | ⟨h5, h'⟩
    · have : (i : ℝ) ≤ 5 := hi5r
      rw [div_le_div_iff₀ n0 (mul_pos n0 q0), one_mul]
      have := mul_le_mul_of_nonneg_left (show (m : ℝ) + i + 1 ≤ m + 7 - 1 by linarith) n0.le
      linear_combination this
    · refine le_trans (full_ends hm (by omega) h5 h').2 ?_
      refine div_le_div_of_nonneg_left (by linarith) (mul_pos n0 q0)
        (mul_le_mul_of_nonneg_left (by linarith) n0.le)
  have e : ((m : ℝ) + 7 + 1) / (((m : ℝ) + 7) * ((m : ℝ) + i + 1))
      - ((m : ℝ) + 7 - 1) / (((m : ℝ) + 7) * ((m : ℝ) + i + 1))
      = 2 / (((m : ℝ) + 7) * ((m : ℝ) + i + 1)) := by ring
  linarith

/-- A far simple speed is bad on at most one of the four pieces. -/
theorem pc_one {m x i k : ℕ} (hm : 141 ≤ m) (hx : 2 * m + 1 ≤ x) (hxT : 6 * x ≤ m * (m + 5))
    (hi : i ∈ pcs) (hk : k ∈ pcs) (ne : i ≠ k) {t t' : ℝ} (h : Pc m i t) (h' : Pc m k t')
    (b : ¬ Good (m + 7) (x * t)) (b' : ¬ Good (m + 7) (x * t')) : False := by
  have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
  have xr : 2 * (m : ℝ) + 1 ≤ x := by exact_mod_cast hx
  have x0 : (0 : ℝ) < x := by linarith
  have n0 : (0 : ℝ) < (m : ℝ) + 7 := by linarith
  have facts : ∀ i ∈ pcs, 1 ≤ i ∧ i ≤ 7 := by decide
  have shape : ∀ i ∈ pcs, ∀ k ∈ pcs, i ≠ k → (i + 2 ≤ k ∧ i ≤ 5) ∨ (k + 2 ≤ i ∧ k ≤ 5) := by
    decide
  obtain ⟨z, hz⟩ := zone6 (m := m) (s := x) (by omega) hxT
  have near : ∀ u : ℝ, InW m u → ¬ Good (m + 7) (x * u) →
      |(x : ℝ) * u - z| < 1 / ((m : ℝ) + 7) := by
    intro u hu hb
    rw [abs_lt]
    constructor
    · by_contra c
      exact hb (hz u hu (Or.inl (by linarith)))
    · by_contra c
      exact hb (hz u hu (Or.inr (by linarith)))
  have a := abs_lt.1 (near t (pc_inW hm (facts i hi).1 h) b)
  have a' := abs_lt.1 (near t' (pc_inW hm (facts k hk).1 h') b')
  have close : ∀ d : ℝ, 2 / (((m : ℝ) + 7) * ((m : ℝ) + 6)) ≤ d →
      2 / ((m : ℝ) + 7) ≤ x * d := by
    intro d hd
    have h1 := mul_le_mul_of_nonneg_left hd x0.le
    refine le_trans ?_ h1
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (mul_pos n0 (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 6 ≤ x by linarith)
      (show (0:ℝ) ≤ 2 * ((m : ℝ) + 7) by linarith)
    linarith
  have e2 : 2 / ((m : ℝ) + 7) = 1 / ((m : ℝ) + 7) + 1 / ((m : ℝ) + 7) := by ring
  rcases shape i hi k hk ne with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · have := close _ (pc_sep hm (facts i hi).1 s1 (facts k hk).2 s2 h h')
    rw [mul_sub] at this
    linarith [a.2, a'.1]
  · have := close _ (pc_sep hm (facts k hk).1 s1 (facts i hi).2 s2 h' h)
    rw [mul_sub] at this
    linarith [a.1, a'.2]

def fullDm (j : ℕ) : Dm := bif j == 7 then ⟨7, (0,0), (0,0)⟩ else ⟨j, (1, j+1), (1, j-1)⟩

theorem triples : ∀ b ∈ pcs,
    elim false [] ((pcs.filter (fun j => !(j == b))).map fullDm) = true ∧
      elim true [] ((pcs.filter (fun j => !(j == b))).map fullDm) = true := by decide

/-- The case `m+2, m+4, m+6` plus an arbitrary fourth speed. -/
theorem s3_case {m x y z : ℕ} (hm : 141 ≤ m) (S : List ℕ)
    (hbx : m * (m + 5) < 6 * y) (hby : m * (m + 5) < 6 * z)
    (hS : ∀ s ∈ S, s = m + 2 ∨ s = m + 4 ∨ s = m + 6 ∨ s = x)
    (hx : (∀ t, InW m t → Good (m + 7) ((x : ℝ) * t)) ∨
      (2 * m + 1 ≤ x ∧ 6 * x ≤ m * (m + 5))) : Wit6 m (S ++ [y, z]) := by
  by_contra hno
  have y0 : 0 < y := by omega
  have z0 : 0 < z := by omega
  have free : ∃ b ∈ pcs, ∀ j ∈ pcs, j ≠ b → ∀ t, Pc m j t → Good (m + 7) ((x : ℝ) * t) := by
    by_cases h : ∃ b ∈ pcs, ∃ t, Pc m b t ∧ ¬ Good (m + 7) ((x : ℝ) * t)
    · obtain ⟨b, hb, t, ht, nb⟩ := h
      refine ⟨b, hb, fun j hj ne t' ht' => ?_⟩
      by_contra c
      rcases hx with hx | hx
      · have facts : ∀ i ∈ pcs, 1 ≤ i := by decide
        exact c (hx t' (pc_inW hm (facts j hj) ht'))
      · exact pc_one hm hx.1 hx.2 hj hb ne ht' ht c nb
    · refine ⟨1, by decide, fun j hj _ t ht => ?_⟩
      by_contra c
      exact h ⟨j, hj, t, ht, c⟩
  obtain ⟨b, hb, good⟩ := free
  have allS : ∀ j ∈ pcs, j ≠ b → ∀ t, Pc m j t → (∀ s ∈ S, s ≠ x → Good (m + 7) (s * t)) →
      ∀ s ∈ S, Good (m + 7) ((s : ℝ) * t) := by
    intro j hj ne t ht h s hs
    by_cases c : s = x
    · rw [c]; exact good j hj ne t ht
    · exact h s hs c
  have geo : ∀ d ∈ (pcs.filter (fun j => !(j == b))).map fullDm, Geo m y z d := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    rw [List.mem_filter] at hj
    obtain ⟨hj, ne⟩ := hj
    have ne' : j ≠ b := by simpa using ne
    have jc : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 := by simpa [pcs] using hj
    by_cases j7 : j = 7
    · have e : fullDm j = ⟨7, (0,0), (0,0)⟩ := by rw [j7]; rfl
      rw [e]
      refine Or.inr ⟨rfl, ?_⟩
      by_contra c
      rw [not_or] at c
      have ht : Pc m j (1 / ((m : ℝ) + 7)) := Or.inl ⟨j7, rfl⟩
      have inw := pc_inW hm (by omega) ht
      have piv : ∀ w : ℕ, ¬ (m + 7) ∣ w → Good (m + 7) ((w : ℝ) * (1 / ((m : ℝ) + 7))) := by
        intro w hw
        have := pivot7_good (m := m) (j := 7) (w := w) (by omega) le_rfl hw
        simpa using this
      refine hno ⟨_, inw, fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · refine allS j hj ne' _ ht (fun s hs nx => piv s (fun hd => ?_)) w hw
        have : s = m + 2 ∨ s = m + 4 ∨ s = m + 6 := by
          rcases hS s hs with h | h | h | h
          exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), absurd h nx]
        have := Nat.le_of_dvd (by omega) hd
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        exacts [piv _ c.1, piv _ c.2]
    · have j5 : j ≤ 5 := by omega
      have j1 : 1 ≤ j := by omega
      have e : fullDm j = ⟨j, (1, j+1), (1, j-1)⟩ := by
        unfold fullDm
        rw [show (j == 7) = false from beq_eq_false_iff_ne.2 j7]; rfl
      rw [e]
      have eL : spd m (1, j+1) = m + j + 1 := by unfold spd; simp only; omega
      have eR : spd m (1, j-1) = m + j - 1 := by unfold spd; simp only; omega
      refine geo_hole (d := ⟨j, (1, j+1), (1, j-1)⟩) hm j1 (by show j ≤ 6; omega) y0 z0
        (by show _ ∧ _; rw [eL]; omega) (by show _ ∧ _; rw [eR]; omega) ?_
      intro t ht g
      change HoleSet m j (spd m (1, j+1)) (spd m (1, j-1)) t at ht
      rw [eL, eR] at ht
      have hp : Pc m j t := Or.inr ⟨j5, ht⟩
      refine hno ⟨t, pc_inW hm j1 hp, fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · refine allS j hj ne' t hp (fun s hs nx => ?_) w hw
        have sv : s = m + 2 ∨ s = m + 4 ∨ s = m + 6 := by
          rcases hS s hs with h | h | h | h
          exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), absurd h nx]
        have nd : ¬ (m + j) ∣ s := by
          rintro ⟨c, hc⟩
          have c1 : c = 1 := by
            have c0 : c ≠ 0 := by
              intro h; rw [h, Nat.mul_zero] at hc; omega
            by_contra h
            have : (m + j) * 2 ≤ (m + j) * c := Nat.mul_le_mul_left _ (by omega)
            omega
          rw [c1, Nat.mul_one] at hc
          omega
        have res : s % (m + j) = m + j - 1 ∨ s % (m + j) = 1 → s = m + j - 1 ∨ s = m + j + 1 ∨
            (s % (m + j) ≠ m + j - 1 ∧ s % (m + j) ≠ 1) := by
          intro _
          rcases lt_or_ge s (m + j) with h | h
          · rw [Nat.mod_eq_of_lt h]; omega
          · have : s % (m + j) = s - (m + j) := by
              rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
            rw [this]; omega
        have md : (s < m + j ∧ s % (m + j) = s) ∨
            (m + j ≤ s ∧ s % (m + j) = s - (m + j)) := by
          rcases lt_or_ge s (m + j) with h | h
          · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
          · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
        refine good_on_hole (m := m) (j := j) (s := s) (sL := m + j + 1) (sR := m + j - 1)
          hm j1 (by omega) (by omega) (by omega) nd (by omega) (by omega) ?_ ?_ ht.1 ht.2
        · intro h
          rcases md with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
        · intro h
          rcases md with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        exacts [g.1, g.2]
  exact elim_geo hm y0 z0 _ geo (triples b hb).1 (triples b hb).2

/-- Four distinct speeds with multipliers one or two come from a list of codes. -/
theorem to_codes {m : ℕ} (hm : 141 ≤ m) (A : Finset ℕ) (hA : A.card = 4)
    (hz : ∀ s ∈ A, (m + 1 ≤ s ∧ s ≤ m + 7) ∨ (2 * m + 1 ≤ s ∧ s ≤ 2 * m + 14))
    (h2 : 2 ≤ (A.filter (fun s => s ≤ m + 7)).card) :
    ∃ cfg ∈ codes.sublistsLen 4, 2 ≤ cfg.countP (fun p => p.1 == 1) ∧
      (cfg.map (spd m)).toFinset = A := by
  have inj : ∀ p ∈ codes, ∀ q ∈ codes, spd m p = spd m q → p = q := by
    intro p hp q hq h
    have a := codes_range p hp
    have b := codes_range q hq
    unfold spd at h
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at a b h
    rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases b with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> subst a1 b1 <;>
      first
      | exact Prod.ext rfl (by show p2 = q2; omega)
      | omega
  have surj : ∀ s ∈ A, ∃ p ∈ codes, spd m p = s := by
    intro s hs
    have c1 : ∀ k, 1 ≤ k → k ≤ 7 → (1, k) ∈ codes := by
      intro k a b
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with h | h | h | h | h | h | h <;> subst h <;> decide
    have c2 : ∀ k, 1 ≤ k → k ≤ 14 → (2, k) ∈ codes := by
      intro k a b
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
        k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        subst h <;> decide
    rcases hz s hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨(1, s - m), c1 _ (by omega) (by omega), by unfold spd; simp only; omega⟩
    · exact ⟨(2, s - 2 * m), c2 _ (by omega) (by omega), by unfold spd; simp only; omega⟩
  have nd : codes.Nodup := by decide
  set cfg := codes.filter (fun p => decide (spd m p ∈ A)) with hcfg
  have mem : ∀ p, p ∈ cfg ↔ p ∈ codes ∧ spd m p ∈ A := by
    intro p; rw [hcfg, List.mem_filter, decide_eq_true_eq]
  have cnd : cfg.Nodup := nd.filter _
  have mnd : (cfg.map (spd m)).Nodup :=
    cnd.map_on (fun p hp q hq h => inj p ((mem p).1 hp).1 q ((mem q).1 hq).1 h)
  have tf : (cfg.map (spd m)).toFinset = A := by
    apply Finset.Subset.antisymm
    · intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact ((mem p).1 hp).2
    · intro s hs
      obtain ⟨p, hp, e⟩ := surj s hs
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, (mem p).2 ⟨hp, e ▸ hs⟩, e⟩
  have len : cfg.length = 4 := by
    rw [← hA, ← tf, List.toFinset_card_of_nodup mnd, List.length_map]
  refine ⟨cfg, List.mem_sublistsLen.2 ⟨List.filter_sublist, len⟩, ?_, tf⟩
  have e : (A.filter (fun s => s ≤ m + 7))
      = ((cfg.filter (fun p => p.1 == 1)).map (spd m)).toFinset := by
    ext s
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hs, h7⟩
      obtain ⟨p, hp, e⟩ := surj s hs
      refine ⟨p, ?_, e⟩
      rw [List.mem_filter, beq_iff_eq]
      refine ⟨(mem p).2 ⟨hp, e ▸ hs⟩, ?_⟩
      rcases codes_range p hp with ⟨a, _, _⟩ | ⟨a, b, _⟩
      · exact a
      · unfold spd at e; rw [a] at e; omega
    · rintro ⟨p, hp, rfl⟩
      rw [List.mem_filter, beq_iff_eq] at hp
      refine ⟨((mem p).1 hp.1).2, ?_⟩
      rcases codes_range p ((mem p).1 hp.1).1 with ⟨a, _, b⟩ | ⟨a, _, _⟩
      · unfold spd; rw [a]; omega
      · omega
  rw [e] at h2
  rw [List.countP_eq_length_filter]
  refine le_trans h2 (le_trans (List.toFinset_card_le _) ?_)
  rw [List.length_map]

/-- **Two big speeds**, every `m ≥ 141`. -/
theorem two_big6 {m : ℕ} (hm : 141 ≤ m) : TwoBig m := by
  intro S C hS4 hC2 hS hC
  match C, hC2 with
  | [y, z], _ =>
    have hby := hC y (by simp)
    have hbz := hC z (by simp)
    by_contra hno
    have hmr : (141 : ℝ) ≤ m := by exact_mod_cast hm
    set A1 := S.toFinset.filter (fun s => s ≤ m + 7) with hA1
    set A2 := S.toFinset.filter (fun s => 2 * m + 1 ≤ s ∧ s ≤ 2 * m + 14) with hA2
    set F := S.toFinset.filter (fun s => 3 * m + 1 ≤ s) with hF
    have d12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro s a b
      rw [hA1, Finset.mem_filter] at a
      rw [hA2, Finset.mem_filter] at b
      omega
    have d3 : Disjoint (A1 ∪ A2) F := by
      rw [Finset.disjoint_left]
      intro s a b
      rw [Finset.mem_union, hA1, hA2, Finset.mem_filter, Finset.mem_filter] at a
      rw [hF, Finset.mem_filter] at b
      omega
    set U := A1 ∪ A2 ∪ F with hU
    have Usub : U ⊆ S.toFinset := by
      rw [hU]
      exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have Ucard : U.card = A1.card + A2.card + F.card := by
      rw [hU, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d12]
    have Scard : S.toFinset.card ≤ 4 := hS4 ▸ List.toFinset_card_le S
    have U4 := Finset.card_le_card Usub
    have cls : ∀ s ∈ S, s ∈ U ∨ (∀ t, InW m t → Good (m + 7) ((s : ℝ) * t)) := by
      intro s hs
      have s1 := (hS s hs).1
      have st : s ∈ S.toFinset := List.mem_toFinset.2 hs
      rw [hU, Finset.mem_union, Finset.mem_union, hA1, hA2, hF, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_filter]
      by_cases a : s ≤ m + 7
      · exact Or.inl (Or.inl (Or.inl ⟨st, a⟩))
      by_cases b : 2 * m + 1 ≤ s ∧ s ≤ 2 * m + 14
      · exact Or.inl (Or.inl (Or.inr ⟨st, b⟩))
      by_cases c : 3 * m + 1 ≤ s
      · exact Or.inl (Or.inr ⟨st, c⟩)
      exact Or.inr (fun t ht => harmless2 hm (by omega) ht)
    have noU : ¬ Wit6 m (U.toList ++ [y, z]) := by
      rintro ⟨t, ht, hg⟩
      refine hno ⟨t, ht, fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · rcases cls w hw with h | h
        · exact hg w (List.mem_append_left _ (Finset.mem_toList.2 h))
        · exact h t ht
      · exact hg w (List.mem_append_right _ hw)
    have US : ∀ s ∈ U, s ∈ S := fun s hs => List.mem_toFinset.1 (Usub hs)
    have meas := measure6 (m := m) (by omega) U.toList [y, z] (fun s hs => by
      have := hS s (US s (Finset.mem_toList.1 hs))
      exact ⟨by omega, this.2⟩) hC noU
    rw [Finset.sum_map_toList, hU, Finset.sum_union d3, Finset.sum_union d12] at meas
    have bnd : ∀ (B : Finset ℕ) (c : ℝ), (∀ s ∈ B, 2 * (m : ℝ) / s ≤ c) →
        ∑ s ∈ B, 2 * (m : ℝ) / s ≤ B.card * c := by
      intro B c h
      have := Finset.sum_le_card_nsmul B _ c h
      rwa [nsmul_eq_mul] at this
    have b1 := bnd A1 2 (fun s hs => by
      rw [hA1, Finset.mem_filter] at hs
      exact ratio_le_two (hS s (List.mem_toFinset.1 hs.1)).1)
    have b2 := bnd A2 1 (fun s hs => by
      rw [hA2, Finset.mem_filter] at hs
      have h : 2 * (m : ℝ) ≤ s := by exact_mod_cast (show 2 * m ≤ s by omega)
      have s0 : (0 : ℝ) < s := by linarith
      rw [div_le_one s0]; exact h)
    have b3 := bnd F (2 / 3) (fun s hs => by
      rw [hF, Finset.mem_filter] at hs
      have h : 3 * (m : ℝ) + 1 ≤ s := by exact_mod_cast hs.2
      have s0 : (0 : ℝ) < s := by linarith
      rw [div_le_iff₀ s0]; linarith)
    have frac : 24 * (([y, z].length : ℕ) : ℝ) / ((m : ℝ) + 7) < 1 / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      simp only [List.length_cons, List.length_nil]
      push_cast; linarith
    have count : 17 < 6 * A1.card + 3 * A2.card + 2 * F.card := by
      have h : (17 : ℝ) < 6 * (A1.card : ℝ) + 3 * A2.card + 2 * F.card := by linarith
      exact_mod_cast h
    have F0 : ∀ s ∈ F, s ∈ S ∧ 3 * m + 1 ≤ s := by
      intro s hs
      rw [hF, Finset.mem_filter, List.mem_toFinset] at hs
      exact hs
    by_cases four : 2 ≤ A1.card ∧ A1.card + A2.card = 4
    · -- four distinct speeds with multipliers one or two
      have Ac : (A1 ∪ A2).card = 4 := by
        rw [Finset.card_union_of_disjoint d12]; exact four.2
      have f1 : (A1 ∪ A2).filter (fun s => s ≤ m + 7) = A1 := by
        ext s
        rw [Finset.mem_filter, Finset.mem_union, hA1, hA2, Finset.mem_filter,
          Finset.mem_filter]
        constructor
        · rintro ⟨h | h, k⟩
          · exact h
          · exact ⟨h.1, k⟩
        · rintro h
          exact ⟨Or.inl h, h.2⟩
      obtain ⟨cfg, c1, c2, c3⟩ := to_codes hm (A1 ∪ A2) Ac (fun s hs => by
        rcases Finset.mem_union.1 hs with h | h
        · rw [hA1, Finset.mem_filter, List.mem_toFinset] at h
          exact Or.inl ⟨(hS s h.1).1, h.2⟩
        · rw [hA2, Finset.mem_filter] at h
          exact Or.inr h.2) (by rw [f1]; exact four.1)
      have AS : A1 ∪ A2 = S.toFinset := Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (by rw [Ac]; exact Scard)
      obtain ⟨t, ht, hg⟩ := four_two hm cfg c1 c2 hby hbz
      refine hno ⟨t, ht, fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · refine hg w (List.mem_append_left _ ?_)
        rw [← List.mem_toFinset, c3, AS, List.mem_toFinset]
        exact hw
      · exact hg w (List.mem_append_right _ hw)
    -- three speeds of multiplier one and no speed of multiplier two
    have A13 : A1.card = 3 ∧ A2.card = 0 := by omega
    have A1S : ∀ s ∈ A1, s ∈ S ∧ m + 1 ≤ s ∧ s ≤ m + 7 := by
      intro s hs
      rw [hA1, Finset.mem_filter, List.mem_toFinset] at hs
      exact ⟨hs.1, (hS s hs.1).1, hs.2⟩
    have sub : A1.toList.Subperm S :=
      A1.nodup_toList.subperm (fun s hs => (A1S s (Finset.mem_toList.1 hs)).1)
    obtain ⟨l0, p0, sl0⟩ := sub
    obtain ⟨rest, perm0⟩ := sl0.exists_perm_append
    have perm : S.Perm (A1.toList ++ rest) := perm0.trans (p0.append_right rest)
    have rl : rest.length = 1 := by
      have := perm.length_eq
      rw [List.length_append, Finset.length_toList, hS4, A13.1] at this
      omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 rl
    have xS : x ∈ S := perm.mem_iff.2 (by simp)
    have Sx : ∀ s ∈ S, s ∈ A1 ∨ s = x := by
      intro s hs
      have := perm.mem_iff.1 hs
      rw [List.mem_append, Finset.mem_toList, List.mem_singleton] at this
      exact this
    have xc : x ∈ A1 ∨ (∀ t, InW m t → Good (m + 7) ((x : ℝ) * t)) ∨ 3 * m + 1 ≤ x := by
      rcases cls x xS with h | h
      · rw [hU, Finset.mem_union, Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact Or.inl h
        · have := Finset.card_pos.2 ⟨x, h⟩
          omega
        · exact Or.inr (Or.inr (F0 x h).2)
      · exact Or.inr (Or.inl h)
    set u : Finset (Fin 7) := Finset.univ.filter (fun i => m + (i.val + 1) ∈ A1) with hu
    have memu : ∀ i, i ∈ u ↔ m + (i.val + 1) ∈ A1 := by intro i; simp [hu]
    have img : u.image (fun i : Fin 7 => m + (i.val + 1)) = A1 := by
      apply Finset.Subset.antisymm
      · intro s hs
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
        exact (memu i).1 hi
      · intro s hs
        have a := A1S s hs
        refine Finset.mem_image.2 ⟨⟨s - m - 1, by omega⟩, (memu _).2 ?_, ?_⟩
        · have e : m + (s - m - 1 + 1) = s := by omega
          simp only [e]; exact hs
        · show m + (s - m - 1 + 1) = s
          omega
    have uc : u.card = 3 := by
      rw [← A13.1, ← img, Finset.card_image_of_injective]
      intro a b h
      exact Fin.ext (by simp only at h; omega)
    by_cases adj : ∀ j : Fin 6, j.castSucc ∈ u ∨ j.succ ∈ u
    · -- the speeds are `m+2, m+4, m+6` and one more
      have hu' := free_pattern u uc adj
      have Aeq : A1 = {m + 2, m + 4, m + 6} := by
        rw [← img, hu']
        simp [Finset.image_insert, Finset.image_singleton]
      have inA : ∀ s ∈ A1, s = m + 2 ∨ s = m + 4 ∨ s = m + 6 := by
        intro s h
        rw [Aeq] at h
        simpa only [Finset.mem_insert, Finset.mem_singleton] using h
      by_cases rep : x ∈ A1
      · -- a repeated speed: the fourth slot is filled by a harmless dummy
        refine hno (s3_case (x := m + 8) hm S hby hbz (fun s hs => ?_)
          (Or.inl (fun t ht => harmless2 hm (Or.inl ⟨le_rfl, by omega⟩) ht)))
        have : s ∈ A1 := by
          rcases Sx s hs with h | h
          · exact h
          · exact h ▸ rep
        rcases inA s this with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
      · refine hno (s3_case (x := x) hm S hby hbz (fun s hs => ?_) ?_)
        · rcases Sx s hs with h | h
          · rcases inA s h with h | h | h
            exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
          · exact Or.inr (Or.inr (Or.inr h))
        · rcases xc with h | h | h
          · exact absurd h rep
          · exact Or.inl h
          · exact Or.inr ⟨by omega, (hS x xS).2⟩
    · push Not at adj
      obtain ⟨j, n1, n2⟩ := adj
      have j6 := j.isLt
      have segA : ∀ t : ℝ, 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1) ≤ t →
          t ≤ 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ)) →
          ∀ s ∈ A1, Good (m + 7) ((s : ℝ) * t) := by
        intro t t1 t2 s hs
        rw [← img] at hs
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
        have i7 := i.isLt
        refine seg_good (m := m) (i := i.val + 1) (j := j.val + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega) ?_ ?_ t1 t2
        · intro e
          have : i = j.castSucc := Fin.ext (by rw [Fin.val_castSucc]; omega)
          exact n1 (this ▸ hi)
        · intro e
          have : i = j.succ := Fin.ext (by rw [Fin.val_succ]; omega)
          exact n2 (this ▸ hi)
      have segW : ∀ t : ℝ, 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1) ≤ t →
          t ≤ 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ)) → InW m t := by
        intro t t1 t2
        have p1 := pivot_inW (m := m) (j := j.val + 1 + 1) (by omega) (by omega) (by omega)
        have p2 := pivot_inW (m := m) (j := j.val + 1) (by omega) (by omega) (by omega)
        have e : (m : ℝ) + ((j.val + 1 + 1 : ℕ) : ℝ)
            = (m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [e] at p1
        exact ⟨le_trans p1.1 t1, le_trans t2 p2.2⟩
      by_cases far : 3 * m + 1 ≤ x
      · refine hno (seg_far (j := j.val + 1) (x := x) hm (by omega) (by omega) S hby hbz far
          (hS x xS).2 (fun t t1 t2 s hs => ?_))
        rcases Sx s hs with h | h
        · exact Or.inr (segA t t1 t2 s h)
        · exact Or.inl h
      · -- `x` is good on the segment
        have xg : ∀ t : ℝ, 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1) ≤ t →
            t ≤ 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ)) → Good (m + 7) ((x : ℝ) * t) := by
          intro t t1 t2
          rcases xc with h | h | h
          · exact segA t t1 t2 x h
          · exact h t (segW t t1 t2)
          · exact absurd h far
        have allg : ∀ t : ℝ, 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1) ≤ t →
            t ≤ 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ)) →
            ∀ s ∈ S, Good (m + 7) ((s : ℝ) * t) := by
          intro t t1 t2 s hs
          rcases Sx s hs with h | h
          · exact segA t t1 t2 s h
          · rw [h]; exact xg t t1 t2
        have pos : (0 : ℝ) < (m : ℝ) + ((j.val + 1 : ℕ) : ℝ) := by positivity
        have el : 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1)
            + (1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ))
              - 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1))
            = 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ)) := by ring
        have jr : ((j.val + 1 : ℕ) : ℝ) ≤ 6 := by
          exact_mod_cast (show j.val + 1 ≤ 6 by omega)
        have lenl : 1 / (2 * ((m : ℝ) + 7) ^ 2)
            ≤ 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ))
              - 1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1) := by
          have := gap_le (m := m) (j := j.val + 1) (k := j.val + 1 + 1) hm (by omega) rfl
            (by omega)
          have e : (m : ℝ) + ((j.val + 1 + 1 : ℕ) : ℝ)
              = (m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rwa [e] at this
        refine hno (free_side hm S (1 / ((m : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1)) hby hbz ?_ ?_)
        · intro t ht
          exact segW t ht.1 (le_trans ht.2 (by linarith))
        · intro t ht
          exact allg t ht.1 (le_trans ht.2 (by linarith))

end LRSpectrumFull.J6
