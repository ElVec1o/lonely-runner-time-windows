/- Theorem K: Proposition G (the modulus test), by a measure argument on the union of the
half-segments `[a/q + r, a/q + 2r]`, `a ∈ A_q`, `r = (N-q)/(qNm)`. -/
import LRSpectrumFull.ThmK.Basic
import LRSpectrumFull.J3.Measure

namespace LRSpectrumFull.ThmK

open LRSpectrumFull.J3 Finset MeasureTheory Set

/-- The bad part of one speed has measure `c < C`. -/
def Covered (N w : ℕ) (D : Set ℝ) (C : ℝ) : Prop :=
  ∃ S : Set ℝ, ∃ c : ℝ, 0 ≤ c ∧ c < C ∧ volume S ≤ ENNReal.ofReal c ∧
    ∀ t ∈ D, ¬ Good N (w * t) → t ∈ S

/-- Union over finitely many segments of covering sets. -/
theorem cover_biUnion {α : Type*} [DecidableEq α] (H : Finset α) (bad : α → Set ℝ) (b : ℝ)
    (hb : 0 ≤ b)
    (h : ∀ a ∈ H, ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal b ∧ bad a ⊆ S) :
    ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal ((H.card : ℝ) * b) ∧ ∀ a ∈ H, bad a ⊆ S := by
  choose! S hS using h
  refine ⟨⋃ a ∈ H, S a, ?_, fun a ha => subset_trans (hS a ha).2 (subset_biUnion_of_mem ha)⟩
  refine le_trans (measure_biUnion_finset_le H _) ?_
  refine le_trans (Finset.sum_le_sum (fun a ha => (hS a ha).1)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- Several speeds. -/
theorem union_covered {N : ℕ} (D : Set ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ ws : List ℕ, (∀ w ∈ ws, Covered N w D C) →
      ∃ S : Set ℝ, ∃ c : ℝ, 0 ≤ c ∧ c ≤ ws.length * C ∧ (ws ≠ [] → c < ws.length * C) ∧
        volume S ≤ ENNReal.ofReal c ∧ ∀ t ∈ D, (∃ w ∈ ws, ¬ Good N (w * t)) → t ∈ S := by
  intro ws
  induction ws with
  | nil => intro _; exact ⟨∅, 0, le_refl _, by simp, by simp, by simp, by simp⟩
  | cons v vs ih =>
    intro h
    obtain ⟨S, c, c0, c1, _, cv, cm⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    obtain ⟨S', c', c0', c1', cv', cm'⟩ := h v List.mem_cons_self
    have hl : ((v :: vs).length : ℝ) * C = vs.length * C + C := by
      rw [List.length_cons]; push_cast; ring
    refine ⟨S' ∪ S, c' + c, by linarith, by rw [hl]; linarith, fun _ => by rw [hl]; linarith,
      ?_, ?_⟩
    · rw [ENNReal.ofReal_add c0' c0]
      exact le_trans (measure_union_le _ _) (add_le_add cv' cv)
    · rintro t ht ⟨w, hw, hb⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inl (cm' t ht hb)
      · exact Or.inr (cm t ht ⟨w, hw, hb⟩)

/-- Divisible speed, one half-segment `[x + r, x + 2r]` with `w x ∈ ℤ` and `1 ≤ N w r`. -/
theorem div_segment {N w : ℕ} (hN : 2 ≤ N) (hw : 0 < w) (x r : ℝ) (hr : 0 < r)
    (zx : ℤ) (hzx : (w : ℝ) * x = zx) (hbig : 1 ≤ (N : ℝ) * w * r) :
    ∃ S : Set ℝ, ∃ c : ℝ, 0 ≤ c ∧ c < 4 * r / ((N : ℝ) - 1) ∧
      volume S ≤ ENNReal.ofReal c ∧
      ∀ t ∈ Icc (x + r) (x + 2 * r), ¬ Good N (w * t) → t ∈ S := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set e : ℝ := 1 / N with he
  have he0 : 0 < e := by positivity
  set Y : ℝ := w * (2 * r) + e with hY
  have hY0 : 0 < Y := by positivity
  set F : Finset ℤ := Finset.Icc 1 (⌈Y⌉ - 1) with hF
  have hceil : 0 < ⌈Y⌉ := Int.ceil_pos.2 hY0
  have hFc : (F.card : ℤ) = ⌈Y⌉ - 1 := by
    rw [hF, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hFcr : (F.card : ℝ) = (⌈Y⌉ : ℝ) - 1 := by exact_mod_cast hFc
  have hFlt : (F.card : ℝ) < Y := by
    have := Int.ceil_lt_add_one Y
    rw [hFcr]; linarith
  refine ⟨⋃ z ∈ F, Ioo (x + ((z : ℝ) - e) / w) (x + ((z : ℝ) + e) / w),
    (F.card : ℝ) * (2 * e / w), by positivity, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]; exact div_pos (by linarith) hN1
    · have h1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hpos
      have h2 : 1 < Y := lt_of_le_of_lt h1 hFlt
      -- hence `2 w r > 1 - 1/N`
      have h3 : (N : ℝ) - 1 < 2 * N * w * r := by
        have := mul_lt_mul_of_pos_left h2 hN0
        rw [hY, he, mul_add, mul_one_div, div_self hN0.ne', mul_one] at this
        linarith
      have h4 : (F.card : ℝ) * (2 * e / w) < Y * (2 * e / w) :=
        mul_lt_mul_of_pos_right hFlt (by positivity)
      have h5 : Y * (2 * e / w) = 4 * r / N + 2 / ((N : ℝ) ^ 2 * w) := by
        rw [hY, he]; field_simp; ring
      have h6 : 2 / ((N : ℝ) ^ 2 * w) < 4 * r / (N * ((N : ℝ) - 1)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < 2 * N by positivity)
        linear_combination this
      have h7 : 4 * r / N + 4 * r / (N * ((N : ℝ) - 1)) = 4 * r / ((N : ℝ) - 1) := by
        have := hN1.ne'
        field_simp
        ring
      linarith
  · refine le_trans (measure_biUnion_finset_le F _) ?_
    have : ∀ z ∈ F, volume (Ioo (x + ((z : ℝ) - e) / w) (x + ((z : ℝ) + e) / w))
        = ENNReal.ofReal (2 * e / w) := by
      intro z _
      rw [Real.volume_Ioo]; congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro t ht hbad
    have hsh : (w : ℝ) * t = w * (t - x) + zx := by rw [← hzx]; ring
    have hbad' : ¬ Good N ((w : ℝ) * (t - x)) := by
      rintro ⟨z, g1, g2⟩
      refine hbad ⟨z + zx, ?_, ?_⟩
      · push_cast; rw [hsh]; linarith
      · push_cast; rw [hsh]; linarith
    obtain ⟨z, z1, z2⟩ := near_of_not_good hbad'
    rw [← he] at z1 z2
    have d1 : r ≤ t - x := by linarith [ht.1]
    have d2 : t - x ≤ 2 * r := by linarith [ht.2]
    have t1 : (w : ℝ) * r ≤ w * (t - x) := mul_le_mul_of_nonneg_left d1 hwr.le
    have t2 : (w : ℝ) * (t - x) ≤ w * (2 * r) := mul_le_mul_of_nonneg_left d2 hwr.le
    have hwre : e ≤ w * r := by
      rw [he, div_le_iff₀ hN0]; linear_combination hbig
    have hz : z ∈ F := by
      have hz0 : (0 : ℝ) < z := by linarith
      have hz1 : (0 : ℤ) < z := by exact_mod_cast hz0
      have hz2 : z < ⌈Y⌉ := by rw [Int.lt_ceil, hY]; linarith
      rw [hF, Finset.mem_Icc]; omega
    refine mem_biUnion hz ⟨?_, ?_⟩
    · have : ((z : ℝ) - e) / w < t - x := by
        rw [div_lt_iff₀ hwr, mul_comm]; linarith
      linarith
    · have : t - x < ((z : ℝ) + e) / w := by
        rw [lt_div_iff₀ hwr, mul_comm]; linarith
      linarith

/-- The final budget: `k` speeds cover at most `n r`. -/
theorem budget {k n r M h : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n) (hr : 0 ≤ r) (hM : 0 < M - 1)
    (h8 : 8 * k ≤ M - 1) (hA : 4 * k * h ≤ n) :
    k * (2 * r * (2 * n / (M - 1) + h)) ≤ n * r := by
  have h1 : k * (2 * n / (M - 1)) ≤ n / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hM]
    have := mul_le_mul_of_nonneg_left h8 hn
    linarith
  have h2 : k * h ≤ n / 4 := by linarith
  have e : k * (2 * r * (2 * n / (M - 1) + h))
      = 2 * r * (k * (2 * n / (M - 1)) + k * h) := by ring
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 2 * r by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Proposition G**.  `m < q < N ≤ 2q`.  If every speed `w` divisible by `q` satisfies
`q m ≤ w (N - q)`, there are at most `k` speeds, `8k+1 ≤ N` and
`4k(8 + 16/N) ≤ |A_q|`, then some time is good for `[1,m]` and for all the speeds. -/
theorem propG {m N k q : ℕ} (hk : 1 ≤ k) (hmq : m < q) (hqN : q < N) (hN2 : N ≤ 2 * q)
    (hm : 0 < m) (h8 : 8 * k + 1 ≤ N) (hqm : 2 * k < m)
    (hNq : N - q ≤ k)
    (hA : 4 * (k : ℝ) * (8 + 16 / N) ≤ ((SafeSet m q).card : ℝ))
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w)
    (hlarge : ∀ w ∈ ws, q ∣ w → q * m ≤ w * (N - q)) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → Good N (i * t)) ∧ ∀ w ∈ ws, Good N (w * t) := by
  have hq : 0 < q := by omega
  have hN0 : 0 < N := by omega
  have hN2' : 2 ≤ N := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
    linarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hqNr : (q : ℝ) < N := by exact_mod_cast hqN
  set r : ℝ := ((N : ℝ) - q) / (q * N * m) with hr
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by positivity)
  set A := SafeSet m q with hAdef
  set n : ℝ := (A.card : ℝ) with hn
  have hh0 : (0 : ℝ) < 8 + 16 / N := by positivity
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hA
  have hAm : ∀ a ∈ A, a < q ∧ Safe m q a := by
    intro a ha
    rw [hAdef, SafeSet, Finset.mem_filter, Finset.mem_range] at ha
    exact ha
  set J : ℕ → Set ℝ := fun a => Icc ((a : ℝ) / q + r) ((a : ℝ) / q + 2 * r) with hJ
  set D : Set ℝ := ⋃ a ∈ A, J a with hD
  -- the half-segments are disjoint
  have h2r : 2 * r < 1 / q := by
    have h1 : 2 * ((N : ℝ) - q) < N * m := by
      have h2 : 2 * (N - q) < N * m := by
        have : 1 * m ≤ N * m := Nat.mul_le_mul_right _ (by omega)
        omega
      have h3 : ((2 * (N - q) : ℕ) : ℝ) < ((N * m : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqN.le] at h3
      exact_mod_cast h3
    have e : 2 * r = (2 * ((N : ℝ) - q) / (N * m)) / q := by rw [hr]; field_simp
    rw [e]
    refine div_lt_div_of_pos_right ?_ hqr
    rw [div_lt_one (by positivity)]; exact h1
  have hsep : ∀ a b : ℕ, a < b → Disjoint (J a) (J b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro t ha hb
    have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h2 : (a : ℝ) / q + 1 / q ≤ b / q := by
      rw [← add_div]; exact div_le_div_of_nonneg_right h1 hqr.le
    have h3 := ha.2
    have h4 := hb.1
    linarith
  have hdisj : (A : Set ℕ).PairwiseDisjoint J := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hsep a b h
    · exact (hsep b a h).symm
  have hvolD : volume D = ENNReal.ofReal (n * r) := by
    rw [hD, measure_biUnion_finset hdisj (fun a _ => measurableSet_Icc)]
    have : ∀ a ∈ A, volume (J a) = ENNReal.ofReal r := by
      intro a _
      simp only [hJ]
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hn,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- the bound per speed
  set C : ℝ := 2 * r * (2 * n / ((N : ℝ) - 1) + (8 + 16 / N)) with hC
  have hC0 : 0 < C := by
    rw [hC]
    have : 0 ≤ 2 * n / ((N : ℝ) - 1) := div_nonneg (by linarith) hN1.le
    exact mul_pos (by linarith) (by linarith)
  have hcov : ∀ w ∈ ws, Covered N w D C := by
    intro w hw
    have hw0 := hpos w hw
    have hwr : (0 : ℝ) < w := by exact_mod_cast hw0
    by_cases hdvd : q ∣ w
    · -- divisible speed
      have hbig : 1 ≤ (N : ℝ) * w * r := by
        have h1 : ((q * m : ℕ) : ℝ) ≤ ((w * (N - q) : ℕ) : ℝ) := by
          exact_mod_cast hlarge w hw hdvd
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqN.le] at h1
        have e : (N : ℝ) * w * r = (w * ((N : ℝ) - q)) / (q * m) := by
          rw [hr]; field_simp
        rw [e, one_le_div (by positivity)]; exact h1
      obtain ⟨u, hu⟩ := hdvd
      have hseg : ∀ a ∈ A, ∃ S : Set ℝ, ∃ c : ℝ, 0 ≤ c ∧ c < 4 * r / ((N : ℝ) - 1) ∧
          volume S ≤ ENNReal.ofReal c ∧ ∀ t ∈ J a, ¬ Good N (w * t) → t ∈ S := by
        intro a _
        refine div_segment hN2' hw0 ((a : ℝ) / q) r hr0 ((u * a : ℕ) : ℤ) ?_ hbig
        have hwu : (w : ℝ) = q * u := by exact_mod_cast hu
        rw [Int.cast_natCast, hwu, Nat.cast_mul]; field_simp
      choose! S c hS using hseg
      refine ⟨⋃ a ∈ A, S a, ∑ a ∈ A, c a, Finset.sum_nonneg (fun a ha => (hS a ha).1),
        ?_, ?_, ?_⟩
      · have hne : A.Nonempty := by
          rw [← Finset.card_pos]
          have : (0 : ℝ) < (A.card : ℝ) := hn0
          exact_mod_cast this
        have h1 : ∑ a ∈ A, c a < ∑ _a ∈ A, 4 * r / ((N : ℝ) - 1) :=
          Finset.sum_lt_sum_of_nonempty hne (fun a ha => (hS a ha).2.1)
        rw [Finset.sum_const, nsmul_eq_mul, ← hn] at h1
        refine lt_of_lt_of_le h1 ?_
        have e : C = n * (4 * r / ((N : ℝ) - 1)) + 2 * r * (8 + 16 / N) := by
          rw [hC]; ring
        rw [e]
        have : 0 ≤ 2 * r * (8 + 16 / (N : ℝ)) := mul_nonneg (by linarith) hh0.le
        linarith
      · refine le_trans (measure_biUnion_finset_le A _) ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun a ha => (hS a ha).1)]
        exact Finset.sum_le_sum (fun a ha => (hS a ha).2.2.1)
      · intro t ht hbad
        obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 ht
        exact mem_biUnion ha ((hS a ha).2.2.2 t hta hbad)
    · -- non-divisible speed
      classical
      set H := A.filter (fun a => ∃ t ∈ J a, ¬ Good N (w * t)) with hH
      set v : ℝ := 2 * N * w * r with hv
      have hv0 : 0 < v := by positivity
      set X : ℝ := 2 * w * r + 1 / N with hX
      have hX0 : 0 ≤ X := by positivity
      have hXv : X = (v + 1) / N := by rw [hX, hv]; field_simp
      have hHc : (H.card : ℝ) ≤ 2 * q * X := by
        refine lemma2 hq hdvd hX0 H ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_range.2 (hAm a (Finset.mem_filter.1 ha).1).1
        · intro a ha
          exact (hAm a (Finset.mem_filter.1 ha).1).2.1
        · intro a ha
          obtain ⟨_, t, ht, hbad⟩ := Finset.mem_filter.1 ha
          obtain ⟨z, z1, z2⟩ := near_of_not_good hbad
          refine ⟨z, ?_⟩
          have d1 : r ≤ t - a / q := by
            have := ht.1; linarith
          have d2 : t - a / q ≤ 2 * r := by
            have := ht.2; linarith
          have e : (w : ℝ) * a / q = w * t - w * (t - a / q) := by ring
          have t1 : 0 ≤ (w : ℝ) * (t - a / q) := mul_nonneg hwr.le (by linarith)
          have t2 : (w : ℝ) * (t - a / q) ≤ w * (2 * r) :=
            mul_le_mul_of_nonneg_left d2 hwr.le
          rw [e, hX, abs_lt]
          constructor <;> linarith
      have hHn : (H.card : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast Finset.card_filter_le _ _
      -- per hit segment
      set B : ℝ := Bnd N (2 * r) w with hB
      have hB0 : 0 ≤ B := Bnd_nonneg (by linarith)
      set M : ℝ := min (2 * r) B with hM
      have hM0 : 0 ≤ M := le_min (by linarith) hB0
      have hseg : ∀ a ∈ H, ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal M ∧
          {t | t ∈ J a ∧ ¬ Good N (w * t)} ⊆ S := by
        intro a _
        by_cases hmin : 2 * r ≤ B
        · refine ⟨Icc ((a : ℝ) / q) (a / q + 2 * r), ?_, ?_⟩
          · rw [hM, min_eq_left hmin, Real.volume_Icc, add_sub_cancel_left]
          · intro t ht
            exact ⟨by have := ht.1.1; linarith, ht.1.2⟩
        · obtain ⟨S, c, _, c1, cv, cm⟩ :=
            lemma5 hN0 hw0 ((a : ℝ) / q) (2 * r) (by linarith)
          refine ⟨S, ?_, ?_⟩
          · rw [hM, min_eq_right (not_le.1 hmin).le]
            exact le_trans cv (ENNReal.ofReal_le_ofReal c1.le)
          · intro t ht
            exact cm t ⟨by have := ht.1.1; linarith, ht.1.2⟩ ht.2
      obtain ⟨S, hSv, hSm⟩ := cover_biUnion H _ M hM0 hseg
      refine ⟨S, (H.card : ℝ) * M, mul_nonneg (Nat.cast_nonneg _) hM0, ?_, hSv, ?_⟩
      · set y : ℝ := 2 * ((N : ℝ) + 2) / (N * v) with hy
        have hy0 : 0 ≤ y := by positivity
        have hBy : B = 2 * r * (2 / N + y) := by
          rw [hB, hy, hv]; unfold Bnd; field_simp
        have hMm : M ≤ 2 * r * (2 / N + min 1 y) := by
          rcases le_total 1 y with h | h
          · rw [min_eq_left h]
            refine le_trans (min_le_left _ _) ?_
            have : 0 ≤ 2 * r * (2 / (N : ℝ)) :=
              mul_nonneg (by linarith) (by positivity)
            linear_combination this
          · rw [min_eq_right h, ← hBy]; exact min_le_right _ _
        have hh : (H.card : ℝ) * min 1 y ≤ 8 + 16 / N := by
          have hHX : (H.card : ℝ) ≤ 2 * q * ((v + 1) / N) := by rw [← hXv]; exact hHc
          rcases le_total v 1 with h | h
          · have h1 : (H.card : ℝ) * min 1 y ≤ H.card * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
            have h2 : 2 * (q : ℝ) * ((v + 1) / N) ≤ 4 := by
              rw [mul_div_assoc', div_le_iff₀ hNr]
              have : 2 * (q : ℝ) * (v + 1) ≤ 2 * q * 2 :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              linarith
            have h3 : (0 : ℝ) ≤ 16 / N := by positivity
            linarith
          · have h1 : (H.card : ℝ) * min 1 y ≤ 2 * q * ((v + 1) / N) * y :=
              le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_right hHX hy0)
            have h2 : 2 * q * ((v + 1) / N) * y ≤ 2 * q * ((2 * v) / N) * y := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hy0
              exact div_le_div_of_nonneg_right (by linarith) hNr.le
            have h3 : 2 * q * ((2 * v) / N) * y = 8 * q * ((N : ℝ) + 2) / (N * N) := by
              rw [hy]; field_simp; ring
            have h4 : 8 * q * ((N : ℝ) + 2) / (N * N) ≤ 8 * N * ((N : ℝ) + 2) / (N * N) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            have h5 : 8 * N * ((N : ℝ) + 2) / (N * N) = 8 + 16 / N := by field_simp; ring
            linarith
        have h1 : (H.card : ℝ) * M ≤ H.card * (2 * r * (2 / N + min 1 y)) :=
          mul_le_mul_of_nonneg_left hMm (Nat.cast_nonneg _)
        have h2 : (H.card : ℝ) * (2 * r * (2 / N + min 1 y))
            = 2 * r * ((H.card : ℝ) * (2 / N) + H.card * min 1 y) := by ring
        have h3 : (H.card : ℝ) * (2 / N) < 2 * n / ((N : ℝ) - 1) := by
          have h4 : (H.card : ℝ) * (2 / N) ≤ n * (2 / N) :=
            mul_le_mul_of_nonneg_right hHn (by positivity)
          have h5 : n * (2 / (N : ℝ)) = 2 * n / N := by ring
          have h6 : 2 * n / (N : ℝ) < 2 * n / ((N : ℝ) - 1) :=
            div_lt_div_of_pos_left (by linarith) hN1 (by linarith)
          linarith
        rw [hC]
        refine lt_of_le_of_lt h1 ?_
        rw [h2]
        exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
      · intro t ht hbad
        obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 ht
        have haH : a ∈ H := Finset.mem_filter.2 ⟨ha, t, hta, hbad⟩
        exact hSm a haH ⟨hta, hbad⟩
  -- conclude
  by_contra hno
  have hall : ∀ t ∈ D, ∃ w ∈ ws, ¬ Good N (w * t) := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 ht
    by_contra hc
    push Not at hc
    refine hno ⟨t, fun i hi1 him => ?_, hc⟩
    have hsafe := (hAm a ha).2
    have d1 : r ≤ t - a / q := by have := hta.1; linarith
    have d2 : t - a / q ≤ 2 * r := by have := hta.2; linarith
    have := lemma1 (N := N) hmq hqN hN2 hsafe hi1 him (d := t - a / q) (by linarith)
      (by rw [← hr]; exact d2)
    rwa [add_sub_cancel] at this
  obtain ⟨S, c, c0, c1, c2, cv, cm⟩ := union_covered D C hC0.le ws hcov
  have hne : ws ≠ [] := by
    intro h
    have hneA : A.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (A.card : ℝ) := hn0
      exact_mod_cast this
    obtain ⟨a, ha⟩ := hneA
    have : (a : ℝ) / q + r ∈ D := mem_biUnion ha ⟨le_refl _, by linarith⟩
    obtain ⟨w, hw, _⟩ := hall _ this
    rw [h] at hw; exact List.not_mem_nil hw
  have hsub : D ⊆ S := fun t ht => cm t ht (hall t ht)
  have h := le_trans (measure_mono (μ := volume) hsub) cv
  rw [hvolD, ENNReal.ofReal_le_ofReal_iff c0] at h
  have hlt : c < (k : ℝ) * C := by
    refine lt_of_lt_of_le (c2 hne) (mul_le_mul_of_nonneg_right ?_ hC0.le)
    exact_mod_cast hlen
  -- `k C ≤ n r`
  have hkC : (k : ℝ) * C ≤ n * r :=
    budget (Nat.cast_nonneg k) hn0.le hr0.le hN1
      (by
        have : 8 * (k : ℝ) + 1 ≤ N := by exact_mod_cast h8
        linarith) hA
  linarith

end LRSpectrumFull.ThmK
