/- The sharp form of Lemma 5: the bad set of `w` meets `[a, a+l]` in measure at most
`2 l / N + 2 (N - 2) / (N² w)`. -/
import LRSpectrumFull.J3.Measure

namespace LRSpectrumFull.J56

open MeasureTheory Set LRSpectrumFull.J3

/-- A window of length `f ≤ 1` meets the bad set in measure at most `min f (2/N)`. -/
theorem window_bad {N : ℕ} (hN : 2 ≤ N) (X f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal (min f (2 / N)) ∧
      ∀ x ∈ Icc X (X + f), ¬ Good N x → x ∈ S := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set e : ℝ := 1 / N with he
  have he0 : 0 ≤ e := by positivity
  have he2 : e ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNr
  have h2e : (2 : ℝ) / N = 2 * e := by rw [he]; ring
  set z0 : ℤ := ⌊X + e⌋ with hz0
  have f1 : (z0 : ℝ) ≤ X + e := Int.floor_le _
  have f2 : X + e < z0 + 1 := Int.lt_floor_add_one _
  set a : ℝ := min (X + f) (z0 + e) - X with ha
  set b : ℝ := min (X + f) (z0 + 1 + e) - (z0 + 1 - e) with hb
  refine ⟨Icc X (min (X + f) (z0 + e)) ∪ Icc ((z0 : ℝ) + 1 - e) (min (X + f) (z0 + 1 + e)),
    ?_, ?_⟩
  · refine le_trans (measure_union_le _ _) ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ha, ← hb]
    have e1 : ENNReal.ofReal a = ENNReal.ofReal (max a 0) := by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    have e2 : ENNReal.ofReal b = ENNReal.ofReal (max b 0) := by
      rcases le_total b 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    rw [e1, e2, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [h2e]
    have a1 : a ≤ f := by
      have := min_le_left (X + f) ((z0 : ℝ) + e); linarith
    have a2 : a ≤ z0 + e - X := by
      have := min_le_right (X + f) ((z0 : ℝ) + e); linarith
    have b1 : b ≤ X + f - (z0 + 1 - e) := by
      have := min_le_left (X + f) ((z0 : ℝ) + 1 + e); linarith
    have b2 : b ≤ 2 * e := by
      have := min_le_right (X + f) ((z0 : ℝ) + 1 + e); linarith
    apply le_min
    · rcases le_total a 0 with h | h <;> rcases le_total b 0 with k | k <;>
        simp only [max_eq_left, max_eq_right, h, k] <;> linarith
    · rcases le_total a 0 with h | h <;> rcases le_total b 0 with k | k <;>
        simp only [max_eq_left, max_eq_right, h, k] <;> linarith
  · intro x hx hbad
    obtain ⟨z, z1, z2⟩ := near_of_not_good hbad
    rw [← he] at z1 z2
    obtain ⟨x1, x2⟩ := hx
    have h1 : z0 - 1 < z := by
      have : ((z0 : ℝ) - 1) < z := by linarith
      exact_mod_cast this
    have h2 : z < z0 + 2 := by
      have : (z : ℝ) < z0 + 2 := by linarith
      exact_mod_cast this
    have : z = z0 ∨ z = z0 + 1 := by omega
    rcases this with h | h
    · left
      rw [h] at z2
      exact ⟨x1, le_min x2 z2.le⟩
    · right
      rw [h] at z1 z2
      push_cast at z1 z2
      exact ⟨z1.le, le_min x2 z2.le⟩

theorem windows_bad {N : ℕ} (hN : 2 ≤ N) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∀ (n : ℕ) (X : ℝ), ∃ S : Set ℝ,
      volume S ≤ ENNReal.ofReal (n * (2 / N) + min f (2 / N)) ∧
      ∀ x ∈ Icc X (X + n + f), ¬ Good N x → x ∈ S := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb0 : (0 : ℝ) ≤ 2 / N := by positivity
  have hb1 : (2 : ℝ) / N ≤ 1 := by rw [div_le_one (by linarith)]; exact hNr
  intro n
  induction n with
  | zero =>
    intro X
    obtain ⟨S, h1, h2⟩ := window_bad hN X f hf0 hf1
    refine ⟨S, by simpa using h1, fun x hx => h2 x ?_⟩
    simpa using hx
  | succ n ih =>
    intro X
    obtain ⟨S, h1, h2⟩ := window_bad hN X 1 zero_le_one le_rfl
    obtain ⟨T, t1, t2⟩ := ih (X + 1)
    refine ⟨S ∪ T, ?_, ?_⟩
    · refine le_trans (measure_union_le _ _) (le_trans (add_le_add h1 t1) ?_)
      rw [min_eq_right hb1, ← ENNReal.ofReal_add hb0
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hb0) (le_min hf0 hb0))]
      apply ENNReal.ofReal_le_ofReal
      push_cast; linarith
    · intro x hx hbad
      rcases le_total x (X + 1) with h | h
      · exact Or.inl (h2 x ⟨hx.1, h⟩ hbad)
      · refine Or.inr (t2 x ⟨h, ?_⟩ hbad)
        have := hx.2
        push_cast at this
        linarith

/-- The sharp Lemma 5 bound. -/
noncomputable def BndS (N w : ℕ) (l : ℝ) : ℝ :=
  2 * l / N + 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * w)

theorem BndS_nonneg {N w : ℕ} {l : ℝ} (hN : 2 ≤ N) (hl : 0 ≤ l) : 0 ≤ BndS N w l := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold BndS
  exact add_nonneg (div_nonneg (by linarith) (by positivity))
    (div_nonneg (by linarith) (by positivity))

/-- **Sharp Lemma 5.** -/
theorem lemma5S {N w : ℕ} (hN : 2 ≤ N) (hw : 0 < w) (a l : ℝ) (hl : 0 ≤ l) :
    ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal (BndS N w l) ∧
      ∀ t ∈ Icc a (a + l), ¬ Good N (w * t) → t ∈ S := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set u : ℝ := w * l with hu
  have hu0 : 0 ≤ u := mul_nonneg hwr.le hl
  set n : ℕ := ⌊u⌋₊ with hn
  set f : ℝ := u - n with hf
  have hf0 : 0 ≤ f := by
    have := Nat.floor_le hu0; rw [← hn] at this; linarith
  have hf1 : f ≤ 1 := by
    have := Nat.lt_floor_add_one u; rw [← hn] at this; linarith
  obtain ⟨S, h1, h2⟩ := windows_bad hN f hf0 hf1 n (w * a)
  refine ⟨(fun t => (w : ℝ) * t) ⁻¹' S, ?_, ?_⟩
  · rw [Real.volume_preimage_mul_left hwr.ne']
    refine le_trans (mul_le_mul_right h1 _) ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.2 hwr)]
    apply ENNReal.ofReal_le_ofReal
    set β : ℝ := 2 / N with hβ
    have hb0 : (0 : ℝ) ≤ β := by positivity
    have hb1 : β ≤ 1 := by rw [hβ, div_le_one (by linarith)]; exact hNr
    have key : (n : ℝ) * β + min f β ≤ u * β + β * (1 - β) := by
      have e : (n : ℝ) = u - f := by rw [hf]; ring
      rw [e]
      rcases le_total f β with h | h
      · rw [min_eq_left h]
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hb1)]
      · rw [min_eq_right h]
        nlinarith [mul_nonneg hb0 (sub_nonneg.2 h)]
    have e : BndS N w l = (w : ℝ)⁻¹ * (u * β + β * (1 - β)) := by
      unfold BndS; rw [hu, hβ]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hwr.le)
  · intro t ht hbad
    refine h2 _ ⟨mul_le_mul_of_nonneg_left ht.1 hwr.le, ?_⟩ hbad
    have : (w : ℝ) * t ≤ w * (a + l) := mul_le_mul_of_nonneg_left ht.2 hwr.le
    have e : (w : ℝ) * a + n + f = w * (a + l) := by rw [hf, hu]; ring
    linarith

theorem union_badS {N : ℕ} (hN : 2 ≤ N) (a l : ℝ) (hl : 0 ≤ l) :
    ∀ ws : List ℕ, (∀ w ∈ ws, 0 < w) →
      ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal ((ws.map (fun w => BndS N w l)).sum) ∧
        0 ≤ (ws.map (fun w => BndS N w l)).sum ∧
        ∀ t ∈ Icc a (a + l), (∃ w ∈ ws, ¬ Good N (w * t)) → t ∈ S := by
  intro ws
  induction ws with
  | nil => intro _; exact ⟨∅, by simp, by simp, by simp⟩
  | cons v vs ih =>
    intro hpos
    obtain ⟨S, c1, c0, cm⟩ := ih (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    obtain ⟨S', cv', cm'⟩ := lemma5S hN (hpos v List.mem_cons_self) a l hl
    have h0 : 0 ≤ BndS N v l := BndS_nonneg hN hl
    refine ⟨S' ∪ S, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ENNReal.ofReal_add h0 c0]
      exact le_trans (measure_union_le _ _) (add_le_add cv' c1)
    · rw [List.map_cons, List.sum_cons]; exact add_nonneg h0 c0
    · rintro t ht ⟨w, hw, hb⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inl (cm' t ht hb)
      · exact Or.inr (cm t ht ⟨w, hw, hb⟩)

/-- If every point of `[a, a+l]` is bad for one of the speeds then `l ≤ Σ BndS`. -/
theorem le_sum_of_coveredS {N : ℕ} (hN : 2 ≤ N) (a l : ℝ) (hl : 0 ≤ l) (ws : List ℕ)
    (hpos : ∀ w ∈ ws, 0 < w)
    (hcov : ∀ t ∈ Icc a (a + l), ∃ w ∈ ws, ¬ Good N (w * t)) :
    l ≤ (ws.map (fun w => BndS N w l)).sum := by
  obtain ⟨S, cv, c0, cm⟩ := union_badS hN a l hl ws hpos
  have hsub : Icc a (a + l) ⊆ S := fun t ht => cm t ht (hcov t ht)
  have h := le_trans (measure_mono (μ := volume) hsub) cv
  rwa [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_le_ofReal_iff c0] at h

end LRSpectrumFull.J56
