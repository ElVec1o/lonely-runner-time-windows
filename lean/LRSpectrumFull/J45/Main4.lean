/- J(4) on the finite range `4 ≤ m ≤ 28` (hypothesis-free), the ML corollary on that range, and
the reduction of the full J(4) to the range `m ≥ 29`.

NOT PROVED HERE: J(4) for `m ≥ 29` (`J4Large`). `J4_of_large` and `ML4_of_large` are
CONDITIONAL on it. -/
import LRSpectrumFull.J45.FinAll
import LRSpectrumFull.J3.Corollary

namespace LRSpectrumFull.J45

open LRSpectrumFull LRSpectrumFull.J3

/-- The window `[1/(m+k+1), (m+k)/(m(m+k+1))]`, level `1/(m+k+1)`, speeds in a list. -/
def WitL (k m : ℕ) (ws : List ℕ) : Prop :=
  ∃ t : ℝ, (1 / ((m + k + 1 : ℕ) : ℝ) ≤ t ∧
      t ≤ ((m + k : ℕ) : ℝ) / ((m * (m + k + 1) : ℕ) : ℝ)) ∧
    ∀ w ∈ ws, Good (m + k + 1) (w * t)

/-- Every speed `1 ≤ j ≤ m` is good on the whole window, for every `k ≥ 1`. -/
theorem lemma1k {k m j : ℕ} (hk : 1 ≤ k) (hm : 0 < m) (hj : 1 ≤ j) (hjm : j ≤ m) {t : ℝ}
    (hlo : 1 / ((m + k + 1 : ℕ) : ℝ) ≤ t)
    (hhi : t ≤ ((m + k : ℕ) : ℝ) / ((m * (m + k + 1) : ℕ) : ℝ)) :
    Good (m + k + 1) (j * t) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjmr : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hNr : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have ht0 : 0 ≤ t := le_trans (by positivity) hlo
  refine ⟨0, ?_, ?_⟩
  · rw [Int.cast_zero, zero_add]
    calc 1 / ((m + k + 1 : ℕ) : ℝ) ≤ t := hlo
      _ = 1 * t := (one_mul t).symm
      _ ≤ j * t := mul_le_mul_of_nonneg_right hjr ht0
  · rw [Int.cast_zero, zero_add]
    calc (j : ℝ) * t ≤ m * (((m + k : ℕ) : ℝ) / ((m * (m + k + 1) : ℕ) : ℝ)) :=
          mul_le_mul hjmr hhi ht0 hmr.le
      _ = 1 - 1 / ((m + k + 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < (m : ℝ) + k + 1 := by positivity
        push_cast; field_simp; ring

/-- From the finite check to the statement for arbitrary positive speeds, any `k ≤ m`. -/
theorem witL_of_fcheck {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (h : fcheck (m + k + 1) k (m + 1) [⟨1, m + k + 1, m + k, m * (m + k + 1)⟩] = true)
    (ws : List ℕ) (hlen : ws.length = k) (hpos : ∀ w ∈ ws, 0 < w) : WitL k m ws := by
  have hm : 0 < m := by omega
  have hv : ∀ I ∈ [(⟨1, m + k + 1, m + k, m * (m + k + 1)⟩ : Iv)], I.valid := by
    intro I hI
    rw [List.mem_singleton] at hI
    subst hI
    refine ⟨by show 0 < m + k + 1; omega,
      by show 0 < m * (m + k + 1); exact Nat.mul_pos hm (by omega), ?_⟩
    show 1 * (m * (m + k + 1)) ≤ (m + k) * (m + k + 1)
    rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hc := check_of_fcheck (N := m + k + 1) (by omega) k (m + 1) _ (by omega) hv h
  set vs : List ℕ := (ws.map (fun w => max w (m + 1))).mergeSort (fun a b => decide (a ≤ b))
    with hvs
  have hperm : vs.Perm (ws.map (fun w => max w (m + 1))) := List.mergeSort_perm _ _
  have hsort : vs.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (ws.map (fun w => max w (m + 1)))
    simpa only [decide_eq_true_eq] using this
  have hge : ∀ w ∈ vs, m + 1 ≤ w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hw)
    exact le_max_right _ _
  obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := check_sound (N := m + k + 1) (by omega) k (m + 1) _ (by omega)
    (by omega) hv hc vs (by rw [hperm.length_eq, List.length_map, hlen]) hsort hge
  rw [List.mem_singleton] at hI
  subst hI
  obtain ⟨t1, t2⟩ := ht
  simp only [Iv.lo, Iv.hi, Nat.cast_one] at t1 t2
  refine ⟨t, ⟨t1, t2⟩, fun w hw => ?_⟩
  have g := hg (max w (m + 1)) (hperm.mem_iff.2 (List.mem_map.2 ⟨w, hw, rfl⟩))
  rcases le_or_gt w m with hwm | hwm
  · exact lemma1k hk hm (hpos w hw) hwm t1 t2
  · rwa [max_eq_left (by omega : m + 1 ≤ w)] at g

/-- The J(4) conclusion for one `m`, in terms of the distance to the nearest integer. -/
def J4At (m a b c d : ℕ) : Prop :=
  ∃ t : ℝ, 1 / ((m : ℝ) + 5) ≤ t ∧ t ≤ ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5)) ∧
    1 / ((m : ℝ) + 5) ≤ nearestIntDist ((a : ℝ) * t) ∧
    1 / ((m : ℝ) + 5) ≤ nearestIntDist ((b : ℝ) * t) ∧
    1 / ((m : ℝ) + 5) ≤ nearestIntDist ((c : ℝ) * t) ∧
    1 / ((m : ℝ) + 5) ≤ nearestIntDist ((d : ℝ) * t)

/-- **J(4)**: the full statement (a target; only proved here conditionally). -/
def J4Statement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → J4At m a b c d

/-- The missing part. -/
def J4Large : Prop :=
  ∀ m : ℕ, 29 ≤ m → ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → J4At m a b c d

/-- **J(4) for `4 ≤ m ≤ 28`**, no hypotheses. -/
theorem J4_small (m : ℕ) (h1 : 4 ≤ m) (h2 : m ≤ 28) (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : J4At m a b c d := by
  obtain ⟨t, ⟨t1, t2⟩, g⟩ := witL_of_fcheck (k := 4) (m := m) (by omega) h1
    (fcheck4_all m h1 h2) [a, b, c, d] rfl (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption)
  have eN : ((m + 4 + 1 : ℕ) : ℝ) = (m : ℝ) + 5 := by push_cast; ring
  have e4 : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
  have eD : ((m * (m + 4 + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 5) := by push_cast; ring
  rw [eN] at t1
  rw [e4, eD] at t2
  have f : ∀ w ∈ [a, b, c, d], 1 / ((m : ℝ) + 5) ≤ nearestIntDist ((w : ℝ) * t) := by
    intro w hw
    have := le_nid_of_good (by omega : 0 < m + 4 + 1) (g w hw)
    rwa [eN] at this
  exact ⟨t, t1, t2, f a (by simp), f b (by simp), f c (by simp), f d (by simp)⟩

/-- CONDITIONAL: J(4) follows from the range `m ≥ 29`. -/
theorem J4_of_large (H : J4Large) : J4Statement := by
  intro m hm a b c d ha hb hc hd
  rcases le_or_gt m 28 with h | h
  · exact J4_small m hm h a b c d ha hb hc hd
  · exact H m h a b c d ha hb hc hd

/-- ML bound from one J(4) instance, for every vector with entries in `[1,m] ∪ {a,b,c,d}`. -/
theorem ML_ge_of_J4At {n : ℕ} (v : Fin (n + 1) → ℤ) {m a b c d : ℕ} (hm : 0 < m)
    (H : J4At m a b c d)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ v i = a ∨ v i = b ∨ v i = c ∨ v i = d) :
    1 / ((m : ℝ) + 5) ≤ ML v := by
  obtain ⟨t, hlo, hhi, ga, gb, gc, gd⟩ := H
  refine le_trans (le_gap v t _ fun i => ?_) (le_csSup (bddAbove_range_gap v) ⟨t, rfl⟩)
  have eN : ((m + 4 + 1 : ℕ) : ℝ) = (m : ℝ) + 5 := by push_cast; ring
  rcases hv i with ⟨h1, h2⟩ | h | h | h | h
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, v i = j := ⟨(v i).toNat, by omega⟩
    have g := lemma1k (k := 4) (m := m) (j := j) (by omega) hm (by omega) (by omega) (t := t)
      (by rw [eN]; exact hlo)
      (by
        have e4 : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
        have eD : ((m * (m + 4 + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 5) := by
          push_cast; ring
        rw [e4, eD]; exact hhi)
    have := le_nid_of_good (by omega : 0 < m + 4 + 1) g
    rw [eN] at this
    rw [hj, Int.cast_natCast]; exact this
  · rw [h, Int.cast_natCast]; exact ga
  · rw [h, Int.cast_natCast]; exact gb
  · rw [h, Int.cast_natCast]; exact gc
  · rw [h, Int.cast_natCast]; exact gd

/-- **ML corollary for `4 ≤ m ≤ 28`**, no hypotheses. -/
theorem ML_ge_small {n : ℕ} (v : Fin (n + 1) → ℤ) {m a b c d : ℕ} (h1 : 4 ≤ m) (h2 : m ≤ 28)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ v i = a ∨ v i = b ∨ v i = c ∨ v i = d) :
    1 / ((m : ℝ) + 5) ≤ ML v :=
  ML_ge_of_J4At v (by omega) (J4_small m h1 h2 a b c d ha hb hc hd) hv

/-- The speed vector `(1, …, m, a, b, c, d)`. -/
def speeds4 (m a b c d : ℕ) : Fin (m + 3 + 1) → ℤ := fun i =>
  if i.val < m then (i.val : ℤ) + 1 else if i.val = m then (a : ℤ)
  else if i.val = m + 1 then (b : ℤ) else if i.val = m + 2 then (c : ℤ) else (d : ℤ)

theorem speeds4_cases (m a b c d : ℕ) (i : Fin (m + 3 + 1)) :
    (1 ≤ speeds4 m a b c d i ∧ speeds4 m a b c d i ≤ (m : ℤ)) ∨ speeds4 m a b c d i = a ∨
      speeds4 m a b c d i = b ∨ speeds4 m a b c d i = c ∨ speeds4 m a b c d i = d := by
  unfold speeds4
  split_ifs with h1 h2 h3 h4
  · left; omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem ML_speeds4_small {m a b c d : ℕ} (h1 : 4 ≤ m) (h2 : m ≤ 28) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1 / ((m : ℝ) + 5) ≤ ML (speeds4 m a b c d) :=
  ML_ge_small _ h1 h2 ha hb hc hd (speeds4_cases m a b c d)

/-- CONDITIONAL on `J4Large`. -/
theorem ML4_of_large (H : J4Large) {m a b c d : ℕ} (hm : 4 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 1 / ((m : ℝ) + 5) ≤ ML (speeds4 m a b c d) :=
  ML_ge_of_J4At _ (by omega) (J4_of_large H m hm a b c d ha hb hc hd) (speeds4_cases m a b c d)

/-- Non-vacuity. -/
theorem J4_instance : J4At 4 5 6 7 8 :=
  J4_small 4 (le_refl _) (by omega) 5 6 7 8 (by omega) (by omega) (by omega) (by omega)

theorem ML_instance : 1 / ((28 : ℝ) + 5) ≤ ML (speeds4 28 29 31 33 1000000) := by
  have := ML_speeds4_small (m := 28) (a := 29) (b := 31) (c := 33) (d := 1000000) (by omega)
    (le_refl _) (by omega) (by omega) (by omega) (by omega)
  simpa using this

/-- Negative control: at the level `1/(m+4)` (here `m = 5`, `N = 9`) the checker rejects. -/
theorem control_wrong_level : fcheck 9 4 6 [⟨1, 9, 8, 45⟩] = false := by decide +kernel

end LRSpectrumFull.J45
