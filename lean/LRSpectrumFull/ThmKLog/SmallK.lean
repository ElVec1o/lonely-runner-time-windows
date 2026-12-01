/- **`[1,m]` plus at most five arbitrary speeds**, from J(1)..J(5).  The only condition is
`k' ≤ m` and `1 ≤ m`, where `k' = |W \ [1,m]|`; in particular every `m ≥ 5` is covered. -/
import LRSpectrumFull.J12.Main
import LRSpectrumFull.J45.Large
import LRSpectrumFull.J56.Main5

namespace LRSpectrumFull.ThmKLog

open LRSpectrumFull.J9 Finset

/-- J(k) for `k ≤ 5`, every `m ≥ max k 1`. -/
theorem JAt_le_five {k m : ℕ} (hk : k ≤ 5) (hm : 1 ≤ m) (hkm : k ≤ m)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) : JAt k m w := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact J12.JAt_of_pivot (q := m + 1) (by omega) (by omega) (by omega) (fun i => i.elim0)
  · exact J12.JStatement_one m hkm w hw
  · exact J12.JStatement_two m hkm w hw
  · exact JStatement_three_iff.2 J3.J3 m hkm w hw
  · exact JStatement_four_iff.2 J45.J4 m hkm w hw
  · exact J56.J5 m hkm w hw

/-- ML form: all entries in `[1,m] ∪ {a j}`, `k ≤ 5`, `max k 1 ≤ m`; level `1/(m+k+1)`. -/
theorem ML_ge_le_five {m k n : ℕ} (hk : k ≤ 5) (hm : 1 ≤ m) (hkm : k ≤ m)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) (v : Fin (n + 1) → ℤ)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ ∃ j, v i = a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML v := by
  obtain ⟨t, t1, t2, g⟩ := JAt_le_five hk hm hkm a ha
  refine le_trans (le_gap v t _ fun i => ?_) (le_csSup (bddAbove_range_gap v) ⟨t, rfl⟩)
  rcases hv i with ⟨b1, b2⟩ | ⟨j, hj⟩
  · obtain ⟨x, hx⟩ : ∃ x : ℕ, v i = x := ⟨(v i).toNat, by omega⟩
    have eN : ((m + k + 1 : ℕ) : ℝ) = (m : ℝ) + k + 1 := by push_cast; ring
    have e1 : ((m + k : ℕ) : ℝ) = (m : ℝ) + k := by push_cast; ring
    have eD : ((m * (m + k + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + k + 1) := by
      push_cast; ring
    have gd : J3.Good (m + k + 1) ((x : ℝ) * t) := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · -- `k = 0`
        have hmr : (0 : ℝ) < m := by exact_mod_cast hm
        have hNr : (0 : ℝ) < (m : ℝ) + k + 1 := by positivity
        have ht0 : 0 ≤ t := le_trans (by positivity) t1
        have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
        have hxm : (x : ℝ) ≤ m := by exact_mod_cast (by omega : x ≤ m)
        refine ⟨0, ?_, ?_⟩
        · rw [Int.cast_zero, zero_add, eN]
          exact le_trans t1 (le_mul_of_one_le_left ht0 hx1)
        · rw [Int.cast_zero, zero_add, eN]
          refine le_trans (mul_le_mul hxm t2 ht0 hmr.le) (le_of_eq ?_)
          have k0 : (k : ℝ) = 0 := by exact_mod_cast h0
          rw [k0]; field_simp; ring
      · exact J45.lemma1k (k := k) (m := m) (j := x) h0 (by omega) (by omega) (by omega)
          (by rw [eN]; exact t1) (by rw [e1, eD]; exact t2)
    have := J3.le_nid_of_good (by omega : 0 < m + k + 1) gd
    rw [eN] at this
    rw [hx, Int.cast_natCast]; exact this
  · rw [hj, Int.cast_natCast]; exact g j

/-- **LRC for `[1,m] ∪ W`**, `1 ≤ m`, provided at most `5` and at most `m` elements of `W`
lie outside `[1,m]`; level `1/(|[1,m] ∪ W| + 1)`. -/
theorem lrc_union_outside (m : ℕ) (hm : 1 ≤ m) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    (h5 : (W \ Finset.Icc 1 m).card ≤ 5) (hkm : (W \ Finset.Icc 1 m).card ≤ m) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) := by
  set W' := W \ Finset.Icc 1 m with hW'
  have hcard : (Finset.Icc 1 m ∪ W).card = m + W'.card := by
    rw [← Finset.union_sdiff_self_eq_union, ← hW',
      Finset.card_union_of_disjoint (by rw [hW']; exact Finset.disjoint_sdiff),
      Nat.card_Icc]
    omega
  set a : Fin W'.card → ℕ := fun j => (W'.equivFin.symm j).1 with hadef
  have ha : ∀ j, 0 < a j := fun j => by
    have h : (W'.equivFin.symm j).1 ∈ W \ Finset.Icc 1 m := (W'.equivFin.symm j).2
    exact hpos _ (Finset.mem_sdiff.1 h).1
  obtain ⟨t, t1, t2, g⟩ := JAt_le_five h5 hm hkm a ha
  have e : (m : ℝ) + (W'.card : ℕ) + 1 = ((Finset.Icc 1 m ∪ W).card : ℝ) + 1 := by
    rw [hcard]; push_cast; ring
  refine ⟨t, fun x hx => ?_⟩
  rw [← e]
  by_cases hx' : x ∈ Finset.Icc 1 m
  · rw [Finset.mem_Icc] at hx'
    have eN : ((m + W'.card + 1 : ℕ) : ℝ) = (m : ℝ) + (W'.card : ℕ) + 1 := by
      push_cast; ring
    rcases Nat.eq_zero_or_pos W'.card with h0 | h0
    · have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      have ht0 : 0 ≤ t := le_trans (by positivity) t1
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx'.1
      have hxm : (x : ℝ) ≤ m := by exact_mod_cast hx'.2
      have gd : J3.Good (m + W'.card + 1) ((x : ℝ) * t) := by
        refine ⟨0, ?_, ?_⟩
        · rw [Int.cast_zero, zero_add, eN]
          exact le_trans t1 (le_mul_of_one_le_left ht0 hx1)
        · rw [Int.cast_zero, zero_add, eN]
          refine le_trans (mul_le_mul hxm t2 ht0 hmr.le) (le_of_eq ?_)
          have k0 : ((W'.card : ℕ) : ℝ) = 0 := by exact_mod_cast h0
          rw [k0]; field_simp; ring
      have := J3.le_nid_of_good (by omega : 0 < m + W'.card + 1) gd
      rwa [eN] at this
    · have e1 : ((m + W'.card : ℕ) : ℝ) = (m : ℝ) + (W'.card : ℕ) := by push_cast; ring
      have eD : ((m * (m + W'.card + 1) : ℕ) : ℝ)
          = (m : ℝ) * ((m : ℝ) + (W'.card : ℕ) + 1) := by push_cast; ring
      have gd := J45.lemma1k (k := W'.card) (m := m) (j := x) h0 (by omega) hx'.1 hx'.2
        (t := t) (by rw [eN]; exact t1) (by rw [e1, eD]; exact t2)
      have := J3.le_nid_of_good (by omega : 0 < m + W'.card + 1) gd
      rwa [eN] at this
  · have hxW' : x ∈ W' := by
      rw [hW', Finset.mem_sdiff]
      rcases Finset.mem_union.1 hx with h | h
      · exact absurd h hx'
      · exact ⟨h, hx'⟩
    have hax : a (W'.equivFin ⟨x, hxW'⟩) = x := by simp [hadef]
    have := g (W'.equivFin ⟨x, hxW'⟩)
    rwa [hax] at this

/-- `|W| ≤ 5` and `max |W| 1 ≤ m`. -/
theorem lrc_union_five (m : ℕ) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    (h5 : W.card ≤ 5) (hm : 1 ≤ m) (hkm : W.card ≤ m) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  have h : (W \ Finset.Icc 1 m).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
  lrc_union_outside m hm W hpos (le_trans h h5) (le_trans h hkm)

/-- **Every `m ≥ 5`, every set `W` of at most five positive speeds.** -/
theorem lrc_union_five_all (m : ℕ) (hm : 5 ≤ m) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    (h5 : W.card ≤ 5) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  lrc_union_five m W hpos h5 (by omega) (by omega)

end LRSpectrumFull.ThmKLog

#print axioms LRSpectrumFull.ThmKLog.JAt_le_five
#print axioms LRSpectrumFull.ThmKLog.ML_ge_le_five
#print axioms LRSpectrumFull.ThmKLog.lrc_union_outside
#print axioms LRSpectrumFull.ThmKLog.lrc_union_five
#print axioms LRSpectrumFull.ThmKLog.lrc_union_five_all
