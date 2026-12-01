/- **Theorem K, sharpened**: LRC level `1/(m+k+1)` for `[1,m]` plus any `k` positive speeds,
when `9k - 1 ≤ φ(q)` for all `q ∈ (m, m+k]`.  No other size condition. -/
import LRSpectrumFull.ThmK.PropG2
import LRSpectrumFull.ThmK.Main

namespace LRSpectrumFull.ThmK

open LRSpectrumFull.J3 Finset

/-- Safe-unit form: `k ≤ m + 1` and `4 k q < |A_q| (m+k+1)` for all `q ∈ (m, m+k]`. -/
theorem theoremK2_safe {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m + 1)
    (hA : ∀ q, m < q → q ≤ m + k → 4 * k * q < (SafeSet m q).card * (m + k + 1))
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → Good (m + k + 1) (i * t)) ∧
      ∀ w ∈ ws, Good (m + k + 1) (w * t) := by
  set N := m + k + 1 with hNdef
  have hN0 : 0 < N := by omega
  by_cases hbase : ∃ wN ∈ ws, N ∣ wN
  swap
  · refine ⟨1 / (N : ℝ), fun i hi1 him => ?_, fun w hw => ?_⟩
    · refine good_inv hN0 (fun h => ?_)
      have := Nat.le_of_dvd (by omega) h
      omega
    · exact good_inv hN0 (fun h => hbase ⟨w, hw, h⟩)
  obtain ⟨wN, hwN, hNw⟩ := hbase
  by_cases hG : ∃ q ∈ Finset.Ioc m (m + k), ∀ w ∈ ws, q ∣ w → q * m ≤ w * (N - q)
  · obtain ⟨q, hq, hlarge⟩ := hG
    rw [Finset.mem_Ioc] at hq
    have hsep : 2 * (N - q) ≤ N * m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 1 := by omega
        subst this; omega
      · have : N * 2 ≤ N * m := Nat.mul_le_mul_left _ h
        omega
    exact propG2 (m := m) (N := N) (k := k) (q := q) hq.1 (by omega) (by omega) (by omega)
      hsep (hA q hq.1 hq.2) ws hlen hpos hlarge
  · exfalso
    have hex : ∀ q ∈ Finset.Ioc m (m + k), ∃ w ∈ ws, q ∣ w ∧ w * (N - q) < q * m := by
      intro q hq
      by_contra hc
      refine hG ⟨q, hq, fun w hw hd => ?_⟩
      by_contra hlt
      exact hc ⟨w, hw, hd, not_le.1 hlt⟩
    choose! f hf using hex
    have hinj : Set.InjOn f (Finset.Ioc m (m + k) : Set ℕ) := by
      intro q hq q' hq' h
      by_contra hne
      have hq1 : q ∈ Finset.Ioc m (m + k) := hq
      have hq2 : q' ∈ Finset.Ioc m (m + k) := hq'
      obtain ⟨a1, a2, a3⟩ := hf q hq1
      obtain ⟨_, b2, b3⟩ := hf q' hq2
      rw [← h] at b2 b3
      rw [Finset.mem_Ioc] at hq1 hq2
      exact lemma4a (m := m) (N := N) hq1.1 hq2.1 (by omega) (by omega) hne
        (hpos _ a1) a2 b2 a3 b3
    have hsub : (Finset.Ioc m (m + k)).image f ⊆ ws.toFinset := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
      exact List.mem_toFinset.2 (hf q hq).1
    have hcard : ws.toFinset.card ≤ ((Finset.Ioc m (m + k)).image f).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc]
      exact le_trans (List.toFinset_card_le ws) (by omega)
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hwN' : wN ∈ (Finset.Ioc m (m + k)).image f := by
      rw [heq]; exact List.mem_toFinset.2 hwN
    obtain ⟨q, hq, hfq⟩ := Finset.mem_image.1 hwN'
    obtain ⟨_, a2, a3⟩ := hf q hq
    rw [hfq] at a2 a3
    rw [Finset.mem_Ioc] at hq
    exact lemma4b (m := m) (N := N) (by omega) (by omega) (by omega) (hpos _ hwN) a2 hNw a3

/-- **Theorem K2** (`Good` form): `9k ≤ φ(q) + 1` on `(m, m+k]`. -/
theorem theoremK2_good {m k : ℕ} (hm : 1 ≤ m)
    (hphi : ∀ q, m < q → q ≤ m + k → 9 * k ≤ q.totient + 1)
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → Good (m + k + 1) (i * t)) ∧
      ∀ w ∈ ws, Good (m + k + 1) (w * t) := by
  have h9 : 1 ≤ k → 9 * k ≤ m + 1 := by
    intro hk
    have h1 := hphi (m + 1) (by omega) (by omega)
    have h2 := Nat.totient_lt (m + 1) (by omega)
    omega
  refine theoremK2_safe hm ?_ (fun q h1 h2 => ?_) ws hlen hpos
  · rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · have := h9 h; omega
  · have hk : 1 ≤ k := by omega
    have hm2 : 2 ≤ m := by have := h9 hk; omega
    have h := totient_le_safe (k := k) hm2 h1 h2
    have h3 := hphi q h1 h2
    have h4 : 4 * k ≤ (SafeSet m q).card := by omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show q < m + k + 1 by omega)
      (by omega)) (Nat.mul_le_mul_right _ h4)

/-- **Theorem K2**: one time at distance `≥ 1/(m+k+1)` from the integers for all of `[1,m]`
and all speeds of the list. -/
theorem theoremK2 {m k : ℕ} (hm : 1 ≤ m)
    (hphi : ∀ q, m < q → q ≤ m + k → 9 * k ≤ q.totient + 1)
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → 1 / ((m + k + 1 : ℕ) : ℝ) ≤ nearestIntDist (i * t)) ∧
      ∀ w ∈ ws, 1 / ((m + k + 1 : ℕ) : ℝ) ≤ nearestIntDist (w * t) := by
  obtain ⟨t, h1, h2⟩ := theoremK2_good hm hphi ws hlen hpos
  exact ⟨t, fun i a b => le_nid_of_good (by omega) (h1 i a b),
    fun w hw => le_nid_of_good (by omega) (h2 w hw)⟩

/-- ML form. -/
theorem ML_ge2 {m k n : ℕ} (hm : 1 ≤ m)
    (hphi : ∀ q, m < q → q ≤ m + k → 9 * k ≤ q.totient + 1)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) (v : Fin (n + 1) → ℤ)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ ∃ j, v i = a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML v := by
  obtain ⟨t, h1, h2⟩ := theoremK2 hm hphi (List.ofFn a) (by simp) (by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
    exact ha j)
  have e : ((m + k + 1 : ℕ) : ℝ) = (m : ℝ) + k + 1 := by push_cast; ring
  rw [e] at h1 h2
  refine le_trans (le_gap v t _ fun i => ?_) (le_csSup (bddAbove_range_gap v) ⟨t, rfl⟩)
  rcases hv i with ⟨b1, b2⟩ | ⟨j, hj⟩
  · obtain ⟨x, hx⟩ : ∃ x : ℕ, v i = x := ⟨(v i).toNat, by omega⟩
    have := h1 x (by omega) (by omega)
    rw [hx, Int.cast_natCast]; exact this
  · rw [hj, Int.cast_natCast]
    exact h2 _ (List.mem_ofFn.2 ⟨j, rfl⟩)

theorem ML_speeds2 {m k : ℕ} (hm : 1 ≤ m)
    (hphi : ∀ q, m < q → q ≤ m + k → 9 * k ≤ q.totient + 1)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML (speeds m k a) :=
  ML_ge2 hm hphi a ha _ (speeds_cases hm a)

/-- **LRC for the set `[1,m] ∪ W`**, `|W| ≤ k`, level `1/(|[1,m] ∪ W| + 1)`. -/
theorem lrc_union2 {m k : ℕ} (hm : 1 ≤ m)
    (hphi : ∀ q, m < q → q ≤ m + k → 9 * k ≤ q.totient + 1)
    (W : Finset ℕ) (hW : W.card ≤ k) (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) := by
  set W' := W \ Finset.Icc 1 m with hW'
  have hk' : W'.card ≤ k := le_trans (Finset.card_le_card Finset.sdiff_subset) hW
  have hcard : (Finset.Icc 1 m ∪ W).card = m + W'.card := by
    rw [← Finset.union_sdiff_self_eq_union, ← hW',
      Finset.card_union_of_disjoint (by rw [hW']; exact Finset.disjoint_sdiff),
      Nat.card_Icc]
    omega
  obtain ⟨t, h1, h2⟩ := theoremK2 (m := m) (k := W'.card) hm
    (fun q a b => le_trans (by omega) (hphi q a (by omega))) W'.toList
    (by rw [Finset.length_toList]) (fun w hw => by
      rw [Finset.mem_toList, hW', Finset.mem_sdiff] at hw
      exact hpos w hw.1)
  have e : ((m + W'.card + 1 : ℕ) : ℝ) = ((Finset.Icc 1 m ∪ W).card : ℝ) + 1 := by
    rw [hcard]; push_cast; ring
  rw [e] at h1 h2
  refine ⟨t, fun x hx => ?_⟩
  by_cases hx' : x ∈ Finset.Icc 1 m
  · rw [Finset.mem_Icc] at hx'
    exact h1 x hx'.1 hx'.2
  · refine h2 x ?_
    rw [Finset.mem_toList, hW', Finset.mem_sdiff]
    rcases Finset.mem_union.1 hx with h | h
    · exact absurd h hx'
    · exact ⟨h, hx'⟩

end LRSpectrumFull.ThmK
