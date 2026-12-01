/- **Theorem K**: LRC level `1/(m+k+1)` for `[1,m]` plus any `k` positive speeds, when
`8k+1 ≤ N = m+k+1` and `65k+16 ≤ φ(q)` for all `q ∈ (m, m+k]`. -/
import LRSpectrumFull.ThmK.PropG
import LRSpectrumFull.MaxLoneliness

namespace LRSpectrumFull.ThmK

open LRSpectrumFull.J3 Finset

/-- `t = 1/N` is good for every speed not divisible by `N`. -/
theorem good_inv {N w : ℕ} (hN : 0 < N) (h : ¬ N ∣ w) : Good N (w * (1 / (N : ℝ))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv := Nat.div_add_mod w N
  set z := w / N
  set s := w % N with hs
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
  have hsN : s < N := Nat.mod_lt _ hN
  have e : (w : ℝ) * (1 / N) = z + s / N := by
    have : (N : ℝ) * z + s = w := by exact_mod_cast hdiv
    field_simp
    linear_combination (-1 : ℝ) * this
  have h1 : 1 / (N : ℝ) ≤ s / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hs0) hNr.le
  have h2 : (s : ℝ) / N ≤ 1 - 1 / N := by
    have h3 : (s : ℝ) + 1 ≤ N := by exact_mod_cast hsN
    have e2 : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / N := by field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right (by linarith) hNr.le
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [e, Int.cast_natCast]; linarith
  · rw [e, Int.cast_natCast]; linarith

/-- **Theorem K, safe-unit form** (PROOFK hypotheses (i), (ii)).  The speeds form a list
(repeats allowed) of at most `k` positive integers. -/
theorem theoremK_safe {m k : ℕ} (h8 : 8 * k + 1 ≤ m + k + 1)
    (hA : ∀ q, m < q → q ≤ m + k →
      4 * (k : ℝ) * (8 + 16 / ((m + k + 1 : ℕ) : ℝ)) ≤ ((SafeSet m q).card : ℝ))
    (hm : 1 ≤ m) (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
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
  have hk : 1 ≤ k := by
    have : 0 < ws.length := List.length_pos_of_mem hwN
    omega
  by_cases hG : ∃ q ∈ Finset.Ioc m (m + k), ∀ w ∈ ws, q ∣ w → q * m ≤ w * (N - q)
  · obtain ⟨q, hq, hlarge⟩ := hG
    rw [Finset.mem_Ioc] at hq
    exact propG (m := m) (N := N) (k := k) (q := q) hk hq.1 (by omega) (by omega)
      (by omega) h8 (by omega) (by omega) (hA q hq.1 hq.2) ws hlen hpos hlarge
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

/-- The totient hypothesis gives hypothesis (ii) (safe units). -/
theorem safe_of_totient {m k q : ℕ} (hk : 1 ≤ k) (h8 : 8 * k + 1 ≤ m + k + 1)
    (hq1 : m < q) (hq2 : q ≤ m + k) (hphi : 65 * k + 16 ≤ q.totient) :
    4 * (k : ℝ) * (8 + 16 / ((m + k + 1 : ℕ) : ℝ)) ≤ ((SafeSet m q).card : ℝ) := by
  have h := totient_le_safe (k := k) (by omega : 2 ≤ m) hq1 hq2
  have hA : 32 * k + 8 ≤ (SafeSet m q).card := by omega
  have hAr : 32 * (k : ℝ) + 8 ≤ ((SafeSet m q).card : ℝ) := by exact_mod_cast hA
  refine le_trans ?_ hAr
  have hNr : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by positivity
  have h8k : 8 * (k : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8 * k ≤ m + k + 1)
  have e : 4 * (k : ℝ) * (8 + 16 / ((m + k + 1 : ℕ) : ℝ))
      = 32 * k + 8 * (8 * k / ((m + k + 1 : ℕ) : ℝ)) := by ring
  have : 8 * (k : ℝ) / ((m + k + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hNr]; exact h8k
  rw [e]; linarith

/-- **Theorem K** (`Good` form).  `1 ≤ m` is only needed for `k = 0`. -/
theorem theoremK_good {m k : ℕ} (hm : 1 ≤ m) (h8 : 8 * k + 1 ≤ m + k + 1)
    (hphi : ∀ q, m < q → q ≤ m + k → 65 * k + 16 ≤ q.totient)
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → Good (m + k + 1) (i * t)) ∧
      ∀ w ∈ ws, Good (m + k + 1) (w * t) := by
  refine theoremK_safe h8 (fun q h1 h2 => ?_) hm ws hlen hpos
  exact safe_of_totient (by omega) h8 h1 h2 (hphi q h1 h2)

/-- **Theorem K**: one time at distance `≥ 1/(m+k+1)` from the integers for all of `[1,m]`
and all speeds of the list. -/
theorem theoremK {m k : ℕ} (hm : 1 ≤ m) (h8 : 8 * k + 1 ≤ m + k + 1)
    (hphi : ∀ q, m < q → q ≤ m + k → 65 * k + 16 ≤ q.totient)
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → 1 / ((m + k + 1 : ℕ) : ℝ) ≤ nearestIntDist (i * t)) ∧
      ∀ w ∈ ws, 1 / ((m + k + 1 : ℕ) : ℝ) ≤ nearestIntDist (w * t) := by
  obtain ⟨t, h1, h2⟩ := theoremK_good hm h8 hphi ws hlen hpos
  exact ⟨t, fun i a b => le_nid_of_good (by omega) (h1 i a b),
    fun w hw => le_nid_of_good (by omega) (h2 w hw)⟩

/-- **Theorem K, ML form**: every speed vector with entries in `[1,m] ∪ {a j : j < k}`. -/
theorem ML_ge {m k n : ℕ} (hm : 1 ≤ m) (h8 : 8 * k + 1 ≤ m + k + 1)
    (hphi : ∀ q, m < q → q ≤ m + k → 65 * k + 16 ≤ q.totient)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) (v : Fin (n + 1) → ℤ)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ ∃ j, v i = a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML v := by
  obtain ⟨t, h1, h2⟩ := theoremK hm h8 hphi (List.ofFn a) (by simp) (by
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

/-- The speed vector `(1, …, m, a 0, …, a (k-1))`, `m + k` entries. -/
def speeds (m k : ℕ) (a : Fin k → ℕ) : Fin (m - 1 + k + 1) → ℤ := fun i =>
  if i.val < m then (i.val : ℤ) + 1
  else if h : i.val - m < k then (a ⟨i.val - m, h⟩ : ℤ) else 1

theorem speeds_cases {m k : ℕ} (hm : 1 ≤ m) (a : Fin k → ℕ) (i : Fin (m - 1 + k + 1)) :
    (1 ≤ speeds m k a i ∧ speeds m k a i ≤ (m : ℤ)) ∨ ∃ j, speeds m k a i = a j := by
  unfold speeds
  split_ifs with h1 h2
  · left; omega
  · exact Or.inr ⟨_, rfl⟩
  · left; omega

theorem ML_speeds {m k : ℕ} (hm : 1 ≤ m) (h8 : 8 * k + 1 ≤ m + k + 1)
    (hphi : ∀ q, m < q → q ≤ m + k → 65 * k + 16 ≤ q.totient)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML (speeds m k a) :=
  ML_ge hm h8 hphi a ha _ (speeds_cases hm a)

/-- **LRC for the set `[1,m] ∪ W`** (review edit E1): `W` any set of at most `k` positive
speeds, which may meet `[1,m]`.  The level is `1/(|[1,m] ∪ W| + 1)`, obtained by applying
Theorem K to the distinct speeds of `W` outside `[1,m]`. -/
theorem lrc_union {m k : ℕ} (hm : 1 ≤ m) (h8 : 8 * k + 1 ≤ m + k + 1)
    (hphi : ∀ q, m < q → q ≤ m + k → 65 * k + 16 ≤ q.totient)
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
  obtain ⟨t, h1, h2⟩ := theoremK (m := m) (k := W'.card) hm (by omega)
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
