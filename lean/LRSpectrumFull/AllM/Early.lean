/- **Early times are never lonely** for `[1, N-36]` plus 35 further speeds, `N ≥ 731`.

With `h = ⌊N/2⌋`, every `t ∈ [0, (N+1)/(h N))` has a speed `v` with `‖v t‖ < 1/N`.
At the right endpoint every speed of the block `[1, N-36]` is again at distance `≥ 1/N`,
so the block gives nothing further.  For `N ≥ 195974` these sets still satisfy LRC. -/
import LRSpectrumFull.AllM.Main

namespace LRSpectrumFull.AllM

open LRSpectrumFull.J3 LRSpectrumFull.J9

/-- The window cover obtained by padding, with the added speeds listed explicitly. -/
theorem cover_block {N : ℕ} (hN : 731 ≤ N) {W : Finset ℕ} (hc : Covers N (N - 36) W)
    (j : ℕ) (hj : 35 ≤ j) (h2 : 2 * j + 2 ≤ N) :
    Covers N (N - j - 1) (W ∪ Finset.Ioc (N - j - 1) (N - 36)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have e : N - 35 - 1 = N - 36 := by omega
    rw [e, Finset.Ioc_self, Finset.union_empty]; exact hc
  | succ i hi ih =>
    have p := cover_pad_raw (N := N) (m := N - i - 1) (by omega) (by omega) (by omega)
      (ih (by omega))
    have e1 : N - (i + 1) - 1 = N - i - 1 - 1 := by omega
    have e2 : insert (N - i - 1) (W ∪ Finset.Ioc (N - i - 1) (N - 36))
        = W ∪ Finset.Ioc (N - i - 1 - 1) (N - 36) := by
      rw [← Finset.union_insert]
      congr 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [e2] at p
    rw [e1]; exact p

/-- Core statement: if `W` covers the window of `(N, N-36)`, then `[1, N-36] ∪ W` has no
time in `[0, (N+1)/(⌊N/2⌋ N))` at which all speeds are at distance `≥ 1/N`. -/
theorem block_union_bad {N : ℕ} (hN : 731 ≤ N) {W : Finset ℕ} (hc : Covers N (N - 36) W)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < ((N : ℝ) + 1) / (((N / 2 : ℕ) : ℝ) * N)) :
    ∃ v ∈ Finset.Icc 1 (N - 36) ∪ W, nearestIntDist ((v : ℝ) * t) < 1 / (N : ℝ) := by
  have hNr : (731 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set m : ℕ := (N + 1) / 2 with hm
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  -- the window cover, inside the final set
  have hwin : Covers N m (Finset.Icc 1 (N - 36) ∪ W) := by
    have p := cover_block hN hc ((N - 2) / 2) (by omega) (by omega)
    have e : N - (N - 2) / 2 - 1 = m := by omega
    rw [e] at p
    intro s s1 s2
    obtain ⟨v, hv, h⟩ := p s s1 s2
    refine ⟨v, ?_, h⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · exact Finset.mem_union_right _ hv
    · refine Finset.mem_union_left _ ?_
      rw [Finset.mem_Ioc] at hv
      rw [Finset.mem_Icc]; omega
  have hblock : ∀ j, 1 ≤ j → j ≤ N - 36 → j ∈ Finset.Icc 1 (N - 36) ∪ W :=
    fun j a b => Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨a, b⟩)
  by_cases c1 : t < 1 / (N : ℝ)
  · refine ⟨1, hblock 1 le_rfl (by omega), ?_⟩
    have h := nearestIntDist_le_dist (((1 : ℕ) : ℝ) * t) 0
    rw [Nat.cast_one, one_mul, Int.cast_zero, sub_zero, abs_of_nonneg ht0] at h
    rw [Nat.cast_one, one_mul]
    exact lt_of_le_of_lt h c1
  have c1' : 1 / (N : ℝ) ≤ t := not_lt.1 c1
  by_cases c2 : t ≤ ((N : ℝ) - 1) / ((m : ℝ) * (N : ℝ))
  · exact hwin t c1' c2
  have c2' : (N : ℝ) - 1 < t * ((m : ℝ) * N) :=
    (div_lt_iff₀ (mul_pos hm0 hN0)).1 (not_le.1 c2)
  by_cases c3 : t * ((m : ℝ) * N) < (N : ℝ) + 1
  · refine bad_of (by omega) m 1 (hblock m (by omega) (by omega)) rfl (by norm_num : ((1 : ℕ) : ℝ) = 1) ?_ ?_
    · have e : t * ((N : ℝ) * m) = t * ((m : ℝ) * N) := by ring
      rw [e, mul_one]; exact c2'
    · have e : t * ((N : ℝ) * m) = t * ((m : ℝ) * N) := by ring
      rw [e, mul_one]; exact c3
  have c3' : (N : ℝ) + 1 ≤ t * ((m : ℝ) * N) := not_lt.1 c3
  have hh0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    have : 0 < N / 2 := by omega
    exact_mod_cast this
  have ht' : t * (((N / 2 : ℕ) : ℝ) * N) < (N : ℝ) + 1 :=
    (lt_div_iff₀ (mul_pos hh0 hN0)).1 ht
  -- `N` is odd from here on
  have hodd : N / 2 + 1 = m := by
    by_contra hne
    have e : N / 2 = m := by omega
    rw [e] at ht'
    linarith
  have h2h : 2 * (N / 2) + 1 = N := by omega
  have h2hr : 2 * ((N / 2 : ℕ) : ℝ) + 1 = N := by exact_mod_cast h2h
  have h2mr : 2 * (m : ℝ) = (N : ℝ) + 1 := by
    have : 2 * m = N + 1 := by omega
    exact_mod_cast this
  have hge : 2 ≤ t * (N : ℝ) := by
    have e : t * ((m : ℝ) * N) = ((N : ℝ) + 1) * (t * N) / 2 := by
      rw [← h2mr]; ring
    rw [e] at c3'
    nlinarith
  by_cases c4 : t * (N : ℝ) = 2
  · -- `t = 2/N`: the speed which is bad at `1/N` is a multiple of `N`
    have hE : 1 / (N : ℝ) ≤ ((N : ℝ) - 1) / ((m : ℝ) * (N : ℝ)) := by
      have hmN : (m : ℝ) ≤ (N : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ hN0 (mul_pos hm0 hN0), one_mul]
      exact mul_le_mul_of_nonneg_right hmN hN0.le
    obtain ⟨v, hv, h⟩ := hwin (1 / (N : ℝ)) le_rfl hE
    have hdvd : N ∣ v := by
      by_contra hnd
      have hr0 : 0 < v % N := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
      have hr1 : v % N < N := Nat.mod_lt _ (by omega)
      have hw := Nat.div_add_mod v N
      have g : Good N ((v : ℝ) / (N : ℕ)) := by
        refine good_of_nat (z := v / N) (by omega) (by omega) ?_ ?_
        · have : v / N * N + 1 ≤ v := by rw [Nat.mul_comm]; omega
          exact Nat.mul_le_mul_right _ this
        · have : v + 1 ≤ (v / N + 1) * N := by
            rw [Nat.add_mul, one_mul, Nat.mul_comm (v / N)]; omega
          have := Nat.mul_le_mul_right N this
          rwa [Nat.add_mul, one_mul] at this
      have := le_nid_of_good (by omega) g
      rw [mul_one_div] at h
      exact absurd h (not_lt.2 this)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨v, hv, ?_⟩
    have e : (v : ℝ) * t = (((2 * q : ℕ) : ℤ) : ℝ) := by
      rw [hq]; push_cast
      linear_combination (q : ℝ) * c4
    rw [e, nearestIntDist_intCast]
    exact one_div_pos.2 hN0
  have c4' : 2 < t * (N : ℝ) := lt_of_le_of_ne hge (Ne.symm c4)
  refine bad_of (by omega) (N / 2) 1 (hblock (N / 2) (by omega) (by omega)) rfl
    (by norm_num : ((1 : ℕ) : ℝ) = 1) ?_ ?_
  · have e : t * ((N : ℝ) * ((N / 2 : ℕ) : ℝ)) = ((N : ℝ) - 1) * (t * N) / 2 := by
      have : (N : ℝ) - 1 = 2 * ((N / 2 : ℕ) : ℝ) := by linarith
      rw [this]; ring
    rw [e, mul_one]
    nlinarith
  · have e : t * ((N : ℝ) * ((N / 2 : ℕ) : ℝ)) = t * (((N / 2 : ℕ) : ℝ) * N) := by ring
    rw [e, mul_one]; exact ht'

/-- At `t = (N+1)/(⌊N/2⌋ N)` every speed of the block `[1, N-36]` is at distance `≥ 1/N`:
the interval of `block_union_bad` cannot be enlarged using the block alone. -/
theorem block_good_at_end {N j : ℕ} (hN : 731 ≤ N) (hj : 1 ≤ j) (hj2 : j ≤ N - 36) :
    1 / (N : ℝ) ≤ nearestIntDist ((j : ℝ) * (((N : ℝ) + 1) / (((N / 2 : ℕ) : ℝ) * N))) := by
  obtain ⟨h, hh⟩ : ∃ h, h = N / 2 := ⟨_, rfl⟩
  rw [← hh]
  have h2a : 2 * h ≤ N := by omega
  have h2b : N ≤ 2 * h + 1 := by omega
  have hq : 0 < h * N := Nat.mul_pos (by omega) (by omega)
  have e : (j : ℝ) * (((N : ℝ) + 1) / ((h : ℝ) * N))
      = ((j * (N + 1) : ℕ) : ℝ) / ((h * N : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  refine le_nid_of_good (by omega) ?_
  rcases lt_or_ge j h with c | c
  · refine good_of_nat (z := 0) (by omega) hq ?_ ?_
    · rw [zero_mul, zero_add, one_mul]
      refine Nat.mul_le_mul_right _ ?_
      exact le_trans (show h ≤ 1 * (N + 1) by omega) (Nat.mul_le_mul_right _ hj)
    · have k1 : j * (N + 1) + h ≤ h * N := by
        have a : (j + 1) * (N + 1) ≤ h * (N + 1) := Nat.mul_le_mul_right _ c
        have b : (j + 1) * (N + 1) = j * (N + 1) + (N + 1) := by ring
        have d : h * (N + 1) = h * N + h := by ring
        omega
      have := Nat.mul_le_mul_right N k1
      calc j * (N + 1) * N + h * N = (j * (N + 1) + h) * N := by ring
        _ ≤ h * N * N := this
        _ = (0 + 1) * N * (h * N) := by ring
  · refine good_of_nat (z := 1) (by omega) hq ?_ ?_
    · have k1 : (1 * N + 1) * h ≤ j * (N + 1) := by
        rw [one_mul, Nat.mul_comm]; exact Nat.mul_le_mul_right _ c
      have := Nat.mul_le_mul_right N k1
      calc (1 * N + 1) * (h * N) = (1 * N + 1) * h * N := by ring
        _ ≤ j * (N + 1) * N := this
    · have k1 : j * (N + 1) + h ≤ 2 * N * h := by
        rcases eq_or_lt_of_le c with c | c
        · subst c
          have a : h * (N + 2) ≤ h * (2 * N) := Nat.mul_le_mul_left _ (by omega)
          have b : h * (N + 2) = h * (N + 1) + h := by ring
          have d : h * (2 * N) = 2 * N * h := by ring
          omega
        · have a : j * (N + 1) ≤ (N - 36) * (N + 1) := Nat.mul_le_mul_right _ hj2
          have b : (N - 36) * (N + 1) + N ≤ N * (N - 1) := by
            obtain ⟨u, rfl⟩ : ∃ u, N = u + 36 := ⟨N - 36, by omega⟩
            have e1 : u + 36 - 36 = u := by omega
            have e2 : u + 36 - 1 = u + 35 := by omega
            rw [e1, e2]
            have e3 : (u + 36) * (u + 35) = u * (u + 36 + 1) + (u + 36) + (33 * u + 1224) := by
              ring
            exact e3 ▸ Nat.le_add_right _ _
          have d' : N - 1 ≤ 2 * h := by omega
          have d : N * (N - 1) ≤ N * (2 * h) := mul_le_mul' (le_refl N) d'
          have f : N * (2 * h) = 2 * N * h := by ring
          omega
      have := Nat.mul_le_mul_right N k1
      calc j * (N + 1) * N + h * N = (j * (N + 1) + h) * N := by ring
        _ ≤ 2 * N * h * N := this
        _ = (1 + 1) * N * (h * N) := by ring

/-- **Main theorem, sharp form.**  For every `N ≥ 731` there are 35 speeds `W` above `N-36`
such that `V = [1, N-36] ∪ W` has `N-1` elements and no `t ∈ [0, (N+1)/(⌊N/2⌋ N))` is lonely
at level `1/N`.  If moreover `N ≥ 195974`, some real `t` is lonely for `V` (LRC holds). -/
theorem early_sharp (N : ℕ) (hN : 731 ≤ N) :
    ∃ W : Finset ℕ, W.card = 35 ∧ (∀ w ∈ W, N - 36 < w) ∧
      (Finset.Icc 1 (N - 36) ∪ W).card = N - 1 ∧
      (∀ t : ℝ, 0 ≤ t → t < ((N : ℝ) + 1) / (((N / 2 : ℕ) : ℝ) * N) →
        ∃ v ∈ Finset.Icc 1 (N - 36) ∪ W, nearestIntDist ((v : ℝ) * t) < 1 / (N : ℝ)) ∧
      (195974 ≤ N → ∃ t : ℝ, ∀ v ∈ Finset.Icc 1 (N - 36) ∪ W,
        1 / (N : ℝ) ≤ nearestIntDist ((v : ℝ) * t)) := by
  obtain ⟨W, hcard, hgt, hc⟩ := cover35 N hN
  have hdis : Disjoint (Finset.Icc 1 (N - 36)) W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    have := hgt x hxW
    rw [Finset.mem_Icc] at hx
    omega
  have hVc : (Finset.Icc 1 (N - 36) ∪ W).card = N - 1 := by
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Icc, hcard]; omega
  refine ⟨W, hcard, hgt, hVc, fun t h0 h1 => block_union_bad hN hc t h0 h1, fun hbig => ?_⟩
  have hpos : ∀ w ∈ W, 0 < w := fun w hw => by have := hgt w hw; omega
  have hm : 2 * (9 * 35 - 2) ^ 2 ≤ N - 36 := by
    have e : 2 * (9 * 35 - 2) ^ 2 = 195938 := by norm_num
    omega
  obtain ⟨t, ht⟩ := LRSpectrumFull.ThmK.K1b_lrc_union (m := N - 36) (k := 35) (by omega) hm W
    hcard.le hpos
  refine ⟨t, fun v hv => ?_⟩
  have e : (((Finset.Icc 1 (N - 36) ∪ W).card : ℝ) + 1) = (N : ℝ) := by
    have : (Finset.Icc 1 (N - 36) ∪ W).card + 1 = N := by omega
    exact_mod_cast this
  have := ht v hv
  rwa [e] at this

/-- **Requested form.**  For every `N ≥ 731` there is a set `V` of positive integers,
`|V| ≤ N-1`, containing `1..N-36` and at most 35 further speeds, such that no
`t ∈ [0, (N-1)/(⌈N/2⌉ N)]` has `‖v t‖ ≥ 1/N` for all `v ∈ V`. -/
theorem early_not_lonely (N : ℕ) (hN : 731 ≤ N) :
    ∃ V : Finset ℕ, (∀ v ∈ V, 0 < v) ∧ V.card ≤ N - 1 ∧ Finset.Icc 1 (N - 36) ⊆ V ∧
      (V \ Finset.Icc 1 (N - 36)).card ≤ 35 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (((N : ℝ) - 1) / ((((N + 1) / 2 : ℕ) : ℝ) * N)),
        ¬ ∀ v ∈ V, 1 / (N : ℝ) ≤ nearestIntDist ((v : ℝ) * t) := by
  obtain ⟨W, hcard, hgt, hVc, hbad, -⟩ := early_sharp N hN
  refine ⟨Finset.Icc 1 (N - 36) ∪ W, ?_, hVc.le, Finset.subset_union_left, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact (Finset.mem_Icc.1 h).1
    · have := hgt v h; omega
  · refine le_trans (Finset.card_le_card ?_) hcard.le
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_union] at hv
    exact hv.1.resolve_left hv.2
  · intro t ht hall
    have hNr : (731 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hh0 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
      have : 0 < N / 2 := by omega
      exact_mod_cast this
    have hle : ((N / 2 : ℕ) : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
      have : N / 2 ≤ (N + 1) / 2 := by omega
      exact_mod_cast this
    have hlt : ((N : ℝ) - 1) / ((((N + 1) / 2 : ℕ) : ℝ) * N)
        < ((N : ℝ) + 1) / (((N / 2 : ℕ) : ℝ) * N) :=
      calc ((N : ℝ) - 1) / ((((N + 1) / 2 : ℕ) : ℝ) * N)
          ≤ ((N : ℝ) - 1) / (((N / 2 : ℕ) : ℝ) * N) :=
            div_le_div_of_nonneg_left (by linarith) (mul_pos hh0 hN0)
              (mul_le_mul_of_nonneg_right hle hN0.le)
        _ < ((N : ℝ) + 1) / (((N / 2 : ℕ) : ℝ) * N) :=
            div_lt_div_of_pos_right (by linarith) (mul_pos hh0 hN0)
    obtain ⟨v, hv, h⟩ := hbad t ht.1 (lt_of_le_of_lt ht.2 hlt)
    exact absurd (hall v hv) (not_le.2 h)

end LRSpectrumFull.AllM
