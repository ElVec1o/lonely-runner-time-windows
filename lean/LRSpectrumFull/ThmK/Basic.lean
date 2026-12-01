/- Theorem K (I(k): `[m]` plus any `k` speeds): Lemma 1 (safe segments), the count of safe
units, Lemma 2 (hit count) and Lemma 4 (moduli are not shareable).  Level `1/N`, `N = m+k+1`. -/
import LRSpectrumFull.J3.Basic

namespace LRSpectrumFull.ThmK

open LRSpectrumFull.J3 Finset

/-- A unit `a` mod `q` is *safe* for `[m]` if every `i ∈ [1,m]` with `i a ≡ -1 (mod q)`
satisfies `2 i ≤ m`. -/
def Safe (m q a : ℕ) : Prop :=
  q.Coprime a ∧ ∀ i ∈ Finset.Icc 1 m, q ∣ i * a + 1 → 2 * i ≤ m

instance (m q a : ℕ) : Decidable (Safe m q a) := by unfold Safe; infer_instance

/-- The safe units `A_q`. -/
def SafeSet (m q : ℕ) : Finset ℕ := (Finset.range q).filter (Safe m q)

/-- **Lemma 1**: `[1,m]` is good at level `1/N` on `[a/q, a/q + 2 (N-q)/(qNm)]`. -/
theorem lemma1 {m N q a i : ℕ} (hmq : m < q) (hqN : q < N) (hN2 : N ≤ 2 * q)
    (ha : Safe m q a) (hi1 : 1 ≤ i) (him : i ≤ m) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ 2 * (((N : ℝ) - q) / (q * N * m))) :
    Good N (i * ((a : ℝ) / q + d)) := by
  have hm : 0 < m := by omega
  have hq : 0 < q := by omega
  have hN : 0 < N := by omega
  set ρ := i * a % q with hρ
  set z := i * a / q with hz
  have hdiv : q * z + ρ = i * a := Nat.div_add_mod (i * a) q
  have hρq : ρ < q := Nat.mod_lt _ hq
  have hρ0 : 0 < ρ := by
    refine Nat.pos_of_ne_zero (fun h => ?_)
    have h1 : q ∣ i * a := Nat.dvd_of_mod_eq_zero h
    have h2 : q ∣ i := (Nat.Coprime.dvd_of_dvd_mul_right ha.1 h1)
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hir : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have himr : (i : ℝ) ≤ m := by exact_mod_cast him
  have hqNr : (q : ℝ) ≤ N := by exact_mod_cast hqN.le
  have hN2r : (N : ℝ) ≤ 2 * q := by exact_mod_cast hN2
  have hid0 : 0 ≤ (i : ℝ) * d := mul_nonneg (by positivity) hd0
  have e : (i : ℝ) * ((a : ℝ) / q + d) = z + ((ρ : ℝ) / q + i * d) := by
    have h : (q : ℝ) * z + ρ = i * a := by exact_mod_cast hdiv
    field_simp
    linear_combination (-1 : ℝ) * h
  have hup : (ρ : ℝ) / q + i * d ≤ 1 - 1 / N := by
    have key : (i : ℝ) * d ≤ 1 - 1 / N - ρ / q := by
      have hrhs : 1 - 1 / (N : ℝ) - ρ / q = (((q : ℝ) - ρ) * N - q) / (q * N) := by
        field_simp; ring
      rw [hrhs]
      have hid : (i : ℝ) * d ≤ i * (2 * (((N : ℝ) - q) / (q * N * m))) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      refine le_trans hid ?_
      by_cases hs : ρ + 2 ≤ q
      · have hsr : (ρ : ℝ) + 2 ≤ q := by exact_mod_cast hs
        have h1 : (i : ℝ) * (2 * (((N : ℝ) - q) / (q * N * m)))
            ≤ m * (2 * (((N : ℝ) - q) / (q * N * m))) := by
          refine mul_le_mul_of_nonneg_right himr ?_
          exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
        have h2 : (m : ℝ) * (2 * (((N : ℝ) - q) / (q * N * m)))
            = (2 * ((N : ℝ) - q)) / (q * N) := by field_simp
        refine le_trans h1 ?_
        rw [h2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : 2 * (N : ℝ) ≤ ((q : ℝ) - ρ) * N :=
          mul_le_mul_of_nonneg_right (by linarith) hNr.le
        linarith
      · have hs1 : ρ + 1 = q := by omega
        have hdvd : q ∣ i * a + 1 := by
          refine ⟨z + 1, ?_⟩
          rw [Nat.mul_add, mul_one]; omega
        have h2i := ha.2 i (Finset.mem_Icc.2 ⟨hi1, him⟩) hdvd
        have h2ir : 2 * (i : ℝ) ≤ m := by exact_mod_cast h2i
        have hsr : (q : ℝ) - ρ = 1 := by
          have : (ρ : ℝ) + 1 = q := by exact_mod_cast hs1
          linarith
        have h3 : (i : ℝ) * (2 * (((N : ℝ) - q) / (q * N * m)))
            = (2 * i / m) * (((N : ℝ) - q) / (q * N)) := by field_simp
        have h4 : 2 * (i : ℝ) / m ≤ 1 := by rw [div_le_one hmr]; exact h2ir
        rw [h3, hsr, one_mul]
        refine le_trans (mul_le_mul_of_nonneg_right h4 ?_) (by rw [one_mul])
        exact div_nonneg (by linarith) (by positivity)
    linarith
  have hlo : 1 / (N : ℝ) ≤ (ρ : ℝ) / q + i * d := by
    have h1 : 1 / (N : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqr hqNr
    have h2 : 1 / (q : ℝ) ≤ ρ / q :=
      div_le_div_of_nonneg_right (by exact_mod_cast hρ0) hqr.le
    linarith
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [e, Int.cast_natCast]; linarith
  · rw [e, Int.cast_natCast]; linarith

/-- `[1,q)`-units above `q/2` are at most half of all units (via `i ↦ q - i`). -/
theorem two_mul_upper_le (q : ℕ) (hq : 3 ≤ q) :
    2 * ((range q).filter (fun i => q.Coprime i ∧ q < 2 * i)).card ≤ q.totient := by
  set U := (range q).filter (fun i => q.Coprime i ∧ q < 2 * i) with hU
  set L := (range q).filter (fun i => q.Coprime i ∧ 2 * i < q) with hL
  have h1 : U.card ≤ L.card := by
    refine Finset.card_le_card_of_injOn (fun i => q - i) ?_ ?_
    · intro i hi
      simp only [hU, coe_filter, mem_range, Set.mem_setOf_eq] at hi
      simp only [hL, coe_filter, mem_range, Set.mem_setOf_eq]
      have hi0 : 0 < i := by omega
      exact ⟨by omega, (Nat.coprime_self_sub_right hi.1.le).2 hi.2.1, by omega⟩
    · intro i hi j hj hij
      simp only [hU, coe_filter, mem_range, Set.mem_setOf_eq] at hi hj
      have : q - i = q - j := hij
      omega
  have h2 : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [hU, mem_filter] at hi
    simp only [hL, mem_filter] at hi'
    omega
  have h3 : U ∪ L ⊆ (range q).filter q.Coprime := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · simp only [hU, mem_filter] at h; exact mem_filter.2 ⟨h.1, h.2.1⟩
    · simp only [hL, mem_filter] at h; exact mem_filter.2 ⟨h.1, h.2.1⟩
  have h4 := card_le_card h3
  rw [card_union_of_disjoint h2] at h4
  calc 2 * U.card ≤ U.card + L.card := by omega
    _ ≤ ((range q).filter q.Coprime).card := h4
    _ = q.totient := (Nat.totient_eq_card_coprime q).symm

/-- **Count of safe units**: `φ(q) ≤ 2 |A_q| + k` for `m < q ≤ m + k`. -/
theorem totient_le_safe {m k q : ℕ} (hm : 2 ≤ m) (hmq : m < q) (hqk : q ≤ m + k) :
    q.totient ≤ 2 * (SafeSet m q).card + k := by
  have hq3 : 3 ≤ q := by omega
  set Bad := (range q).filter (fun a => q.Coprime a ∧ ¬ Safe m q a) with hBad
  set B := (range q).filter (fun i => q.Coprime i ∧ i ≤ m ∧ m < 2 * i) with hB
  -- split units into safe and bad
  have hsplit : q.totient = (SafeSet m q).card + Bad.card := by
    rw [Nat.totient_eq_card_coprime]
    have := card_filter_add_card_filter_not (s := (range q).filter q.Coprime) (Safe m q)
    rw [filter_filter, filter_filter] at this
    rw [← this]
    congr 1
    unfold SafeSet
    congr 1
    refine filter_congr (fun a _ => ?_)
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  -- bad `a` inject into `B`
  have hex : ∀ a ∈ Bad, ∃ i, (1 ≤ i ∧ i ≤ m) ∧ q ∣ i * a + 1 ∧ m < 2 * i := by
    intro a ha
    simp only [hBad, mem_filter] at ha
    have h := ha.2.2
    unfold Safe at h
    simp only [not_and] at h
    have h' := h ha.2.1
    push Not at h'
    obtain ⟨i, hi, hd, h2⟩ := h'
    exact ⟨i, mem_Icc.1 hi, hd, h2⟩
  choose! f hf using hex
  have hBB : Bad.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      have ha' : a ∈ Bad := ha
      obtain ⟨⟨_, h2⟩, h3, h4⟩ := hf a ha'
      simp only [hB, coe_filter, mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, ?_, h2, h4⟩
      have hg1 : Nat.gcd q (f a) ∣ f a * a := (Nat.gcd_dvd_right _ _).mul_right a
      have hg2 : Nat.gcd q (f a) ∣ f a * a + 1 := (Nat.gcd_dvd_left _ _).trans h3
      exact Nat.dvd_one.1 ((Nat.dvd_add_right hg1).1 hg2)
    · intro a ha b hb hab
      have ha' : a ∈ Bad := ha
      have hb' : b ∈ Bad := hb
      have h3 := (hf a ha').2.1
      have h3' := (hf b hb').2.1
      rw [← hab] at h3'
      have haq : a < q := by
        have := ha'; simp only [hBad, mem_filter, mem_range] at this; exact this.1
      have hbq : b < q := by
        have := hb'; simp only [hBad, mem_filter, mem_range] at this; exact this.1
      have hcop : q.Coprime (f a) := by
        have hg1 : Nat.gcd q (f a) ∣ f a * a := (Nat.gcd_dvd_right _ _).mul_right a
        have hg2 : Nat.gcd q (f a) ∣ f a * a + 1 := (Nat.gcd_dvd_left _ _).trans h3
        exact Nat.dvd_one.1 ((Nat.dvd_add_right hg1).1 hg2)
      have hmod : f a * a + 1 ≡ f a * b + 1 [MOD q] :=
        (Nat.modEq_zero_iff_dvd.2 h3).trans (Nat.modEq_zero_iff_dvd.2 h3').symm
      have h5 : f a * a ≡ f a * b [MOD q] := Nat.ModEq.add_right_cancel' 1 hmod
      have h6 : a ≡ b [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop h5
      exact Nat.ModEq.eq_of_lt_of_lt h6 haq hbq
  -- count `B`
  set Lo := (Finset.Ico (m / 2 + 1) ((q + 1) / 2)) with hLo
  set U := (range q).filter (fun i => q.Coprime i ∧ q < 2 * i) with hU
  have hBsub : B ⊆ Lo ∪ U := by
    intro i hi
    simp only [hB, mem_filter, mem_range] at hi
    obtain ⟨hiq, hc, him, h2i⟩ := hi
    have hne : 2 * i ≠ q := by
      intro h
      have hdq : i ∣ q := ⟨2, by omega⟩
      have : i = 1 := Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd hdq dvd_rfl)
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_union_left _ (by rw [hLo, mem_Ico]; omega)
    · exact mem_union_right _ (by rw [hU, mem_filter, mem_range]; exact ⟨hiq, hc, h⟩)
  have hLoc : 2 * Lo.card ≤ k := by rw [hLo, Nat.card_Ico]; omega
  have hUc : 2 * U.card ≤ q.totient := two_mul_upper_le q hq3
  have hBc := le_trans (card_le_card hBsub) (card_union_le _ _)
  omega

/-- **Lemma 2** (hit count): if `q ∤ w` and `H` consists of residues `a < q` coprime to `q`
for which `w a / q` is within `X` of an integer, then `|H| ≤ 2 q X`. -/
theorem lemma2 {q w : ℕ} (hq : 0 < q) (hqw : ¬ q ∣ w) {X : ℝ} (hX : 0 ≤ X) (H : Finset ℕ)
    (hH : H ⊆ range q) (hcop : ∀ a ∈ H, q.Coprime a)
    (hit : ∀ a ∈ H, ∃ z : ℤ, |(w : ℝ) * a / q - z| < X) :
    (H.card : ℝ) ≤ 2 * q * X := by
  rcases H.eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  set g := Nat.gcd w q with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  set p := q / g with hp
  have hgp : g * p = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right w q)
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, mul_zero] at hgp; omega
    · exact h
  set w' := w / g with hw'
  have hgw : g * w' = w := Nat.mul_div_cancel' (Nat.gcd_dvd_left w q)
  have hcw : Nat.Coprime p w' :=
    (Nat.coprime_div_gcd_div_gcd (m := w) (n := q) hg0).symm
  set Y : ℝ := p * X with hY
  have hY0 : 0 ≤ Y := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hgpr : (g : ℝ) * p = q := by exact_mod_cast hgp
  have hex : ∀ a ∈ H, ∃ c : ℤ, c ≠ 0 ∧ |(c : ℝ)| < Y ∧
      (p : ℤ) ∣ (w' : ℤ) * a - c := by
    intro a ha
    obtain ⟨z, hz⟩ := hit a ha
    set c : ℤ := (w' : ℤ) * a - z * p with hc
    refine ⟨c, ?_, ?_, ?_⟩
    · intro h0
      have h1 : (p : ℤ) ∣ (w' : ℤ) * a := ⟨z, by rw [hc] at h0; linarith⟩
      have h2 : p ∣ w' * a := by exact_mod_cast h1
      have h3 : p ∣ a := Nat.Coprime.dvd_of_dvd_mul_left hcw h2
      have hpq : p ∣ q := ⟨g, by rw [mul_comm]; exact hgp.symm⟩
      have hp1 : p = 1 := Nat.dvd_one.1 (hcop a ha ▸ Nat.dvd_gcd hpq h3)
      apply hqw
      have : g = q := by rw [hp1, mul_one] at hgp; exact hgp
      rw [← this]; exact Nat.gcd_dvd_left w q
    · have e : (c : ℝ) = p * ((w : ℝ) * a / q - z) := by
        have hwr : (w : ℝ) = g * w' := by exact_mod_cast hgw.symm
        have hp0r : (0 : ℝ) < p := by exact_mod_cast hp0
        rw [hc, hwr, ← hgpr]
        push_cast
        field_simp
      rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), hY]
      exact mul_lt_mul_of_pos_left hz (by exact_mod_cast hp0)
    · exact ⟨z, by rw [hc]; ring⟩
  choose! c hc using hex
  set M : ℤ := ⌈Y⌉ - 1 with hM
  have hMlt : (M : ℝ) < Y := by
    have := Int.ceil_lt_add_one Y
    rw [hM]; push_cast; linarith
  set T : Finset ℤ := (Finset.Icc (-M) M).erase 0 with hT
  have hmem : ∀ a ∈ H, c a ∈ T := by
    intro a ha
    obtain ⟨c0, c1, _⟩ := hc a ha
    have h2 : |c a| < ⌈Y⌉ := by
      rw [Int.lt_ceil]; push_cast; exact c1
    have h3 := abs_lt.1 h2
    rw [hT, mem_erase, mem_Icc]
    exact ⟨c0, by omega, by omega⟩
  have hfib : ∀ b ∈ H.image c, (H.filter (fun a => c a = b)).card ≤ g := by
    intro b _
    have : (H.filter (fun a => c a = b)).card ≤ (range g).card := by
      refine Finset.card_le_card_of_injOn (fun a => a / p) ?_ ?_
      · intro a ha
        simp only [coe_filter, Set.mem_setOf_eq] at ha
        rw [coe_range, Set.mem_Iio]
        have haq := mem_range.1 (hH ha.1)
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hgp]; exact haq)
      · intro a ha a' ha' h
        simp only [coe_filter, Set.mem_setOf_eq] at ha ha'
        have d1 := (hc a ha.1).2.2
        have d2 := (hc a' ha'.1).2.2
        rw [ha.2] at d1
        rw [ha'.2] at d2
        have d3 : (p : ℤ) ∣ (w' : ℤ) * ((a : ℤ) - a') := by
          have := dvd_sub d1 d2
          have e : (w' : ℤ) * a - b - ((w' : ℤ) * a' - b) = (w' : ℤ) * ((a : ℤ) - a') := by
            ring
          rwa [e] at this
        have d4 : (p : ℤ) ∣ (a : ℤ) - a' :=
          Int.dvd_of_dvd_mul_right_of_gcd_one d3 (by simpa [Int.gcd_natCast_natCast] using hcw)
        have d5 : a' ≡ a [MOD p] := Nat.modEq_iff_dvd.2 d4
        have h' : a / p = a' / p := h
        have e1 := Nat.div_add_mod a p
        have e2 := Nat.div_add_mod a' p
        have e3 : a' % p = a % p := d5
        rw [h'] at e1
        omega
    rwa [card_range] at this
  have hcard : H.card ≤ g * T.card := by
    refine le_trans (card_le_mul_card_image H g hfib) (Nat.mul_le_mul_left _ ?_)
    refine card_le_card (fun b hb => ?_)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    exact hmem a ha
  have hTc : (T.card : ℝ) ≤ 2 * Y := by
    obtain ⟨a, ha⟩ := hne
    have h0M : 0 ≤ M := by
      have := hmem a ha
      rw [hT, mem_erase, mem_Icc] at this
      omega
    have h0 : (0 : ℤ) ∈ Finset.Icc (-M) M := mem_Icc.2 ⟨by omega, h0M⟩
    have h1 : (T.card : ℤ) = 2 * M := by
      rw [hT, card_erase_of_mem h0, Int.card_Icc]
      omega
    have h2 : (T.card : ℝ) = 2 * M := by exact_mod_cast h1
    rw [h2]; linarith
  have h1 : (H.card : ℝ) ≤ g * T.card := by exact_mod_cast hcard
  refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hTc hgr.le) (le_of_eq ?_))
  rw [hY, ← hgpr]; ring

/-- Auxiliary for Lemma 4: if `q w`-data satisfy `w (N-q) < q m` with `w` a common multiple
of `q` and `q' > m`, then `N - q < gcd q q'`. -/
theorem lt_gcd_of_common {m N q q' w : ℕ} (hmq : m < q') (hq : 0 < q) (hw : 0 < w)
    (h1 : q ∣ w) (h2 : q' ∣ w) (h : w * (N - q) < q * m) : N - q < Nat.gcd q q' := by
  have hl : Nat.lcm q q' ∣ w := Nat.lcm_dvd h1 h2
  have hle : Nat.lcm q q' ≤ w := Nat.le_of_dvd hw hl
  have hgl := Nat.gcd_mul_lcm q q'
  set g := Nat.gcd q q' with hg
  have h3 : q * q' ≤ g * w := by rw [← hgl]; exact Nat.mul_le_mul_left _ hle
  have h4 : q * (q' * (N - q)) < q * (g * m) := by
    calc q * (q' * (N - q)) = (q * q') * (N - q) := by ring
      _ ≤ (g * w) * (N - q) := Nat.mul_le_mul_right _ h3
      _ = g * (w * (N - q)) := by ring
      _ < g * (q * m) :=
          Nat.mul_lt_mul_of_pos_left h (Nat.gcd_pos_of_pos_left _ hq)
      _ = q * (g * m) := by ring
  have h5 : q' * (N - q) < g * m := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
  by_contra hc
  have h6 : g * m ≤ (N - q) * q' := Nat.mul_le_mul (not_lt.1 hc) hmq.le
  rw [mul_comm (N - q)] at h6
  omega

/-- **Lemma 4(a)**: a speed cannot be a small multiple of two different moduli. -/
theorem lemma4a {m N q q' w : ℕ} (hmq : m < q) (hmq' : m < q') (hqN : q < N) (hqN' : q' < N)
    (hne : q ≠ q') (hw : 0 < w) (h1 : q ∣ w) (h2 : q' ∣ w)
    (hs : w * (N - q) < q * m) (hs' : w * (N - q') < q' * m) : False := by
  have a1 := lt_gcd_of_common hmq' (by omega) hw h1 h2 hs
  have a2 := lt_gcd_of_common hmq (by omega) hw h2 h1 hs'
  rw [Nat.gcd_comm] at a2
  rcases lt_or_gt_of_ne hne with h | h
  · have d : Nat.gcd q q' ∣ q' - q := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have := Nat.le_of_dvd (by omega) d
    omega
  · have d : Nat.gcd q q' ∣ q - q' := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have := Nat.le_of_dvd (by omega) d
    omega

/-- **Lemma 4(b)**: a small multiple of `q` is not divisible by `N`. -/
theorem lemma4b {m N q w : ℕ} (hmN : m < N) (hq : 0 < q) (hqN : q < N)
    (hw : 0 < w) (h1 : q ∣ w) (h2 : N ∣ w) (hs : w * (N - q) < q * m) : False := by
  have hl : Nat.lcm q N ∣ w := Nat.lcm_dvd h1 h2
  have hle : Nat.lcm q N ≤ w := Nat.le_of_dvd hw hl
  have hgl := Nat.gcd_mul_lcm q N
  set g := Nat.gcd q N with hg
  have hgd : g ∣ N - q := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgle : g ≤ N - q := Nat.le_of_dvd (by omega) hgd
  have h3 : q * N ≤ (N - q) * w := by rw [← hgl]; exact Nat.mul_le_mul hgle hle
  have h4 : q * N < q * m := lt_of_le_of_lt h3 (by rw [mul_comm]; exact hs)
  have : N < m := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
  omega

end LRSpectrumFull.ThmK
