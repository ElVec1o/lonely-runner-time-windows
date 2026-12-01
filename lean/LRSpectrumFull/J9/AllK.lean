/- **J(k) is false for every `k ≥ 9`, at infinitely many `m`.** -/
import LRSpectrumFull.J9.Pad
import LRSpectrumFull.J9.Fail
import LRSpectrumFull.J45.Main4
import LRSpectrumFull.ThmK.K1b

namespace LRSpectrumFull.J9

/-- The J(k) conclusion for one `m` and one family of `k` speeds. -/
def JAt (k m : ℕ) (w : Fin k → ℕ) : Prop :=
  ∃ t : ℝ, 1 / ((m : ℝ) + k + 1) ≤ t ∧ t ≤ ((m : ℝ) + k) / ((m : ℝ) * ((m : ℝ) + k + 1)) ∧
    ∀ i, 1 / ((m : ℝ) + k + 1) ≤ nearestIntDist ((w i : ℝ) * t)

/-- **J(k)**. -/
def JStatement (k : ℕ) : Prop :=
  ∀ m : ℕ, k ≤ m → ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w

/-! ### Agreement with the statements used elsewhere -/

theorem JStatement_nine_iff : JStatement 9 ↔ J9Statement := by
  have e1 : ∀ m : ℝ, m + 9 + 1 = m + 10 := fun m => by ring
  unfold JStatement JAt J9Statement
  simp only [Nat.cast_ofNat, e1]

theorem JStatement_three_iff : JStatement 3 ↔ J3.J3Statement := by
  have e1 : ∀ m : ℝ, m + 3 + 1 = m + 4 := fun m => by ring
  unfold JStatement JAt J3.J3Statement
  simp only [Nat.cast_ofNat, e1]
  constructor
  · intro h m hm a b c ha hb hc
    obtain ⟨t, t1, t2, g⟩ := h m hm ![a, b, c] (by
      intro i; fin_cases i <;> assumption)
    exact ⟨t, t1, t2, g 0, g 1, g 2⟩
  · intro h m hm w hw
    obtain ⟨t, t1, t2, ga, gb, gc⟩ := h m hm (w 0) (w 1) (w 2) (hw 0) (hw 1) (hw 2)
    refine ⟨t, t1, t2, fun i => ?_⟩
    fin_cases i <;> assumption

theorem JStatement_four_iff : JStatement 4 ↔ J45.J4Statement := by
  have e1 : ∀ m : ℝ, m + 4 + 1 = m + 5 := fun m => by ring
  unfold JStatement JAt J45.J4Statement J45.J4At
  simp only [Nat.cast_ofNat, e1]
  constructor
  · intro h m hm a b c d ha hb hc hd
    obtain ⟨t, t1, t2, g⟩ := h m hm ![a, b, c, d] (by
      intro i; fin_cases i <;> assumption)
    exact ⟨t, t1, t2, g 0, g 1, g 2, g 3⟩
  · intro h m hm w hw
    obtain ⟨t, t1, t2, ga, gb, gc, gd⟩ :=
      h m hm (w 0) (w 1) (w 2) (w 3) (hw 0) (hw 1) (hw 2) (hw 3)
    refine ⟨t, t1, t2, fun i => ?_⟩
    fin_cases i <;> assumption

/-! ### From a window cover to the failure of J(k) -/

theorem not_JAt_of_cover {k m : ℕ} {w : Fin k → ℕ} {W : Finset ℕ}
    (hW : ∀ x ∈ W, ∃ i, w i = x) (hc : Covers (m + k + 1) m W) : ¬ JAt k m w := by
  rintro ⟨t, hlo, hhi, h⟩
  have e : ((m + k + 1 : ℕ) : ℝ) = (m : ℝ) + k + 1 := by push_cast; ring
  have e' : (((m : ℝ) + k + 1) - 1) = (m : ℝ) + k := by ring
  obtain ⟨x, hx, hlt⟩ := hc t (by rw [e]; exact hlo) (by rw [e, e']; exact hhi)
  obtain ⟨i, rfl⟩ := hW x hx
  rw [e] at hlt
  exact absurd (h i) (not_le.2 hlt)

/-- A covering set of `k` speeds above `m` gives an injective failing tuple for J(k). -/
theorem tuple_of_cover {k m : ℕ} {W : Finset ℕ} (hcard : W.card = k) (hgt : ∀ x ∈ W, m < x)
    (hc : Covers (m + k + 1) m W) :
    ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, m < w i) ∧ ¬ JAt k m w := by
  refine ⟨W.orderEmbOfFin hcard, (W.orderEmbOfFin hcard).injective,
    fun i => hgt _ (W.orderEmbOfFin_mem hcard i), not_JAt_of_cover (fun x hx => ?_) hc⟩
  have hx' : x ∈ Set.range (W.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact hx'

/-! ### All `k ≥ 9` -/

/-- **Corollary, cover form**: for `k ≥ 9` and `2k+2 ≤ N = 315 s + 64`, there are `k`
distinct speeds above `m = N - k - 1` covering the window. -/
theorem cover_allk (s : ℕ) : ∀ k : ℕ, 9 ≤ k → 2 * k + 2 ≤ 315 * s + 64 →
    ∃ W : Finset ℕ, W.card = k ∧ (∀ w ∈ W, 315 * s + 64 - k - 1 < w) ∧
      Covers (315 * s + 64) (315 * s + 64 - k - 1) W := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have e : 315 * s + 64 - 9 - 1 = 315 * s + 54 := by omega
    rw [e]
    exact ⟨Wfam s, Wfam_card s, Wfam_gt s, cover_fam s⟩
  | succ j hj ih =>
    intro hN
    obtain ⟨W, hcard, hgt, hc⟩ := ih (by omega)
    have eN : (315 * s + 64 - j - 1) + j + 1 = 315 * s + 64 := by omega
    have eN' : (315 * s + 64 - j - 1 - 1) + (j + 1) + 1 = 315 * s + 64 := by omega
    have em : 315 * s + 64 - (j + 1) - 1 = 315 * s + 64 - j - 1 - 1 := by omega
    have p := cover_pad (m := 315 * s + 64 - j - 1) (k := j) (by omega) hcard hgt
      (by rw [eN]; exact hc)
    rw [eN'] at p
    rw [em]
    exact ⟨_, p.1, p.2.1, p.2.2⟩

/-- **J(k) fails at `m = N - k - 1`**, `N = 315 s + 64 ≥ 2k+2`, `k ≥ 9`, with distinct
speeds above `m`. -/
theorem J_fails_at (k s : ℕ) (hk : 9 ≤ k) (hs : 2 * k + 2 ≤ 315 * s + 64) :
    k ≤ 315 * s + 64 - k - 1 ∧
    ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, 315 * s + 64 - k - 1 < w i) ∧
      ¬ JAt k (315 * s + 64 - k - 1) w := by
  refine ⟨by omega, ?_⟩
  obtain ⟨W, hcard, hgt, hc⟩ := cover_allk s k hk hs
  have eN : (315 * s + 64 - k - 1) + k + 1 = 315 * s + 64 := by omega
  exact tuple_of_cover hcard hgt (by rw [eN]; exact hc)

/-- **For every `k ≥ 9`, J(k) fails for infinitely many `m`.** -/
theorem J_fails_infinitely_often (k : ℕ) (hk : 9 ≤ k) :
    ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ k ≤ m ∧
      ∃ w : Fin k → ℕ, Function.Injective w ∧ (∀ i, m < w i) ∧ ¬ JAt k m w := by
  intro M
  have h := J_fails_at k (M + k) hk (by omega)
  exact ⟨315 * (M + k) + 64 - k - 1, by omega, h.1, h.2⟩

/-- **J(k) is false for every `k ≥ 9`.** -/
theorem not_JStatement (k : ℕ) (hk : 9 ≤ k) : ¬ JStatement k := by
  intro h
  obtain ⟨m, _, hkm, w, _, hgt, hw⟩ := J_fails_infinitely_often k hk 0
  exact hw (h m hkm w (fun i => lt_of_le_of_lt (Nat.zero_le _) (hgt i)))

/-! ### The instance `m = 54` -/

/-- The speeds of the instance `m = 54`. -/
def W54 : Finset ℕ := {56, 57, 58, 59, 61, 63, 384, 496, 660}

theorem W54_eq : W54 = Wfam 0 := by decide

theorem W54_card : W54.card = 9 := by decide

theorem W54_gt : ∀ w ∈ W54, 54 < w := by decide

theorem cover54 : Covers 64 54 W54 := by
  rw [W54_eq]; exact cover_fam 0

/-- **J(9) fails at `m = 54`.** -/
theorem J9_fails_54 :
    ∃ w : Fin 9 → ℕ, Function.Injective w ∧ (∀ i, 54 < w i) ∧ ¬ JAt 9 54 w :=
  tuple_of_cover W54_card W54_gt cover54

/-- The same with the speeds written out. -/
theorem J9_fails_54_explicit :
    ¬ JAt 9 54 ![56, 57, 58, 59, 61, 63, 384, 496, 660] := by
  refine not_JAt_of_cover (W := W54) (fun x hx => ?_) cover54
  revert x
  decide

theorem not_J9_from_54 : ¬ J9Statement := by
  rw [← JStatement_nine_iff]
  intro h
  exact J9_fails_54_explicit (h 54 (by norm_num) _ (by decide))

/-! ### LRC itself on the family, `m ≥ 2 (9k-2)²` (Theorem K, K1b) -/

/-- LRC holds for `[1,m] ∪ W` for any `W` of at most `k` positive speeds when `m` is the
family value `N - k - 1` and `m ≥ 2(9k-2)²`. -/
theorem lrc_family (k s : ℕ) (h1 : 1 ≤ 315 * s + 64 - k - 1)
    (hm : 2 * (9 * k - 2) ^ 2 ≤ 315 * s + 64 - k - 1) (W : Finset ℕ)
    (hW : W.card ≤ k) (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 (315 * s + 64 - k - 1) ∪ W,
      1 / (((Finset.Icc 1 (315 * s + 64 - k - 1) ∪ W).card : ℝ) + 1)
        ≤ nearestIntDist (x * t) :=
  ThmK.K1b_lrc_union h1 hm W hW hpos

/-- **LRC for the nine-speed family, `s ≥ 40`** (`m = 315 s + 54`). -/
theorem lrc_Wfam (s : ℕ) (hs : 40 ≤ s) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 (315 * s + 54) ∪ Wfam s,
      1 / (((Finset.Icc 1 (315 * s + 54) ∪ Wfam s).card : ℝ) + 1)
        ≤ nearestIntDist (x * t) :=
  ThmK.K1b_lrc_union (m := 315 * s + 54) (k := 9) (by omega)
    (by norm_num; omega) (Wfam s) (Wfam_card s).le
    (fun w hw => lt_of_le_of_lt (Nat.zero_le _) (Wfam_gt s w hw))

end LRSpectrumFull.J9
