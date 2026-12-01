/- **K1b**: thresholds for the sharpened Theorem K.  (1) elementary: `m ≥ 2 (9k-2)²`.
(2) exact for `k = 1, 2, 3`: `m ≥ 18, 60, 90` (kernel check up to the elementary bound). -/
import LRSpectrumFull.ThmK.Main2
import LRSpectrumFull.ThmK.K1

namespace LRSpectrumFull.ThmK

open Finset

/-- For `m ≥ 2 (9k-2)²` the totient hypothesis of Theorem K2 holds. -/
theorem totient_large2 {m k q : ℕ} (hm : 2 * (9 * k - 2) ^ 2 ≤ m) (hq : m < q) :
    9 * k ≤ q.totient + 1 := by
  by_contra h
  have h1 : q.totient ≤ 9 * k - 2 := by omega
  have h2 := le_two_mul_totient_sq q
  have h3 : q.totient ^ 2 ≤ (9 * k - 2) ^ 2 := Nat.pow_le_pow_left h1 2
  omega

/-- **K1b**, ML form. -/
theorem K1b_ML {m k : ℕ} (hm1 : 1 ≤ m) (hm : 2 * (9 * k - 2) ^ 2 ≤ m) (a : Fin k → ℕ)
    (ha : ∀ j, 0 < a j) : 1 / ((m : ℝ) + k + 1) ≤ ML (speeds m k a) :=
  ML_speeds2 hm1 (fun _ h _ => totient_large2 hm h) a ha

/-- **K1b**, `[1,m] ∪ W` form with level `1/(|[1,m] ∪ W| + 1)`. -/
theorem K1b_lrc_union {m k : ℕ} (hm1 : 1 ≤ m) (hm : 2 * (9 * k - 2) ^ 2 ≤ m) (W : Finset ℕ)
    (hW : W.card ≤ k) (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  lrc_union2 hm1 (fun _ h _ => totient_large2 hm h) W hW hpos

/-! ### Exact thresholds for `k ≤ 3` -/

/-- Lower bound for `φ(q)`: units among the residues below `min q 200`. -/
def cnt (q : ℕ) : ℕ := (List.range (min q 200)).countP (fun a => Nat.gcd q a == 1)

theorem cnt_le_totient (q : ℕ) : cnt q ≤ q.totient := by
  rw [Nat.totient_eq_card_coprime, cnt, List.countP_eq_length_filter]
  have hnd : ((List.range (min q 200)).filter (fun a => Nat.gcd q a == 1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine card_le_card (fun a ha => ?_)
  rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
  rw [mem_filter, Finset.mem_range]
  exact ⟨lt_of_lt_of_le ha.1 (min_le_left _ _), by simpa [Nat.Coprime] using ha.2⟩

/-- `t ≤ cnt q` for all `q ∈ [lo, lo+len)`. -/
def chk (t lo len : ℕ) : Bool := (List.range' lo len).all (fun q => decide (t ≤ cnt q))

theorem of_chk {t lo len q : ℕ} (h : chk t lo len = true) (h1 : lo ≤ q) (h2 : q < lo + len) :
    t ≤ q.totient := by
  have := List.all_eq_true.1 h q (List.mem_range'_1.2 ⟨h1, h2⟩)
  exact le_trans (of_decide_eq_true this) (cnt_le_totient q)

theorem chk1 : chk 8 19 80 = true := by decide +kernel
theorem chk2 : chk 17 61 460 = true := by decide +kernel
theorem chk3a : chk 26 91 200 = true := by decide +kernel
theorem chk3b : chk 26 291 200 = true := by decide +kernel
theorem chk3c : chk 26 491 200 = true := by decide +kernel
theorem chk3d : chk 26 691 200 = true := by decide +kernel
theorem chk3e : chk 26 891 200 = true := by decide +kernel
theorem chk3f : chk 26 1091 160 = true := by decide +kernel

theorem phi1 {q : ℕ} (h : 18 < q) : 8 ≤ q.totient := by
  by_cases hq : q < 99
  · exact of_chk chk1 (by omega) (by omega)
  · have := totient_large2 (m := 98) (k := 1) (q := q) (by norm_num) (by omega)
    omega

theorem phi2 {q : ℕ} (h : 60 < q) : 17 ≤ q.totient := by
  by_cases hq : q < 521
  · exact of_chk chk2 (by omega) (by omega)
  · have := totient_large2 (m := 512) (k := 2) (q := q) (by norm_num) (by omega)
    omega

theorem phi3 {q : ℕ} (h : 90 < q) : 26 ≤ q.totient := by
  by_cases h1 : q < 291
  · exact of_chk chk3a (by omega) (by omega)
  by_cases h2 : q < 491
  · exact of_chk chk3b (by omega) (by omega)
  by_cases h3 : q < 691
  · exact of_chk chk3c (by omega) (by omega)
  by_cases h4 : q < 891
  · exact of_chk chk3d (by omega) (by omega)
  by_cases h5 : q < 1091
  · exact of_chk chk3e (by omega) (by omega)
  by_cases h6 : q < 1251
  · exact of_chk chk3f (by omega) (by omega)
  · have := totient_large2 (m := 1250) (k := 3) (q := q) (by norm_num) (by omega)
    omega

/-- `[1,m]` plus one speed, every `m ≥ 18`. -/
theorem one_extra {m : ℕ} (hm : 18 ≤ m) (W : Finset ℕ) (hW : W.card ≤ 1)
    (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  lrc_union2 (k := 1) (by omega) (fun q h _ => by
    have := phi1 (q := q) (by omega); omega) W hW hpos

/-- `[1,m]` plus two speeds, every `m ≥ 60`. -/
theorem two_extra {m : ℕ} (hm : 60 ≤ m) (W : Finset ℕ) (hW : W.card ≤ 2)
    (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  lrc_union2 (k := 2) (by omega) (fun q h _ => by
    have := phi2 (q := q) (by omega); omega) W hW hpos

/-- `[1,m]` plus three speeds, every `m ≥ 90`. -/
theorem three_extra {m : ℕ} (hm : 90 ≤ m) (W : Finset ℕ) (hW : W.card ≤ 3)
    (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  lrc_union2 (k := 3) (by omega) (fun q h _ => by
    have := phi3 (q := q) (by omega); omega) W hW hpos

end LRSpectrumFull.ThmK
