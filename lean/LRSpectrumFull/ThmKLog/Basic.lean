/- **Explicit `k log k` form of Theorem K**: LRC for `[1,m] ∪ W` whenever
`9 * |W| * (log₂ m + 2) ≤ m`, where `log₂ m = Nat.log 2 m` (the floor).
Input: `ThmK.lrc_union2`, plus `n ≤ φ(n) (ω(n)+1)` and `2 ^ ω(n) ≤ n`. -/
import LRSpectrumFull.ThmK.Main2

namespace LRSpectrumFull.ThmKLog

open Finset

/-- For distinct integers `≥ 2`: `∏ p ≤ (#s + 1) ∏ (p - 1)`. -/
theorem prod_le_card_succ_mul (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) → ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro h2
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have h2a : 2 ≤ a := h2 a (Finset.mem_insert_self _ _)
    have h2s : ∀ p ∈ s, 2 ≤ p := fun p hp => h2 p (Finset.mem_insert_of_mem hp)
    have hsub : s ⊆ Finset.Ico 2 a := fun p hp =>
      Finset.mem_Ico.2 ⟨h2s p hp, hlt p hp⟩
    have hc : s.card + 2 ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have key : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
      obtain ⟨d, hd⟩ : ∃ d, a = s.card + 2 + d := ⟨a - (s.card + 2), by omega⟩
      have e : a - 1 = s.card + 1 + d := by omega
      rw [e, hd]; nlinarith
    calc a * ∏ p ∈ s, p ≤ a * ((s.card + 1) * ∏ p ∈ s, (p - 1)) :=
          Nat.mul_le_mul_left _ (ih h2s)
      _ = (a * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
      _ ≤ ((s.card + 1 + 1) * (a - 1)) * ∏ p ∈ s, (p - 1) := Nat.mul_le_mul_right _ key
      _ = (s.card + 1 + 1) * ((a - 1) * ∏ p ∈ s, (p - 1)) := by ring

/-- `n ≤ φ(n) (ω(n) + 1)`. -/
theorem le_totient_mul_omega (n : ℕ) : n ≤ n.totient * (n.primeFactors.card + 1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hp := prod_le_card_succ_mul n.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc n * ∏ p ∈ n.primeFactors, (p - 1)
      = n.totient * ∏ p ∈ n.primeFactors, p := h.symm
    _ ≤ n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hp
    _ = n.totient * (n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1) := by ring

/-- `2 ^ ω(n) ≤ n` for `n ≠ 0`. -/
theorem two_pow_omega_le {n : ℕ} (hn : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n :=
  le_trans
    (Finset.pow_card_le_prod n.primeFactors (fun p => p) 2
      (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

/-- The totient hypothesis of Theorem K2 under `9 k (log₂ m + 2) ≤ m`. -/
theorem totient_hyp {m k : ℕ} (h : 9 * k * (Nat.log 2 m + 2) ≤ m) :
    ∀ q, m < q → q ≤ m + k → 9 * k ≤ q.totient + 1 := by
  intro q h1 h2
  have hkm : k ≤ m := by
    refine le_trans ?_ h
    calc k ≤ 9 * k := by omega
      _ ≤ 9 * k * (Nat.log 2 m + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hm : m ≠ 0 := by omega
  have hq : q ≠ 0 := by omega
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have hω : q.primeFactors.card ≤ Nat.log 2 m + 1 := by
    by_contra hc
    have a : 2 ^ (Nat.log 2 m + 2) ≤ 2 ^ q.primeFactors.card :=
      Nat.pow_le_pow_right two_pos (by omega)
    have b := le_trans a (two_pow_omega_le hq)
    rw [pow_succ] at b
    omega
  have c : q ≤ q.totient * (Nat.log 2 m + 2) :=
    le_trans (le_totient_mul_omega q) (Nat.mul_le_mul_left _ (by omega))
  have d : 9 * k * (Nat.log 2 m + 2) < q.totient * (Nat.log 2 m + 2) := by omega
  have := Nat.lt_of_mul_lt_mul_right d
  omega

/-- One time for `[1,m]` and a list of at most `k` positive speeds. -/
theorem theoremK_log {m k : ℕ} (hm : 1 ≤ m) (h : 9 * k * (Nat.log 2 m + 2) ≤ m)
    (ws : List ℕ) (hlen : ws.length ≤ k) (hpos : ∀ w ∈ ws, 0 < w) :
    ∃ t : ℝ, (∀ i, 1 ≤ i → i ≤ m → 1 / ((m + k + 1 : ℕ) : ℝ) ≤ nearestIntDist (i * t)) ∧
      ∀ w ∈ ws, 1 / ((m + k + 1 : ℕ) : ℝ) ≤ nearestIntDist (w * t) :=
  ThmK.theoremK2 hm (totient_hyp h) ws hlen hpos

/-- **LRC for `[1,m] ∪ W`** whenever `9 |W| (log₂ m + 2) ≤ m`.  `W` is any finite set of
positive speeds (it may meet `[1,m]`); the level is `1/(|[1,m] ∪ W| + 1)`.  No other
hypothesis (`m = 0` forces `W = ∅`). -/
theorem lrc_union_log (m : ℕ) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    (h : 9 * W.card * (Nat.log 2 m + 2) ≤ m) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : W = ∅ := by
      rw [← Finset.card_eq_zero]
      rw [Nat.log_zero_right] at h
      omega
    subst this
    exact ⟨0, fun x hx => by simp at hx⟩
  exact ThmK.lrc_union2 hm (totient_hyp h) W le_rfl hpos

/-- ML form: speeds with all entries in `[1,m] ∪ {a j}`; level `1/(m+k+1)`. -/
theorem ML_ge_log {m k n : ℕ} (hm : 1 ≤ m) (h : 9 * k * (Nat.log 2 m + 2) ≤ m)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) (v : Fin (n + 1) → ℤ)
    (hv : ∀ i, (1 ≤ v i ∧ v i ≤ (m : ℤ)) ∨ ∃ j, v i = a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML v :=
  ThmK.ML_ge2 hm (totient_hyp h) a ha v hv

theorem ML_speeds_log {m k : ℕ} (hm : 1 ≤ m) (h : 9 * k * (Nat.log 2 m + 2) ≤ m)
    (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) :
    1 / ((m : ℝ) + k + 1) ≤ ML (ThmK.speeds m k a) :=
  ThmK.ML_speeds2 hm (totient_hyp h) a ha

/-- Non-vacuity: `k = 1`, `m = 63`. -/
theorem instance_one : 9 * 1 * (Nat.log 2 63 + 2) ≤ 63 := by
  have : Nat.log 2 63 = 5 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  omega

end LRSpectrumFull.ThmKLog

#print axioms LRSpectrumFull.ThmKLog.le_totient_mul_omega
#print axioms LRSpectrumFull.ThmKLog.totient_hyp
#print axioms LRSpectrumFull.ThmKLog.theoremK_log
#print axioms LRSpectrumFull.ThmKLog.lrc_union_log
#print axioms LRSpectrumFull.ThmKLog.ML_ge_log
#print axioms LRSpectrumFull.ThmKLog.ML_speeds_log
#print axioms LRSpectrumFull.ThmKLog.instance_one
