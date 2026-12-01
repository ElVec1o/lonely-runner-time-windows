/- **K1** with an elementary totient bound: `n ≤ 2 φ(n)²`, hence Theorem K applies to every
`m ≥ 2 (65k+15)²`.  (The sharper `m₀(k) = O(k log log k)` of the note needs the
Rosser–Schoenfeld totient bound, which is not used and not assumed here.) -/
import LRSpectrumFull.ThmK.Main

namespace LRSpectrumFull.ThmK

open Nat

theorem totient_sq_aux (n : ℕ) : n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    set P := p ^ f with hP
    have hP0 : 0 < P := pow_pos hp.pos _
    have hPP : P ≤ P ^ 2 := Nat.le_self_pow two_ne_zero P
    have hpow : p ^ (f + 1) = P * p := pow_succ p f
    rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2
      constructor
      · rw [hpow, show (2 : ℕ) - 1 = 1 from rfl, mul_one, mul_comm P, mul_comm 2]
        calc P * 2 ≤ P ^ 2 * 2 := Nat.mul_le_mul_right _ hPP
          _ = 2 * P ^ 2 := mul_comm _ _
      · intro h
        exact absurd h (Nat.not_odd_iff_even.2 ((even_two).pow_of_ne_zero (by omega)))
    · have h3 : 3 ≤ p := by
        have h1 := hp.two_le
        rcases hodd with ⟨j, hj⟩
        omega
      have hsq : p ≤ (p - 1) ^ 2 := by
        obtain ⟨j, rfl⟩ : ∃ j, p = j + 3 := ⟨p - 3, by omega⟩
        have : j + 3 - 1 = j + 2 := by omega
        rw [this]; nlinarith
      have main : p ^ (f + 1) ≤ (P * (p - 1)) ^ 2 := by
        rw [hpow, mul_pow]; exact Nat.mul_le_mul hPP hsq
      exact ⟨by omega, fun _ => main⟩
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, mul_pow]
    have hodd : Odd (a * b) → a * b ≤ a.totient ^ 2 * b.totient ^ 2 := by
      intro h
      rw [Nat.odd_mul] at h
      exact Nat.mul_le_mul (iha.2 h.1) (ihb.2 h.2)
    refine ⟨?_, hodd⟩
    rcases Nat.even_or_odd a with hea | hoa
    · have hob : Odd b := by
        rcases Nat.even_or_odd b with heb | hob
        · have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd hea.two_dvd heb.two_dvd
          rw [hab] at this
          omega
        · exact hob
      calc a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul iha.1 (ihb.2 hob)
        _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
    · calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (iha.2 hoa) ihb.1
        _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring

/-- Elementary totient lower bound `φ(n) ≥ √(n/2)`. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := (totient_sq_aux n).1

/-- For `m ≥ 2 (65k+15)²` the totient hypothesis of Theorem K holds. -/
theorem totient_large {m k q : ℕ} (hm : 2 * (65 * k + 15) ^ 2 ≤ m) (hq : m < q) :
    65 * k + 16 ≤ q.totient := by
  by_contra h
  have h1 : q.totient ≤ 65 * k + 15 := by omega
  have h2 := le_two_mul_totient_sq q
  have h3 : q.totient ^ 2 ≤ (65 * k + 15) ^ 2 := Nat.pow_le_pow_left h1 2
  omega

theorem eight_of_large {m k : ℕ} (hm : 2 * (65 * k + 15) ^ 2 ≤ m) :
    1 ≤ m ∧ 8 * k + 1 ≤ m + k + 1 := by
  have h : 65 * k + 15 ≤ (65 * k + 15) ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

/-- **Corollary K1** (elementary threshold `m₀(k) = 2 (65k+15)²`), ML form. -/
theorem K1_ML {m k : ℕ} (hm : 2 * (65 * k + 15) ^ 2 ≤ m) (a : Fin k → ℕ)
    (ha : ∀ j, 0 < a j) : 1 / ((m : ℝ) + k + 1) ≤ ML (speeds m k a) :=
  ML_speeds (eight_of_large hm).1 (eight_of_large hm).2
    (fun _ h _ => totient_large hm h) a ha

/-- **Corollary K1**, `[1,m] ∪ W` form with level `1/(|[1,m] ∪ W| + 1)`. -/
theorem K1_lrc_union {m k : ℕ} (hm : 2 * (65 * k + 15) ^ 2 ≤ m) (W : Finset ℕ)
    (hW : W.card ≤ k) (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  lrc_union (eight_of_large hm).1 (eight_of_large hm).2
    (fun _ h _ => totient_large hm h) W hW hpos

end LRSpectrumFull.ThmK
