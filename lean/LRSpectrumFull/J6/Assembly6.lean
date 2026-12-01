/- J(6) reduced to the finite split checks and the case of two big speeds for `m ≥ 141`. -/
import LRSpectrumFull.J6.SplitC
import LRSpectrumFull.J6.One6
import LRSpectrumFull.J6.Three6

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56

/-- Four simple and two big speeds have a witness. -/
def TwoBig (m : ℕ) : Prop :=
  ∀ S C : List ℕ, S.length = 4 → C.length = 2 →
    (∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5)) → (∀ w ∈ C, m * (m + 5) < 6 * w) →
    Wit6 m (S ++ C)

theorem twoBig_of_part {m : ℕ} (P : Part m 2) : TwoBig m := by
  intro S C hS hC sS sC
  refine wit6_of_part S C (by omega) sS sC ?_
  rw [hC]; exact P

/-- `Residual m` for `m ≥ 61`: one big speed is proved by hand, three big speeds by the
split check for `m ≤ 65` and by hand from `66` on. -/
theorem residual_of_two {m : ℕ} (hm : 61 ≤ m) (p3 : m ≤ 65 → Part m 3) (two : TwoBig m) :
    Residual m := by
  intro S C hlen c1 c3 hS hC
  have : C.length = 1 ∨ C.length = 2 ∨ C.length = 3 := by omega
  rcases this with h | h | h
  · match C, h with
    | [w], _ =>
      exact one_big6 (by omega) S (by simp at hlen; omega) hS (hC w (by simp))
  · exact two S C (by omega) h hS hC
  · by_cases h65 : m ≤ 65
    · refine wit6_of_part S C hlen hS hC ?_
      rw [h]; exact p3 h65
    · exact three_big6 (by omega) S C (by omega) h hS hC

/-- **J(6)** from the finite checks and the two-big-speed case for `m ≥ 141`. -/
theorem J6_of_checks (low : ∀ m, 6 ≤ m → m ≤ 60 → FinOK 6 m)
    (p2 : ∀ m, 61 ≤ m → m ≤ 140 → Part m 2) (p3 : ∀ m, 61 ≤ m → m ≤ 65 → Part m 3)
    (res : ∀ m, 141 ≤ m → TwoBig m) : J9.JStatement 6 := by
  refine J6_of 60 (by omega) low (fun m hm => residual_of_two (by omega)
    (fun h => p3 m (by omega) h) ?_)
  by_cases h : m ≤ 140
  · exact twoBig_of_part (p2 m (by omega) h)
  · exact res m (by omega)

end LRSpectrumFull.J6
