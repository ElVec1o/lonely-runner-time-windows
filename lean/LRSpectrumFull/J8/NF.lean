/- J(8): the output of the normal form (J8.tex, Proposition `prop:nf` together with
Lemma `lem:holes`).  This is the interface between module 3 (to be proved) and the limit lemma.
Nothing here asserts that a cover has a normal form. -/
import LRSpectrumFull.J8.Lists

set_option autoImplicit false

namespace J8

/-- The time `t(u) = 1/(N - x - u/N)` near the hole `x`. -/
noncomputable def holeT (N x : ℕ) (u : ℝ) : ℝ := 1 / ((N : ℝ) - x - u / N)

/-- `U_N(x)`: the hole piece `H_x` in the coordinate `u`. -/
def UN (N : ℕ) (H : Finset ℕ) (x : ℕ) : Set ℝ :=
  Set.Icc (-((x : ℝ) * N) / (zL H x * N + 1)) ((x : ℝ) * N / (zR H x * N - 1))

/-- Pivots `N - a`, half-pivots `2N - 2a - 1`, and the big speeds. -/
def speedsOf (N : ℕ) (P H big : Finset ℕ) : Finset ℕ :=
  P.image (fun a => N - a) ∪ H.image (fun a => 2 * N - 2 * a - 1) ∪ big

/-- The component with index `j` of the bad set of `w` meets the hole piece `H_c`. -/
def Touch (N : ℕ) (H : Finset ℕ) (w c : ℕ) (j : ℤ) : Prop :=
  ∃ u ∈ UN N H c, |(w : ℝ) * holeT N c u - j| < 1 / (N : ℝ)

/-- A cover in normal form. -/
structure NormalForm (N : ℕ) where
  P : Finset ℕ
  H : Finset ℕ
  big : Finset ℕ
  /-- `P ⊆ 0..8`, `H ⊆ 1..7`, and Lemma `lem:holes`(a). -/
  config : Config P H
  card_le : P.card + H.card + big.card ≤ 8
  /-- `w > m (N-2) / 8`, `m = N - 9`. -/
  isBig : ∀ w ∈ big, (N - 9) * (N - 2) < 8 * w
  covers : Covers N (speedsOf N P H big)
  /-- Proposition `nf`(ii). -/
  two : ∀ w ∈ big, ∃ c c' : ℕ, ∃ j j' : ℤ, c < c' ∧ j < j' ∧ IsHole P c ∧ IsHole P c' ∧
    Touch N H w c j ∧ Touch N H w c' j'
  /-- Proposition `nf`(iii). -/
  centre : ∀ x, IsHole P x → ∃ w ∈ big, (N - x) ∣ w
  /-- Lemma `lem:holes`(b): on a hole piece some big speed is bad. -/
  holeCover : ∀ x, IsHole P x → ∀ u ∈ UN N H x, ∃ w ∈ big, Bad N w (holeT N x u)

end J8
