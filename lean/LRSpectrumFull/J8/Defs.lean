/- J(8): the mathematical objects, after the companion document J8.tex (Definitions `def:type`,
`def:finite`, and the covering statement of Section `sec:statement`). -/
import LRSpectrumFull.NearestInteger
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false

namespace J8

open LRSpectrumFull

/-- The speed `w` is bad at the time `t`. -/
def Bad (N w : ℕ) (t : ℝ) : Prop := nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ)

/-- The window `I = [1/N, (N-1)/((N-9)N)]`, `N = m + 9`. -/
def window (N : ℕ) : Set ℝ := Set.Icc (1 / (N : ℝ)) (((N : ℝ) - 1) / (((N : ℝ) - 9) * N))

/-- `W` covers the window. -/
def Covers (N : ℕ) (W : Finset ℕ) : Prop := ∀ t ∈ window N, ∃ w ∈ W, Bad N w t

/-- Data `(c, c', n, rho, rho')`.  The side conditions `c < c' ≤ 8`, `1 ≤ n` are part of
`Admissible`. -/
structure Data where
  c : ℕ
  c' : ℕ
  n : ℕ
  rho : ℤ
  rho' : ℤ
deriving DecidableEq

namespace Data

/-- `D = c' - c`. -/
def D (d : Data) : ℕ := d.c' - d.c

/-- The step `s = D / n`. -/
def step (d : Data) : ℚ := (d.D : ℚ) / d.n

/-- `j(N) = (n (N - c') + rho - rho') / D`. -/
def j (d : Data) (N : ℚ) : ℚ := ((d.n : ℚ) * (N - d.c') + d.rho - d.rho') / d.D

/-- `Q(N) = j(N) (N - c) - rho`. -/
def Q (d : Data) (N : ℚ) : ℚ := d.j N * (N - d.c) - d.rho

/-- The residue `r_x = -Q(x)`. -/
def resid (d : Data) (x : ℕ) : ℚ := - d.Q x

/-- `j(N)` is an integer. -/
def jInt (d : Data) (N : ℕ) : Prop := (d.D : ℤ) ∣ (d.n : ℤ) * ((N : ℤ) - d.c') + d.rho - d.rho'

/-- The limit interval `L_x = [(r_x - 1) s, (r_x + 1) s]`. -/
def L (d : Data) (x : ℕ) : Set ℝ :=
  Set.Icc ((((d.resid x - 1) * d.step : ℚ)) : ℝ) ((((d.resid x + 1) * d.step : ℚ)) : ℝ)

end Data

/-- `x` is a hole of the pivot set `P`. -/
def IsHole (P : Finset ℕ) (x : ℕ) : Prop := x ≤ 8 ∧ x ∉ P

/-- `x` belongs to the class of `d`: a hole with `n (x - c) / D` integral. -/
def InCls (P : Finset ℕ) (d : Data) (x : ℕ) : Prop :=
  IsHole P x ∧ (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)

def zL (H : Finset ℕ) (x : ℕ) : ℕ := if 1 ≤ x ∧ x - 1 ∈ H then 2 else 1

def zR (H : Finset ℕ) (x : ℕ) : ℕ := if x ∈ H then 2 else 1

/-- The range `R(x) = [-x / z_L, x / z_R]`. -/
def R (H : Finset ℕ) (x : ℕ) : Set ℝ := Set.Icc (-(x : ℝ) / zL H x) ((x : ℝ) / zR H x)

/-- The limit interval of `d` at `x` meets the range of `x`. -/
def Meets (H : Finset ℕ) (d : Data) (x : ℕ) : Prop := (d.L x ∩ R H x).Nonempty

/-- Admissible data for the configuration `(P, H)`. -/
structure Admissible (P H : Finset ℕ) (d : Data) : Prop where
  lt : d.c < d.c'
  npos : 1 ≤ d.n
  hole : IsHole P d.c
  hole' : IsHole P d.c'
  integral : ∀ x, InCls P d x → ∃ r : ℤ, d.resid x = r
  mask : ∃ N : ℕ, d.jInt N
  meets : Meets H d d.c
  meets' : Meets H d d.c'

/-- Weak cover: at every hole `x ≥ 1` the limit intervals of the members whose class contains `x`
cover `R(x)`. -/
def WeakCover (P H : Finset ℕ) (T : Finset Data) : Prop :=
  ∀ x, IsHole P x → 1 ≤ x → ∀ u ∈ R H x, ∃ d ∈ T, InCls P d x ∧ u ∈ d.L x

/-- The masks have a common residue modulo `2520`. -/
def MaskCond (T : Finset Data) : Prop := ∃ N : ℕ, N < 2520 ∧ ∀ d ∈ T, d.jInt N

/-- Range-minimality: no member can be dropped.  (Covering is monotone in `T`, so this is the
same as "no proper subset is a weak cover".) -/
def RangeMin (P H : Finset ℕ) (T : Finset Data) : Prop := ∀ d ∈ T, ¬ WeakCover P H (T.erase d)

/-- Two data define the same type: same polynomial and same class. -/
structure SameType (P : Finset ℕ) (d e : Data) : Prop where
  poly : ∀ N : ℚ, d.Q N = e.Q N
  cls : ∀ x, InCls P d x ↔ InCls P e x

theorem WeakCover.mono {P H : Finset ℕ} {T U : Finset Data} (h : WeakCover P H T) (s : T ⊆ U) :
    WeakCover P H U := fun x hx h1 u hu => by
  obtain ⟨d, hd, H'⟩ := h x hx h1 u hu
  exact ⟨d, s hd, H'⟩

theorem rangeMin_iff_ssubset {P H : Finset ℕ} {T : Finset Data} :
    RangeMin P H T ↔ ∀ U, U ⊂ T → ¬ WeakCover P H U := by
  constructor
  · intro h U hU hc
    obtain ⟨d, hdT, hdU⟩ := Finset.exists_of_ssubset hU
    exact h d hdT (hc.mono (fun e he => Finset.mem_erase.2
      ⟨fun c => hdU (c ▸ he), hU.subset he⟩))
  · intro h d hd
    exact h _ (Finset.erase_ssubset hd)

end J8
