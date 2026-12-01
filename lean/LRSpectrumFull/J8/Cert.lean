/- J(8), module 9: the kernel certificate checker (Init only).  Ported from the probe `J8P/Cert`,
with the modulus `M` as a parameter and the speeds read from a listed family `Fm`.
Soundness is in `J8/CertSound.lean`. -/
import LRSpectrumFull.J8.Check
set_option autoImplicit false

namespace J8.C

open J8

abbrev Poly := List Int

/-- The data of a type, as integers. -/
structure CD where
  c : Int
  c' : Int
  n : Int
  rho : Int
  rho' : Int

/-- One certificate: residue, start, time `tn / td`, and one floor polynomial per speed. -/
structure Ct where
  r : Nat
  y1 : Int
  tn : Poly
  td : Poly
  z : List Poly

noncomputable def iadd : Poly → Poly → Poly := fun p =>
  @List.rec Int (fun _ => Poly → Poly) (fun q => q)
    (fun a _ ih q => @List.casesOn Int (fun _ => Poly) q (a :: ih []) (fun b bs => Int.add a b :: ih bs)) p

noncomputable def ismul (c : Int) (p : Poly) : Poly :=
  @List.rec Int (fun _ => Poly) [] (fun a _ ih => Int.mul c a :: ih) p

noncomputable def isub (p q : Poly) : Poly := iadd p (ismul (-1) q)

noncomputable def imul (p q : Poly) : Poly :=
  @List.rec Int (fun _ => Poly) [] (fun a _ ih => iadd (ismul a q) (0 :: ih)) p

/-- `p(y1 + z)` as a polynomial in `z`. -/
noncomputable def shiftG (y1 : Int) (p : Poly) : Poly :=
  @List.rec Int (fun _ => Poly) [] (fun a _ ih => iadd [a] (imul [y1, 1] ih)) p

/-- The shift, skipped when `y1 = 0`. -/
noncomputable def shift (y1 : Int) (p : Poly) : Poly :=
  ite' (decide (y1 = 0)) p (shiftG y1 p)

noncomputable def nonneg (p : Poly) : Bool :=
  @List.rec Int (fun _ => Bool) true
    (fun a _ ih => ite' (@Int.rec (fun _ => Bool) (fun _ => true) (fun _ => false) a) ih false) p

/-- `N = r + M y` after the shift `y = y1 + z`. -/
def nPoly (M r y1 : Int) : Poly := [r + M * y1, M]

/-- `N (w t - Z) - 1 ≥ 0` and `N (1 - (w t - Z)) - 1 ≥ 0`, multiplied by `t_d`. -/
noncomputable def speedOk (NP tn td z w : Poly) : Bool :=
  let fr := isub (imul w tn) (imul z td)
  ite' (nonneg (isub (imul NP fr) td)) (nonneg (isub (imul NP (isub td fr)) td)) false

/-- `j(y)` of a big speed, in the variable `z`; exactness is checked, not assumed. -/
def jPoly (M r y1 : Int) (d : CD) : Poly :=
  [(d.n * (r + M * y1 - d.c') + d.rho - d.rho') / (d.c' - d.c), d.n * M / (d.c' - d.c)]

noncomputable def jOk (M r y1 : Int) (d : CD) : Bool :=
  let D := d.c' - d.c
  let q0 := (d.n * (r + M * y1 - d.c') + d.rho - d.rho') / D
  let q1 := d.n * M / D
  decide (D ≠ 0) && decide (D * q0 = d.n * (r + M * y1 - d.c') + d.rho - d.rho') &&
    decide (D * q1 = d.n * M)

noncomputable def wPiv (NP : Poly) (a : Int) : Poly := isub NP [a]
noncomputable def wHalf (NP : Poly) (a : Int) : Poly := isub (ismul 2 NP) [2 * a + 1]
noncomputable def wBig (M r y1 : Int) (NP : Poly) (d : CD) : Poly :=
  isub (imul (jPoly M r y1 d) (isub NP [d.c])) [d.rho]

/-- The positions `a < 9` of the bits of `m`. -/
def bitsL (m : Nat) : List Int := ((List.range 9).filter fun a => m.testBit a).map Int.ofNat

def cdOf (i : Nat) : CD := ⟨Int.ofNat (dC i), Int.ofNat (dC' i), Int.ofNat (dN i), dR i, dR' i⟩

/-- A family, unpacked. -/
structure Sp where
  piv : List Int
  half : List Int
  big : List CD

def spOf (f : Fm) : Sp := ⟨bitsL f.p, bitsL f.h, f.codes.map cdOf⟩

noncomputable def speeds (M r y1 : Int) (F : Sp) : List Poly :=
  F.piv.map (wPiv (nPoly M r y1)) ++ F.half.map (wHalf (nPoly M r y1)) ++
    F.big.map (wBig M r y1 (nPoly M r y1))

noncomputable def allSpeeds (NP tn td : Poly) (ws : List Poly) : List Poly → Bool :=
  @List.rec Poly (fun _ => List Poly → Bool) (fun zs => zs.isEmpty)
    (fun w _ ih zs => @List.casesOn Poly (fun _ => Bool) zs false
      (fun z zs => ite' (speedOk NP tn td z w) (ih zs) false)) ws

noncomputable def allJ (M r y1 : Int) (l : List CD) : Bool :=
  @List.rec CD (fun _ => Bool) true (fun d _ ih => ite' (jOk M r y1 d) ih false) l

/-- The certificate `C` for the speeds `F` on the class `N ≡ C.r (mod M)`. -/
noncomputable def checkCert (M : Int) (F : Sp) (C : Ct) : Bool :=
  let r : Int := Int.ofNat C.r
  let NP := nPoly M r C.y1
  let tn := shift C.y1 C.tn
  let td := shift C.y1 C.td
  allJ M r C.y1 F.big &&
  decide (0 ≤ C.y1) && decide (0 ≤ M) &&
  nonneg (isub td [1]) &&
  nonneg (isub (imul NP tn) td) &&
  nonneg (isub (imul (isub NP [1]) td) (imul (imul (isub NP [9]) NP) tn)) &&
  nonneg (isub NP [10]) &&
  allSpeeds NP tn td (speeds M r C.y1 F) (C.z.map (shift C.y1))

/-! ### The families of `SA`: every residue of the mask -/

/-- Every type has an integral index at `N ≡ r`. -/
noncomputable def maskB (big : List CD) (r : Int) : Bool :=
  @List.rec CD (fun _ => Bool) true
    (fun d _ ih => ite' (decide ((d.n * (r - d.c') + d.rho - d.rho') % (d.c' - d.c) = 0)) ih false)
    big

/-- Shape conditions: pivot masks below `2^9`, and `c < c' ≤ 8` for every code. -/
def shapeB (f : Fm) : Bool :=
  Nat.blt f.p 512 && Nat.blt f.h 512 &&
  f.codes.all fun i => Nat.blt (dC i) (dC' i) && Nat.ble (dC' i) 8

/-- Walk through the residues `top - n` for `n = fuel-1, ..., 0` (that is, in increasing order).
At each residue of the mask the next certificate must be one for this residue, with `y1 ≤ 1`,
and must pass the checker. -/
noncomputable def walk (F : Sp) (top : Nat) (fuel : Nat) : List Ct → Bool :=
  @Nat.rec (fun _ => List Ct → Bool) (fun _ => true)
    (fun n ih cs =>
      ite' (maskB F.big (Int.ofNat (Nat.sub top n)))
        (@List.casesOn Ct (fun _ => Bool) cs false (fun c cs' =>
          ite' (Nat.beq c.r (Nat.sub top n))
            (ite' (decide (c.y1 ≤ 1))
              (ite' (checkCert 2520 F c) (ih cs') false) false) false))
        (ih cs)) fuel

/-- At every residue of the mask in `[lo, hi)` some certificate with `y1 ≤ 1` passes. -/
def CovR (F : Sp) (lo hi : Nat) : Prop :=
  ∀ r, lo ≤ r → r < hi → maskB F.big (Int.ofNat r) = true →
    ∃ c : Ct, c.r = r ∧ c.y1 ≤ 1 ∧ checkCert 2520 F c = true

theorem CovR.glue {F : Sp} {a b c : Nat} (h : CovR F a b) (k : CovR F b c) : CovR F a c :=
  fun r h1 h2 hm => (Nat.lt_or_ge r b).elim (fun x => h r h1 x hm) (fun x => k r x h2 hm)

theorem ite'_and {b x : Bool} (h : ite' b x false = true) : b = true ∧ x = true := by
  cases b
  · exact Bool.noConfusion (show false = true from h)
  · exact ⟨rfl, h⟩

theorem walk_sound (F : Sp) (top fuel : Nat) :
    ∀ cs, walk F top fuel cs = true → ∀ n, n < fuel →
      maskB F.big (Int.ofNat (top - n)) = true →
      ∃ c : Ct, c.r = top - n ∧ c.y1 ≤ 1 ∧ checkCert 2520 F c = true := by
  induction fuel with
  | zero => intro _ _ n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro cs h n hn hm
    have step : walk F top (k + 1) cs =
        ite' (maskB F.big (Int.ofNat (top - k)))
          (@List.casesOn Ct (fun _ => Bool) cs false (fun c cs' =>
            ite' (Nat.beq c.r (top - k))
              (ite' (decide (c.y1 ≤ 1))
                (ite' (checkCert 2520 F c) (walk F top k cs') false) false) false))
          (walk F top k cs) := rfl
    rw [step] at h
    cases hk : maskB F.big (Int.ofNat (top - k))
    · rw [hk] at h
      have h' : walk F top k cs = true := h
      by_cases e : n = k
      · rw [e, hk] at hm; exact Bool.noConfusion hm
      · exact ih cs h' n (by omega) hm
    · rw [hk] at h
      cases cs with
      | nil => exact Bool.noConfusion (show false = true from h)
      | cons c cs' =>
        have a := ite'_and (show ite' (Nat.beq c.r (top - k))
          (ite' (decide (c.y1 ≤ 1))
            (ite' (checkCert 2520 F c) (walk F top k cs') false) false) false = true from h)
        have b := ite'_and a.2
        have d := ite'_and b.2
        by_cases e : n = k
        · rw [e]
          exact ⟨c, Nat.eq_of_beq_eq_true a.1, of_decide_eq_true b.1, d.1⟩
        · exact ih cs' d.2 n (by omega) hm

/-- One segment of residues `[lo, lo + len)`, checked by `walk`. -/
theorem covR_of_walk (F : Sp) (lo len : Nat) (cs : List Ct)
    (h : walk F (lo + len - 1) len cs = true) : CovR F lo (lo + len) := by
  intro r h1 h2 hm
  have e : lo + len - 1 - (lo + len - 1 - r) = r := by omega
  have := walk_sound F (lo + len - 1) len cs h (lo + len - 1 - r) (by omega) (by rw [e]; exact hm)
  rwa [e] at this

/-- The family `f` is certified on all residues of its mask. -/
def FamCert (f : Fm) : Prop := shapeB f = true ∧ CovR (spOf f) 0 2520

/-- Every family of the list has certificates. -/
def AllCert : List Fm → Prop
  | [] => True
  | f :: l => FamCert f ∧ AllCert l

end J8.C
