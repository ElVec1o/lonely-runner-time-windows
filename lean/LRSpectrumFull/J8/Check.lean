/- J(8): kernel checks on the recorded code sets (Init only).  A code is decoded to its data; the
set is checked to be a weak cover, to have distinct codes, and to be placed in the lists. -/
import LRSpectrumFull.J8.Split
set_option autoImplicit false

namespace J8

def dC (i : Nat) : Nat := i % 16
def dC' (i : Nat) : Nat := i / 16 % 16
def dN (i : Nat) : Nat := i / 256 % 4096
def dR (i : Nat) : Int := Int.sub (Int.ofNat (i / 1048576 % 4096)) 2048
def dR' (i : Nat) : Int := Int.sub (Int.ofNat (i / 4294967296)) 2048
def dD (i : Nat) : Nat := Nat.sub (dC' i) (dC i)

/-- The limit intervals of the data with code `i`, one per hole `≥ 1`. -/
def ivsOf (p L i : Nat) : List Iv :=
  (holes1 p).map (ivAt p (dC i) (dC' i) (dN i) (dD i) L (dR i) (dR' i))

noncomputable def coverGo (p L : Nat) (ee : List Nat) : List (List Iv) → Bool :=
  @List.rec Nat (fun _ => List (List Iv) → Bool)
    (fun U => lensK U fun ls => Nat.beq (sumL ls) 0)
    (fun i _ ih U => subK U (ivsOf p L i) fun U' => ih U') ee

noncomputable def coverB (p h L : Nat) (ee : List Nat) : Bool :=
  coverGo p L ee ((rangesOf p h L).map fun v => [v])

noncomputable def minimalB (p h L : Nat) (ee : List Nat) : Bool :=
  ee.all fun i => !(coverB p h L (ee.erase i))

/-- Every hole (including `0`) has a member with residue `0` there. -/
def centreB (p : Nat) (ee : List Nat) : Bool :=
  allB (fun x => if isHoleB p x then
      ee.any fun i => inClsB p (dC i) (dN i) (dD i) x &&
        decide (resI (dC i) (dC' i) (dN i) (dD i) (dR i) (dR' i) x = 0)
    else true) 9

def popc (p : Nat) : Nat := (List.range 9).countP fun x => p.testBit x

def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

/-- One listed family: the bit masks of `P`, `H` and the codes of its types. -/
structure Fm where
  p : Nat
  h : Nat
  codes : List Nat

noncomputable def memFm (S : List Fm) (p h : Nat) (ee : List Nat) : Bool :=
  S.any fun f => Nat.beq f.p p && Nat.beq f.h h && subsetN f.codes ee && subsetN ee f.codes

noncomputable def checkEE (SB SA : List Fm) (p h L : Nat) (ee : List Nat) : Bool :=
  coverB p h L ee && nodupB ee &&
  Nat.ble 7 (popc p + popc h + ee.length) &&
  (!(Nat.beq (popc p + popc h + ee.length) 7) || memFm SB p h ee) &&
  (!(Nat.beq (popc p + popc h + ee.length) 8) || !(centreB p ee && minimalB p h L ee) ||
    memFm SA p h ee)

noncomputable def checkCf (SB SA : List Fm) (c : Cf) : Bool :=
  Nat.ble c.den 16 && Nat.blt c.h 256 && Nat.beq (c.r + popc c.p + popc c.h) 8 &&
  c.ex.all (checkEE SB SA c.p c.h c.L)

def AllChk (SB SA : List Fm) : List Cf → Prop
  | [] => True
  | c :: l => checkCf SB SA c = true ∧ AllChk SB SA l

/-! ### The list of configurations -/

/-- The covering condition, on bit masks. -/
def segB (p h : Nat) : Bool := allB (fun c => p.testBit c || p.testBit (c + 1) || h.testBit c) 8

/-- The key of a configuration: `256 p + h`. -/
def keyOf (c : Cf) : Nat := 256 * c.p + c.h

/-- Every configuration with `p` in `[a, a + k)` with at least one free slot has its key in
`keys`.  `h` runs over the even numbers below `256`. -/
def keysB (keys : List Nat) (a k : Nat) : Bool :=
  allB (fun i => allB (fun j =>
    if segB (a + i) (2 * j) && Nat.ble (popc (a + i) + popc (2 * j)) 7 then
      keys.contains (256 * (a + i) + 2 * j)
    else true) 128) k

end J8
