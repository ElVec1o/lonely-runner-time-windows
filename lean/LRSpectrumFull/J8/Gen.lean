/- J(8): the in-kernel generator of the library of one configuration (Init only).
`p`, `h` are the bit masks of the pivot set and of the half-pivot set; `L` is the scale; `den`
gives the step floor `1/den`.  The caller lists the triples `(c, c', n)` by increasing step; the
Bool `cfgOk` checks the list (it is a checker, not a sort). -/
import LRSpectrumFull.J8.Search
set_option autoImplicit false

namespace J8

universe u

structure Tri where
  c : Nat
  c' : Nat
  n : Nat

def isHoleB (p x : Nat) : Bool := Nat.ble x 8 && !(p.testBit x)

def inClsB (p c n D x : Nat) : Bool :=
  isHoleB p x && (Int.emod (Int.mul (Int.ofNat n) (Int.sub (Int.ofNat x) (Int.ofNat c))) (Int.ofNat D) == 0)

/-- `D ∣ (x - c)(rho - rho')`. -/
def resOkB (c D x : Nat) (rho rho' : Int) : Bool :=
  Int.emod (Int.mul (Int.sub (Int.ofNat x) (Int.ofNat c)) (Int.sub rho rho')) (Int.ofNat D) == 0

/-- The residue at `x` of the class. -/
def resI (c c' n D : Nat) (rho rho' : Int) (x : Nat) : Int :=
  let dx : Int := Int.sub (Int.ofNat x) (Int.ofNat c)
  let e : Int := Int.ediv (Int.mul (Int.ofNat n) dx) (Int.ofNat D)
  Int.sub (Int.add rho (Int.mul e (Int.sub (Int.ofNat c') (Int.ofNat x))))
    (Int.ediv (Int.mul dx (Int.sub rho rho')) (Int.ofNat D))

def zlB (h x : Nat) : Nat := if Nat.ble 1 x && h.testBit (Nat.sub x 1) then 2 else 1
def zrB (h x : Nat) : Nat := if h.testBit x then 2 else 1

/-- `L_x` meets `R(x)`. -/
def meetsB (h n D x : Nat) (r : Int) : Bool :=
  decide (Int.mul (Int.mul (Int.sub r 1) (Int.ofNat D)) (Int.ofNat (zrB h x)) ≤ Int.ofNat (Nat.mul x n)) &&
  decide (Int.neg (Int.ofNat (Nat.mul x n)) ≤ Int.mul (Int.mul (Int.add r 1) (Int.ofNat D)) (Int.ofNat (zlB h x)))

def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => f m && allB f m

/-- All residues on the class are integers. -/
def intAllB (p c n D : Nat) (rho rho' : Int) : Bool :=
  allB (fun x => if inClsB p c n D x then resOkB c D x rho rho' else true) 9

/-- Canonical data: `c` and `c'` are the two smallest holes of the class that meet. -/
def canonB (p h c c' n D : Nat) (rho rho' : Int) : Bool :=
  allB (fun x => if Nat.blt x c' && !(Nat.beq x c) && inClsB p c n D x then
      !(meetsB h n D x (resI c c' n D rho rho' x)) else true) 9

/-- The residues `N mod D` at which `j(N)` is integral, as a bit pattern. -/
def patB (c' n D : Nat) (rho rho' : Int) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add (patB c' n D rho rho' m)
      (if Int.emod (Int.sub (Int.add (Int.mul (Int.ofNat n) (Int.sub (Int.ofNat m) (Int.ofNat c'))) rho) rho') (Int.ofNat D) == 0
        then Nat.pow 2 m else 0)

/-- `pat` (below `2^D`) repeated up to width `W`. -/
def maskW (W D pat : Nat) : Nat :=
  Nat.mul pat (Nat.div (Nat.sub (Nat.pow 2 W) 1) (Nat.sub (Nat.pow 2 D) 1))

def maskB (D pat : Nat) : Nat := maskW 2520 D pat

/-- `[(r-1) S + W, (r+1) S + W]` clamped to `[0, 2W]`; `⟨0,0⟩` if empty. -/
def clampIv (r : Int) (S W : Nat) : Iv :=
  let a : Nat := Int.toNat (Int.add (Int.mul (Int.sub r 1) (Int.ofNat S)) (Int.ofNat W))
  let b : Nat := Int.toNat (Int.add (Int.mul (Int.add r 1) (Int.ofNat S)) (Int.ofNat W))
  let b' : Nat := if Nat.ble b (Nat.mul 2 W) then b else Nat.mul 2 W
  if Nat.blt a b' then ⟨a, b'⟩ else ⟨0, 0⟩

def ivAt (p c c' n D L : Nat) (rho rho' : Int) (x : Nat) : Iv :=
  if inClsB p c n D x then clampIv (resI c c' n D rho rho' x) (Nat.div (Nat.mul L D) n) (Nat.mul 64 L)
  else ⟨0, 0⟩

/-- The holes `≥ 1`. -/
def holes1 (p : Nat) : List Nat := [1, 2, 3, 4, 5, 6, 7, 8].filter (fun x => !(p.testBit x))

def encInt (r : Int) : Nat := Int.toNat (Int.add r 2048)

/-- The code of data, injective for `c, c' < 16`, `n < 4096`, `|rho|, |rho'| < 2048`. -/
def encode (c c' n : Nat) (rho rho' : Int) : Nat :=
  Nat.add c (Nat.mul 16 (Nat.add c' (Nat.mul 16 (Nat.add n (Nat.mul 4096
    (Nat.add (encInt rho) (Nat.mul 4096 (encInt rho'))))))))

def admB (p h c c' n D : Nat) (rho rho' : Int) : Bool :=
  meetsB h n D c (resI c c' n D rho rho' c) && meetsB h n D c' (resI c c' n D rho rho' c') &&
  intAllB p c n D rho rho' && canonB p h c c' n D rho rho' && !(Nat.beq (patB c' n D rho rho' D) 0)

def entryOf (p L c c' n D : Nat) (rho rho' : Int) : T :=
  ⟨encode c c' n rho rho', Nat.div (Nat.mul L D) n, maskB D (patB c' n D rho rho' D),
    (holes1 p).map (ivAt p c c' n D L rho rho')⟩

/-! ### Forcing: every number of an entry is evaluated before the search sees it -/

noncomputable def forceIvs {α : Sort u} (l : List Iv) : (List Iv → α) → α :=
  @List.rec Iv (fun _ => (List Iv → α) → α) (fun k => k [])
    (fun v _ ih k => frc v.a fun a => frc v.b fun b => ih fun rest => k (⟨a, b⟩ :: rest)) l

noncomputable def forceT {α : Sort u} (t : T) (k : T → α) : α :=
  frc t.i fun i => frc t.s fun s => frc t.m fun m => forceIvs t.iv fun iv => k ⟨i, s, m, iv⟩

noncomputable def loopK {α : Sort u} (f : Nat → List T → (List T → α) → α) (n : Nat) :
    List T → (List T → α) → α :=
  @Nat.rec (fun _ => List T → (List T → α) → α) (fun acc k => k acc)
    (fun m ih acc k => f m acc fun acc' => ih acc' k) n

/-- Bound `(x n) div D + 1` for `|r_x|`. -/
def boxB (x n D : Nat) : Nat := Nat.add (Nat.div (Nat.mul x n) D) 1

/-- `i`-th value of the box `[-M, M]`. -/
def boxVal (M i : Nat) : Int := Int.sub (Int.ofNat i) (Int.ofNat M)

noncomputable def triK {α : Sort u} (p h L : Nat) (t : Tri) (acc : List T) (k : List T → α) : α :=
  frc (Nat.sub t.c' t.c) fun D => frc (boxB t.c t.n D) fun M => frc (boxB t.c' t.n D) fun M' =>
    loopK (fun i acc k =>
      loopK (fun i' acc k =>
        ite' (admB p h t.c t.c' t.n D (boxVal M i) (boxVal M' i'))
          (forceT (entryOf p L t.c t.c' t.n D (boxVal M i) (boxVal M' i')) fun e => k (e :: acc))
          (k acc))
        (Nat.add (Nat.mul 2 M') 1) acc k)
      (Nat.add (Nat.mul 2 M) 1) acc k

noncomputable def genK {α : Sort u} (p h L : Nat) (tris : List Tri) :
    List T → (List T → α) → α :=
  @List.rec Tri (fun _ => List T → (List T → α) → α) (fun acc k => k acc)
    (fun t _ ih acc k => triK p h L t acc fun acc' => ih acc' k) tris

/-! ### The check of the triple list and the ranges -/

def triOkB (p den L : Nat) (t : Tri) : Bool :=
  Nat.blt t.c t.c' && isHoleB p t.c && isHoleB p t.c' && Nat.ble 1 t.n &&
  Nat.ble t.n (Nat.mul (Nat.sub t.c' t.c) den) &&
  Nat.beq (Nat.mod (Nat.mul L (Nat.sub t.c' t.c)) t.n) 0

/-- Steps are non-decreasing along the list. -/
def sortedB : List Tri → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.ble (Nat.mul (Nat.sub a.c' a.c) b.n) (Nat.mul (Nat.sub b.c' b.c) a.n) &&
      sortedB (b :: l)

def hasTri (c c' n : Nat) (l : List Tri) : Bool :=
  l.any (fun t => Nat.beq t.c c && Nat.beq t.c' c' && Nat.beq t.n n)

def allTrisB (p den : Nat) (l : List Tri) : Bool :=
  allB (fun c => allB (fun c' =>
    if Nat.blt c c' && isHoleB p c && isHoleB p c' then
      allB (fun m => hasTri c c' (m + 1) l) (Nat.mul (Nat.sub c' c) den)
    else true) 9) 9

def cfgOk (p den L : Nat) (tris : List Tri) : Bool :=
  Nat.ble 1 den && Nat.beq (Nat.mod L den) 0 && Nat.beq (Nat.mod L 2) 0 && Nat.ble 1 L &&
  tris.all (triOkB p den L) && sortedB tris && allTrisB p den tris

def rangeAt (h L x : Nat) : Iv :=
  ⟨Nat.sub (Nat.mul 64 L) (Nat.div (Nat.mul x L) (zlB h x)),
    Nat.add (Nat.mul 64 L) (Nat.div (Nat.mul x L) (zrB h x))⟩

def rangesOf (p h L : Nat) : List Iv := (holes1 p).map (rangeAt h L)

noncomputable def forceU {α : Sort u} (l : List Iv) (k : List (List Iv) → α) : α :=
  forceIvs l fun l' => k (l'.map fun v => [v])

/-- The whole run for one configuration with `r` free slots: build the library, search it. -/
noncomputable def searchCfg (p h L den : Nat) (tris : List Tri) (r : Nat) (ex : List (List Nat)) :
    Bool :=
  genK p h L tris [] fun lib =>
    forceIvs (rangesOf p h L) fun rg => search (Nat.div L den) ex r (rg.map fun v => [v]) lib

end J8
