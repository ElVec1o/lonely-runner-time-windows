/- J(8): kernel-side pieces for splitting a run (Init only).
(1) a Bool equality of libraries, so that the library of one configuration can be generated
piece by piece, each piece in its own declaration, and compared with a literal;
(2) a bounded version of the top-level scan, so that the search can be cut by top-level branch.
The soundness of both is in `J8/SplitSound.lean`. -/
import LRSpectrumFull.J8.Gen
set_option autoImplicit false

namespace J8

noncomputable def beqIvs (a : List Iv) : List Iv → Bool :=
  @List.rec Iv (fun _ => List Iv → Bool)
    (fun b => @List.casesOn Iv (fun _ => Bool) b true (fun _ _ => false))
    (fun v _ ih b => @List.casesOn Iv (fun _ => Bool) b false
      (fun w ws => ite' (Nat.beq v.a w.a && Nat.beq v.b w.b) (ih ws) false)) a

noncomputable def beqT (t u : T) : Bool :=
  Nat.beq t.i u.i && Nat.beq t.s u.s && Nat.beq t.m u.m && beqIvs t.iv u.iv

noncomputable def beqL (a : List T) : List T → Bool :=
  @List.rec T (fun _ => List T → Bool)
    (fun b => @List.casesOn T (fun _ => Bool) b true (fun _ _ => false))
    (fun t _ ih b => @List.casesOn T (fun _ => Bool) b false
      (fun u us => ite' (beqT t u) (ih us) false)) a

/-- Generate the piece belonging to the triples `ts` and compare it with the literal `lit`. -/
noncomputable def genEq (p h L : Nat) (ts : List Tri) (lit : List T) : Bool :=
  genK p h L ts [] fun l => beqL l lit

/-- The first `k` positions of `scan`.  At the end of the list it is the end value of `scan`;
after `k` positions it is `true`. -/
noncomputable def scanSeg (r fl : Nat) (U : List (List Iv)) (lens : List Nat) (M mask : Nat)
    (child : List T → List (List Iv) → Nat → Nat → Bool) (lib : List T) : Nat → Bool :=
  @List.rec T (fun _ => Nat → Bool) (fun _ => Nat.blt (Nat.mul r (capL (Nat.mul 2 fl) lens)) M)
    (fun t rest ih k =>
      @Nat.casesOn (fun _ => Bool) k true (fun k =>
        ite' (Nat.blt (Nat.mul r (capL (Nat.mul 2 t.s) lens)) M) true
          (ite' (ovl U t.iv)
            (frc (Nat.land mask t.m) fun nm =>
              ite' (Nat.beq nm 0) (ih k)
                (ite' (subK U t.iv fun U' => child rest U' t.i nm) (ih k) false))
            (ih k)))) lib

/-- `drop` without the equation compiler. -/
noncomputable def dropN (n : Nat) : List T → List T :=
  @Nat.rec (fun _ => List T → List T) (fun l => l)
    (fun _ ih l => @List.casesOn T (fun _ => List T) l [] (fun _ rest => ih rest)) n

/-- Top-level positions `a, ..., a+k-1` of the run with `m+2` free slots. -/
noncomputable def topSeg (p h L den : Nat) (lib : List T) (m : Nat) (ex : List (List Nat))
    (a k : Nat) : Bool :=
  forceIvs (rangesOf p h L) fun rg =>
    let U : List (List Iv) := rg.map fun v => [v]
    lensK U fun ls => frc (sumL ls) fun M =>
      ite' (Nat.beq M 0) (listed ex [])
        (scanSeg (Nat.succ (Nat.succ m)) (Nat.div L den) U ls M fullMask
          (fun rest U' i nm => node (Nat.div L den) ex (Nat.succ m) rest U' (i :: []) nm)
          (dropN a lib) k)

/-- The whole run on a literal library. -/
noncomputable def litRun (p h L den : Nat) (lib : List T) (r : Nat) (ex : List (List Nat)) :
    Bool :=
  forceIvs (rangesOf p h L) fun rg => search (Nat.div L den) ex r (rg.map fun v => [v]) lib

/-- One free slot, with the library generated only for the triples from position `k` on: the
earlier triples have `2 s < hull` and the last slot never uses them. -/
noncomputable def shortRun (p h L den : Nat) (tris : List Tri) (ex : List (List Nat)) (k : Nat) :
    Bool :=
  forceIvs (rangesOf p h L) fun rg =>
    let U : List (List Iv) := rg.map fun v => [v]
    lensK U fun ls => frc (sumL ls) fun M => frc (maxHull U) fun hl =>
      !(Nat.beq M 0) && Nat.blt (Nat.mul 2 (Nat.div L den)) hl &&
      (tris.take k).all (fun t => Nat.blt (Nat.mul 2 (Nat.div (Nat.mul L (Nat.sub t.c' t.c)) t.n)) hl) &&
      genK p h L (tris.drop k) [] fun lib =>
        lastSlot (Nat.div L den) ex U [] fullMask hl lib

/-- One configuration: pivot and half-pivot bit masks, number of free slots, step floor `1/den`,
scale, the triple list and the list of expected code sets. -/
structure Cf where
  p : Nat
  h : Nat
  r : Nat
  den : Nat
  L : Nat
  tris : List Tri
  ex : List (List Nat)

/-- The two facts that a configuration needs. -/
def CfOk (c : Cf) : Prop :=
  cfgOk c.p c.den c.L c.tris = true ∧
    (searchCfg c.p c.h c.L c.den c.tris c.r c.ex = true ∨
      (c.r = 1 ∧ ∃ k, shortRun c.p c.h c.L c.den c.tris c.ex k = true))

def AllCf : List Cf → Prop
  | [] => True
  | c :: l => CfOk c ∧ AllCf l

end J8
