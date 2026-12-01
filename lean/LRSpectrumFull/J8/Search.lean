/- J(8): the kernel-side covering search (Init only).
Endpoints are scaled and shifted naturals.  The library is sorted by step (descending); "later in
canonical order" means "a suffix of the library".  `T.i` is a code of the data of the entry. -/
set_option autoImplicit false

namespace J8
structure Iv where
  a : Nat
  b : Nat

/-- A type: data code, scaled step, 2520-bit mask, one interval per hole `≥ 1`
(`⟨0,0⟩` when the hole is not in the class). -/
structure T where
  i : Nat
  s : Nat
  m : Nat
  iv : List Iv

universe u

noncomputable def frc {α : Sort u} (n : Nat) (k : Nat → α) : α :=
  @Nat.rec (fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

noncomputable def ite' {α : Sort u} (b : Bool) (x y : α) : α := @Bool.rec (fun _ => α) y x b

/-- Subtract `[l,h]` from a list of pieces; the result is handed on fully built. -/
noncomputable def sub1K {α : Sort u} (l h : Nat) (v : List Iv) : (List Iv → α) → α :=
  @List.rec Iv (fun _ => (List Iv → α) → α) (fun k => k [])
    (fun p _ ih k => ih fun rest =>
      ite' (Nat.ble h p.a || Nat.ble p.b l) (k (p :: rest))
        (ite' (Nat.ble l p.a)
          (ite' (Nat.ble p.b h) (k rest) (k (⟨h, p.b⟩ :: rest)))
          (ite' (Nat.ble p.b h) (k (⟨p.a, l⟩ :: rest)) (k (⟨p.a, l⟩ :: ⟨h, p.b⟩ :: rest))))) v

noncomputable def subK {α : Sort u} (U : List (List Iv)) : List Iv → (List (List Iv) → α) → α :=
  @List.rec (List Iv) (fun _ => List Iv → (List (List Iv) → α) → α) (fun _ k => k [])
    (fun v _ ih ivs k =>
      @List.casesOn Iv (fun _ => α) ivs (k [])
        (fun t ts => sub1K t.a t.b v fun v' => ih ts fun rest => k (v' :: rest))) U

noncomputable def lenOf (v : List Iv) : Nat :=
  @List.rec Iv (fun _ => Nat) 0 (fun p _ ih => Nat.add (Nat.sub p.b p.a) ih) v

/-- Per-hole uncovered lengths. -/
noncomputable def lensK {α : Sort u} (U : List (List Iv)) : (List Nat → α) → α :=
  @List.rec (List Iv) (fun _ => (List Nat → α) → α) (fun k => k [])
    (fun v _ ih k => frc (lenOf v) fun n => ih fun rest => k (n :: rest)) U

noncomputable def sumL (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 0 (fun n _ ih => Nat.add n ih) l

noncomputable def capL (d : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 0
    (fun n _ ih => Nat.add (ite' (Nat.ble n d) n d) ih) l

noncomputable def lastB (v : List Iv) : Nat → Nat :=
  @List.rec Iv (fun _ => Nat → Nat) (fun x => x) (fun p _ ih _ => ih p.b) v

noncomputable def hullOf (v : List Iv) : Nat :=
  @List.casesOn Iv (fun _ => Nat) v 0 (fun p ps => Nat.sub (lastB ps p.b) p.a)

noncomputable def maxHull (U : List (List Iv)) : Nat :=
  @List.rec (List Iv) (fun _ => Nat) 0
    (fun v _ ih => frc (hullOf v) fun h => ite' (Nat.ble h ih) ih h) U

noncomputable def ovl1 (l h : Nat) (v : List Iv) : Bool :=
  @List.rec Iv (fun _ => Bool) false
    (fun p _ ih => ite' (Nat.blt p.a h && Nat.blt l p.b && Nat.blt l h) true ih) v

noncomputable def ovl (U : List (List Iv)) : List Iv → Bool :=
  @List.rec (List Iv) (fun _ => List Iv → Bool) (fun _ => false)
    (fun v _ ih ivs => @List.casesOn Iv (fun _ => Bool) ivs false
      (fun t ts => ite' (ovl1 t.a t.b v) true (ih ts))) U

/-- Every nonempty piece list lies inside the interval of the type. -/
noncomputable def contains (U : List (List Iv)) : List Iv → Bool :=
  @List.rec (List Iv) (fun _ => List Iv → Bool) (fun _ => true)
    (fun v _ ih ivs => @List.casesOn Iv (fun _ => Bool) ivs false
      (fun t ts =>
        @List.casesOn Iv (fun _ => Bool) v (ih ts)
          (fun p ps => ite' (Nat.ble t.a p.a && Nat.ble (lastB ps p.b) t.b) (ih ts) false))) U

noncomputable def memN (x : Nat) (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) false (fun y _ ih => ite' (Nat.beq x y) true ih) l

noncomputable def subsetN (e set : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) true (fun x _ ih => ite' (memN x set) ih false) e

/-- Some listed family is contained in `set`. -/
noncomputable def listed (ex : List (List Nat)) (set : List Nat) : Bool :=
  @List.rec (List Nat) (fun _ => Bool) false (fun e _ ih => ite' (subsetN e set) true ih) ex

/-- Last free slot: every type with `2 s ≥ hull` that contains all remaining pieces. -/
noncomputable def lastSlot (fl : Nat) (ex : List (List Nat)) (U : List (List Iv)) (set : List Nat)
    (mask hl : Nat) (lib : List T) : Bool :=
  @List.rec T (fun _ => Bool) (Nat.blt (Nat.mul 2 fl) hl)
    (fun t _ ih =>
      ite' (Nat.blt (Nat.mul 2 t.s) hl) true
        (ite' (contains U t.iv)
          (ite' (Nat.beq (Nat.land mask t.m) 0) ih (ite' (listed ex (t.i :: set)) ih false))
          ih)) lib

/-- A node with `r ≥ 2` free slots; `child` treats a node with one slot less. -/
noncomputable def scan (r fl : Nat) (U : List (List Iv)) (lens : List Nat) (M mask : Nat)
    (child : List T → List (List Iv) → Nat → Nat → Bool) (lib : List T) : Bool :=
  @List.rec T (fun _ => Bool) (Nat.blt (Nat.mul r (capL (Nat.mul 2 fl) lens)) M)
    (fun t rest ih =>
      ite' (Nat.blt (Nat.mul r (capL (Nat.mul 2 t.s) lens)) M) true
        (ite' (ovl U t.iv)
          (frc (Nat.land mask t.m) fun nm =>
            ite' (Nat.beq nm 0) ih
              (ite' (subK U t.iv fun U' => child rest U' t.i nm) ih false))
          ih)) lib

/-- `node fl ex r lib U set mask`. -/
noncomputable def node (fl : Nat) (ex : List (List Nat)) (r : Nat) :
    List T → List (List Iv) → List Nat → Nat → Bool :=
  @Nat.rec (fun _ => List T → List (List Iv) → List Nat → Nat → Bool)
    (fun _ U set _ => lensK U fun ls => ite' (Nat.beq (sumL ls) 0) (listed ex set) true)
    (fun r ih lib U set mask => lensK U fun ls => frc (sumL ls) fun M =>
      ite' (Nat.beq M 0) (listed ex set)
        (@Nat.casesOn (fun _ => Bool) r
          (frc (maxHull U) fun hl => lastSlot fl ex U set mask hl lib)
          (fun _ => scan (Nat.succ r) fl U ls M mask
            (fun rest U' i nm => ih rest U' (i :: set) nm) lib))) r

noncomputable def fullMask : Nat := Nat.sub (Nat.pow 2 2520) 1

noncomputable def search (fl : Nat) (ex : List (List Nat)) (r : Nat) (U : List (List Iv))
    (lib : List T) : Bool :=
  node fl ex r lib U [] fullMask

end J8
