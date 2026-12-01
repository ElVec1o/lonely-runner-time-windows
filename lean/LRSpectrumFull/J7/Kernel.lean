/- Kernel-friendly version of the J(k) checker.  NO imports (Init only), so that the generated
data modules load almost nothing.  Everything is written with bare recursors (no `brecOn`),
direct `Nat` operations (GMP accelerated in the kernel) and continuation passing, so that the
kernel always holds literals and fully built lists.  Soundness: `LRSpectrumFull.J7.Sound`. -/

set_option autoImplicit false

namespace LRSpectrumFull.J7

/-- `[an/ad, bn/bd]`. -/
structure Q where
  an : Nat
  ad : Nat
  bn : Nat
  bd : Nat

universe u

/-- Force a natural number to a literal before handing it on. -/
@[inline] noncomputable def frc {α : Sort u} (n : Nat) (k : Nat → α) : α :=
  @Nat.rec (fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

noncomputable def ite' {α : Sort u} (b : Bool) (x y : α) : α := @Bool.rec (fun _ => α) y x b

noncomputable def finK {α : Sort u} (pn pd qn qd : Nat) (no : α) (yes : Q → α) : α :=
  ite' (Nat.ble (Nat.mul pn qd) (Nat.mul qn pd)) (yes ⟨pn, pd, qn, qd⟩) no

/-- The piece of `i` in window `z`; `Nw = N * w`. -/
noncomputable def pieceK {α : Sort u} (N Nw z : Nat) (i : Q) (no : α) (yes : Q → α) : α :=
  frc (Nat.add (Nat.mul z N) 1) fun a =>
  frc (Nat.add a (Nat.sub N 2)) fun b =>
  ite' (Nat.ble (Nat.mul a i.ad) (Nat.mul i.an Nw))
    (ite' (Nat.ble (Nat.mul i.bn Nw) (Nat.mul b i.bd))
      (finK i.an i.ad i.bn i.bd no yes) (finK i.an i.ad b Nw no yes))
    (ite' (Nat.ble (Nat.mul i.bn Nw) (Nat.mul b i.bd))
      (finK a Nw i.bn i.bd no yes) (finK a Nw b Nw no yes))

/-- Prepend the pieces of `i` for the windows `lo + c - 1, …, lo` to `acc`. -/
noncomputable def zdown {α : Sort u} (N Nw lo : Nat) (i : Q) (k : List Q → α) (c : Nat) :
    List Q → α :=
  @Nat.rec (fun _ => List Q → α) (fun acc => k acc)
    (fun c ih acc => pieceK N Nw (Nat.add lo c) i (ih acc) (fun P => ih (P :: acc))) c

noncomputable def goodGo {α : Sort u} (N Nw w : Nat) (G : List Q) : (List Q → α) → α :=
  @List.rec Q (fun _ => (List Q → α) → α) (fun k => k [])
    (fun i _ ih k => ih fun rest =>
      frc (Nat.div (Nat.mul w i.an) i.ad) fun lo =>
      frc (Nat.sub (Nat.add (Nat.div (Nat.mul w i.bn) i.bd) 1) lo) fun cnt =>
      zdown N Nw lo i k cnt rest) G

/-- Good set of `w` inside `G`, handed to `k` as a fully built list. -/
noncomputable def goodK {α : Sort u} (N w : Nat) (G : List Q) (k : List Q → α) : α :=
  frc (Nat.mul N w) fun Nw => goodGo N Nw w G k

noncomputable def lnQ (i : Q) : Nat := Nat.sub (Nat.mul i.bn i.ad) (Nat.mul i.an i.bd)
noncomputable def ldQ (i : Q) : Nat := Nat.mul i.ad i.bd

noncomputable def longGo {α : Sort u} (G : List Q) (k : Q → α) : Q → α :=
  @List.rec Q (fun _ => Q → α) (fun I => k I)
    (fun J _ ih I => ite' (Nat.ble (Nat.mul (lnQ J) (ldQ I)) (Nat.mul (lnQ I) (ldQ J)))
      (ih I) (ih J)) G

noncomputable def longK {α : Sort u} (G : List Q) (no : α) (k : Q → α) : α :=
  @List.casesOn Q (fun _ => α) G no (fun I G => longGo G k I)

/-- Constants of the threshold for `s + 1` speeds: `thr = c1 * ld / (c2 * ln) + 1`. -/
noncomputable def c1 (N s : Nat) : Nat :=
  ite' (Nat.beq s 0) 2 (Nat.mul (Nat.mul 2 (Nat.add s 1)) (Nat.sub N 2))
noncomputable def c2 (N s : Nat) : Nat :=
  ite' (Nat.beq s 0) N (Nat.mul N (Nat.sub N (Nat.mul 2 (Nat.add s 1))))

noncomputable def thrK (a b : Nat) (i : Q) : Nat :=
  Nat.add (Nat.div (Nat.mul a (ldQ i)) (Nat.mul b (lnQ i))) 1

structure A where
  t : Nat
  q : Q

/-- Attach to every nondegenerate piece the least `w` at which it is long enough. -/
noncomputable def annot {α : Sort u} (a b : Nat) (G : List Q) : (List A → α) → α :=
  @List.rec Q (fun _ => (List A → α) → α) (fun k => k [])
    (fun i _ ih k => ih fun rest =>
      ite' (Nat.beq (lnQ i) 0) (k rest) (frc (thrK a b i) fun t => k (⟨t, i⟩ :: rest))) G

/-- Is the piece `P` long enough?  `x = c1`, `y = w * c2`. -/
noncomputable def bigK (x y : Nat) (P : Q) : Bool :=
  Nat.ble (Nat.add (Nat.mul x (ldQ P)) 1) (Nat.mul y (lnQ P))

/-- Windows `z, z+1, …` (`cnt` of them) of one parent; `r` if no hit. -/
noncomputable def zup (N Nw w x y : Nat) (i : Q) (r : Nat) (cnt : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => r)
    (fun _ ih z =>
      pieceK N Nw z i (frc (Nat.add z 1) ih)
        (fun P => ite' (bigK x y P)
          (Nat.succ (Nat.max (Nat.div (Nat.mul (Nat.sub (Nat.mul (Nat.add z 1) N) 1) P.bd)
            (Nat.mul N P.bn)) w))
          (frc (Nat.add z 1) ih))) cnt

noncomputable def scan (N Nw w x y : Nat) (l : List A) : Nat :=
  @List.rec A (fun _ => Nat) 0
    (fun e _ ih => ite' (Nat.ble e.t w)
      (frc (Nat.div (Nat.mul w e.q.an) e.q.ad) fun lo =>
       frc (Nat.sub (Nat.add (Nat.div (Nat.mul w e.q.bn) e.q.bd) 1) lo) fun cnt =>
       zup N Nw w x y e.q ih cnt lo)
      ih) l

/-- `0` = no long piece; otherwise the next `w` to treat.  `on` = static test, `tmin` = least
threshold of a parent, `x`, `b` the constants. -/
noncomputable def skipK (N x b tmin : Nat) (on : Bool) (l : List A) (w : Nat) : Nat :=
  ite' (on && Nat.ble tmin w)
    (frc (Nat.mul N w) fun Nw => frc (Nat.mul w b) fun y => scan N Nw w x y l) 0

noncomputable def loopK (hi : Nat) (skip : Nat → Nat) (child : Nat → Bool) (fuel : Nat) :
    Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun w => Nat.ble hi w)
    (fun _ ih w => ite' (Nat.ble hi w) true
      (@Nat.rec (fun _ => Bool) (ite' (child w) (frc (Nat.add w 1) ih) false)
        (fun m _ => ih (Nat.succ m)) (skip w))) fuel

/-- The loop over the smallest speed in `[lo, hi)`; `s + 1` further speeds; `J` longest piece. -/
noncomputable def rangeK (N s lo hi : Nat) (G : List Q) (J : Q) (child : Nat → Bool) : Bool :=
  frc (c1 N s) fun x => frc (c2 N s) fun b =>
  frc (thrK x b J) fun tmin =>
  annot x b G fun l =>
  loopK hi (skipK N x b tmin (Nat.ble (Nat.add (Nat.mul x N) 1) (Nat.mul b (Nat.sub N 2))) l)
    child (Nat.sub hi lo) lo

noncomputable def sortedK (N s wmin : Nat) (G : List Q) (child : Nat → Bool) : Bool :=
  longK G false fun J =>
    ite' (Nat.beq (lnQ J) 0) false
      (frc (thrK (c1 N (Nat.add s 1)) (c2 N (Nat.add s 1)) J) fun hi =>
        rangeK N s wmin hi G J child)

noncomputable def hasPtK (q : Nat) (G : List Q) : Bool :=
  @List.rec Q (fun _ => Bool) false
    (fun I _ ih => ite' (Nat.ble (Nat.mul I.an q) I.ad && Nat.ble I.bd (Nat.mul q I.bn)) true ih) G

/-- `lcm` of the `q ∈ [q, q+cnt)` with `1/q ∈ G`, starting from `acc`. -/
noncomputable def dstepK (G : List Q) (cnt : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ ih q acc => ite' (hasPtK q G)
      (frc (Nat.div (Nat.mul acc q) (Nat.gcd acc q)) fun a => frc (Nat.add q 1) fun q' => ih q' a)
      (frc (Nat.add q 1) fun q' => ih q' acc)) cnt

noncomputable def zany (N Nw : Nat) (i : Q) (r : Bool) (cnt : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => r)
    (fun _ ih z => pieceK N Nw z i (frc (Nat.add z 1) ih) (fun _ => true)) cnt

noncomputable def anyK (N w : Nat) (G : List Q) : Bool :=
  frc (Nat.mul N w) fun Nw =>
  @List.rec Q (fun _ => Bool) false
    (fun i _ ih =>
      frc (Nat.div (Nat.mul w i.an) i.ad) fun lo =>
      frc (Nat.sub (Nat.add (Nat.div (Nat.mul w i.bn) i.bd) 1) lo) fun cnt =>
      zany N Nw i ih cnt lo) G

noncomputable def multsK (f : Nat → Bool) (M cnt : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih j => ite' (frc (Nat.mul j M) f) (frc (Nat.add j 1) ih) false) cnt

noncomputable def leafK (N plo wmin : Nat) (G : List Q) : Bool :=
  longK G false fun J =>
    ite' (Nat.beq (lnQ J) 0) false
      (frc (thrK (c1 N 0) (c2 N 0) J) fun top =>
        ite' (Nat.ble top wmin) true
          (frc (dstepK G (Nat.sub (Nat.add N 1) plo) plo 1) fun M =>
            ite' (Nat.beq M 0) false
              (frc (Nat.div (Nat.sub (Nat.add wmin M) 1) M) fun a =>
               frc (Nat.sub (Nat.div (Nat.sub (Nat.add top M) 1) M) a) fun cnt =>
               multsK (fun w => anyK N w G) M cnt a)))

/-- `runK N plo r wmin G`: any `r` speeds `≥ wmin` leave a good point in `G`. -/
noncomputable def runK (N plo : Nat) (r : Nat) : Nat → List Q → Bool :=
  @Nat.rec (fun _ => Nat → List Q → Bool) (fun _ _ => false)
    (fun r ih wmin G =>
      @Nat.rec (fun _ => Bool) (leafK N plo wmin G)
        (fun s _ => sortedK N s wmin G (fun w => goodK N w G (ih w))) r) r

/-- Apply the good-set operation along a path of speeds. -/
noncomputable def pathK {α : Sort u} (N : Nat) (path : List Nat) : List Q → (List Q → α) → α :=
  @List.rec Nat (fun _ => List Q → (List Q → α) → α) (fun G k => k G)
    (fun w _ ih G k => goodK N w G (fun G' => ih G' k)) path

/-- Chunk: the node reached by `path` from `W`, `s + 2` speeds left, smallest speed in
`[lo, hi)`. -/
noncomputable def chunkK (N plo : Nat) (path : List Nat) (W : List Q) (s lo hi : Nat) : Bool :=
  pathK N path W fun G =>
    longK G false fun J =>
      rangeK N s lo hi G J (fun w => goodK N w G (runK N plo (Nat.add s 1) w))

/-- A whole subtree. -/
noncomputable def subK (N plo : Nat) (path : List Nat) (W : List Q) (r wmin : Nat) : Bool :=
  pathK N path W (runK N plo r wmin)

/-- The splitting node: its longest piece closes all speeds `≥ hi`. -/
noncomputable def guardK (N : Nat) (path : List Nat) (W : List Q) (s hi : Nat) : Bool :=
  pathK N path W fun G =>
    longK G false fun J =>
      ite' (Nat.beq (lnQ J) 0) false
        (Nat.ble (thrK (c1 N (Nat.add s 1)) (c2 N (Nat.add s 1)) J) hi)

noncomputable def windowK (k m : Nat) : List Q := [⟨1, m + k + 1, m + k, m * (m + k + 1)⟩]

end LRSpectrumFull.J7
