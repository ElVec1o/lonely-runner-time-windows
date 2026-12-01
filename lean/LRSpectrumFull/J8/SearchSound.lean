/- J(8): soundness of the kernel search (`node`).  Proof plan: the completeness notes (not shipped), sections 1-4. -/
import LRSpectrumFull.J8.Search
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace J8

/-! ### Direct forms of the continuation-passing functions -/

universe u

theorem frc_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : frc n k = k n := by
  cases n <;> rfl

@[simp] theorem ite'_true {α : Sort u} (x y : α) : ite' true x y = x := rfl
@[simp] theorem ite'_false {α : Sort u} (x y : α) : ite' false x y = y := rfl

/-- What is left of the piece `p` after removing `[l,h]`. -/
def cutP (l h : ℕ) (p : Iv) : List Iv :=
  if h ≤ p.a ∨ p.b ≤ l then [p]
  else if l ≤ p.a then (if p.b ≤ h then [] else [⟨h, p.b⟩])
  else if p.b ≤ h then [⟨p.a, l⟩] else [⟨p.a, l⟩, ⟨h, p.b⟩]

def sub1 (l h : ℕ) (v : List Iv) : List Iv := v.flatMap (cutP l h)

theorem sub1K_eq {α : Sort u} (l h : ℕ) (v : List Iv) (k : List Iv → α) :
    sub1K l h v k = k (sub1 l h v) := by
  induction v generalizing k with
  | nil => rfl
  | cons p v ih =>
    show sub1K l h v (fun rest => _) = _
    rw [ih]
    show _ = k (cutP l h p ++ sub1 l h v)
    unfold cutP
    by_cases h1 : h ≤ p.a ∨ p.b ≤ l
    · have : (Nat.ble h p.a || Nat.ble p.b l) = true := by
        simpa [Nat.ble_eq] using h1
      rw [this, if_pos h1]; rfl
    · have : (Nat.ble h p.a || Nat.ble p.b l) = false := by
        rw [Bool.eq_false_iff]; simpa [Nat.ble_eq] using h1
      rw [this, if_neg h1, ite'_false]
      by_cases h2 : l ≤ p.a
      · rw [show Nat.ble l p.a = true by simpa [Nat.ble_eq] using h2, if_pos h2, ite'_true]
        by_cases h3 : p.b ≤ h
        · rw [show Nat.ble p.b h = true by simpa [Nat.ble_eq] using h3, if_pos h3]; rfl
        · rw [show Nat.ble p.b h = false by rw [Bool.eq_false_iff]; simpa [Nat.ble_eq] using h3,
            if_neg h3]; rfl
      · rw [show Nat.ble l p.a = false by rw [Bool.eq_false_iff]; simpa [Nat.ble_eq] using h2,
          if_neg h2, ite'_false]
        by_cases h3 : p.b ≤ h
        · rw [show Nat.ble p.b h = true by simpa [Nat.ble_eq] using h3, if_pos h3]; rfl
        · rw [show Nat.ble p.b h = false by rw [Bool.eq_false_iff]; simpa [Nat.ble_eq] using h3,
            if_neg h3]; rfl

def subL : List (List Iv) → List Iv → List (List Iv)
  | v :: U, t :: ts => sub1 t.a t.b v :: subL U ts
  | _, _ => []

theorem subK_eq {α : Sort u} (U : List (List Iv)) (ivs : List Iv) (k : List (List Iv) → α) :
    subK U ivs k = k (subL U ivs) := by
  induction U generalizing ivs k with
  | nil => rfl
  | cons v U ih =>
    cases ivs with
    | nil => rfl
    | cons t ts =>
      show sub1K t.a t.b v (fun v' => subK U ts fun rest => k (v' :: rest)) = _
      rw [sub1K_eq, ih]; rfl

theorem subL_length (U : List (List Iv)) (ivs : List Iv) (h : ivs.length = U.length) :
    (subL U ivs).length = U.length := by
  induction U generalizing ivs with
  | nil => rfl
  | cons v U ih =>
    cases ivs with
    | nil => simp at h
    | cons t ts => simp [subL, ih ts (by simpa using h)]

theorem subL_getD (U : List (List Iv)) (ivs : List Iv) (h : ivs.length = U.length) (k : ℕ)
    (hk : k < U.length) :
    (subL U ivs).getD k [] = sub1 (ivs.getD k ⟨0, 0⟩).a (ivs.getD k ⟨0, 0⟩).b (U.getD k []) := by
  induction U generalizing ivs k with
  | nil => simp at hk
  | cons v U ih =>
    cases ivs with
    | nil => simp at h
    | cons t ts =>
      cases k with
      | zero => rfl
      | succ k => simpa [subL] using ih ts (by simpa using h) k (by simpa using hk)

def lenS (v : List Iv) : ℕ := (v.map fun p => p.b - p.a).sum

theorem lenOf_eq (v : List Iv) : lenOf v = lenS v := by
  induction v with
  | nil => rfl
  | cons p v ih => show (p.b - p.a) + lenOf v = _; rw [ih]; simp [lenS]

theorem lensK_eq {α : Sort u} (U : List (List Iv)) (k : List ℕ → α) :
    lensK U k = k (U.map lenS) := by
  induction U generalizing k with
  | nil => rfl
  | cons v U ih =>
    show frc (lenOf v) (fun n => lensK U fun rest => k (n :: rest)) = _
    rw [frc_eq, ih, lenOf_eq]; rfl

theorem sumL_eq (l : List ℕ) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih => show n + sumL l = _; rw [ih]; simp

theorem capL_eq (d : ℕ) (l : List ℕ) : capL d l = (l.map fun n => min n d).sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    show ite' (Nat.ble n d) n d + capL d l = _
    rw [ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases h : n ≤ d
    · rw [show Nat.ble n d = true by simpa [Nat.ble_eq] using h]; simp [h]
    · rw [show Nat.ble n d = false by rw [Bool.eq_false_iff]; simpa [Nat.ble_eq] using h]
      simp; omega

/-- Sum over a list as a sum over positions. -/
theorem sum_map_getD {α : Type} (l : List α) (f : α → ℕ) (d : α) :
    (l.map f).sum = ∑ k ∈ Finset.range l.length, f (l.getD k d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [add_comm]

/-! ### Overlap, containment, hull -/

theorem ovl1_of (l h : ℕ) (v : List Iv) (p : Iv) (hp : p ∈ v) (h1 : p.a < h) (h2 : l < p.b)
    (h3 : l < h) : ovl1 l h v = true := by
  induction v with
  | nil => simp at hp
  | cons q v ih =>
    show ite' (Nat.blt q.a h && Nat.blt l q.b && Nat.blt l h) true (ovl1 l h v) = true
    rcases List.mem_cons.1 hp with rfl | hp
    · have : (Nat.blt p.a h && Nat.blt l p.b && Nat.blt l h) = true := by
        simp [Nat.blt_eq, h1, h2, h3]
      rw [this]; rfl
    · cases (Nat.blt q.a h && Nat.blt l q.b && Nat.blt l h)
      · exact ih hp
      · rfl

theorem ovl_of (U : List (List Iv)) (ivs : List Iv) (h : ivs.length = U.length) (k : ℕ)
    (hk : k < U.length) (p : Iv) (hp : p ∈ U.getD k [])
    (h1 : p.a < (ivs.getD k ⟨0, 0⟩).b) (h2 : (ivs.getD k ⟨0, 0⟩).a < p.b)
    (h3 : (ivs.getD k ⟨0, 0⟩).a < (ivs.getD k ⟨0, 0⟩).b) : ovl U ivs = true := by
  induction U generalizing ivs k with
  | nil => simp at hk
  | cons v U ih =>
    cases ivs with
    | nil => simp at h
    | cons t ts =>
      show ite' (ovl1 t.a t.b v) true (ovl U ts) = true
      cases k with
      | zero =>
        simp only [List.getD_cons_zero] at hp h1 h2 h3
        rw [ovl1_of t.a t.b v p hp h1 h2 h3]; rfl
      | succ k =>
        simp only [List.getD_cons_succ] at hp h1 h2 h3
        cases ovl1 t.a t.b v
        · exact ih ts (by simpa using h) k (by simpa using hk) hp h1 h2 h3
        · rfl

theorem lastB_mem (p : Iv) (ps : List Iv) : ∃ q ∈ p :: ps, q.b = lastB ps p.b := by
  induction ps generalizing p with
  | nil => exact ⟨p, by simp, rfl⟩
  | cons r ps ih =>
    obtain ⟨q, hq, e⟩ := ih r
    exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem contains_of (U : List (List Iv)) (ivs : List Iv) (h : ivs.length = U.length)
    (H : ∀ k < U.length, ∀ p ps, U.getD k [] = p :: ps →
      (ivs.getD k ⟨0, 0⟩).a ≤ p.a ∧ lastB ps p.b ≤ (ivs.getD k ⟨0, 0⟩).b) :
    contains U ivs = true := by
  induction U generalizing ivs with
  | nil => rfl
  | cons v U ih =>
    cases ivs with
    | nil => simp at h
    | cons t ts =>
      have hrec : contains U ts = true := by
        refine ih ts (by simpa using h) (fun k hk p ps e => ?_)
        have := H (k + 1) (by simpa using hk) p ps (by simpa using e)
        simpa using this
      cases v with
      | nil => exact hrec
      | cons p ps =>
        have h0 := H 0 (by simp) p ps rfl
        simp only [List.getD_cons_zero] at h0
        show ite' (Nat.ble t.a p.a && Nat.ble (lastB ps p.b) t.b) (contains U ts) false = true
        have : (Nat.ble t.a p.a && Nat.ble (lastB ps p.b) t.b) = true := by
          simp [Nat.ble_eq, h0.1, h0.2]
        rw [this]; exact hrec

theorem maxHull_attained (U : List (List Iv)) :
    maxHull U = 0 ∨ ∃ k < U.length, hullOf (U.getD k []) = maxHull U := by
  induction U with
  | nil => left; rfl
  | cons v U ih =>
    have e : maxHull (v :: U)
        = ite' (Nat.ble (hullOf v) (maxHull U)) (maxHull U) (hullOf v) := by
      show frc (hullOf v) (fun h => ite' (Nat.ble h (maxHull U)) (maxHull U) h) = _
      rw [frc_eq]
    rw [e]
    cases Nat.ble (hullOf v) (maxHull U)
    · right; exact ⟨0, by simp, rfl⟩
    · rw [ite'_true]
      rcases ih with h0 | ⟨k, hk, hh⟩
      · left; exact h0
      · right; exact ⟨k + 1, by simpa using hk, by simpa using hh⟩

theorem listed_sound (ex : List (List ℕ)) (set : List ℕ) (h : listed ex set = true) :
    ∃ e ∈ ex, ∀ i ∈ e, i ∈ set := by
  have hmem : ∀ x : ℕ, ∀ l : List ℕ, memN x l = true → x ∈ l := by
    intro x l
    induction l with
    | nil => intro h; exact absurd (show false = true from h) Bool.false_ne_true
    | cons y l ih =>
      intro h
      replace h : ite' (Nat.beq x y) true (memN x l) = true := h
      cases hb : Nat.beq x y
      · rw [hb] at h; exact List.mem_cons_of_mem _ (ih h)
      · have : x = y := Nat.eq_of_beq_eq_true hb
        simp [this]
  have hsub : ∀ e : List ℕ, subsetN e set = true → ∀ i ∈ e, i ∈ set := by
    intro e
    induction e with
    | nil => simp
    | cons x e ih =>
      intro h i hi
      replace h : ite' (memN x set) (subsetN e set) false = true := h
      cases hb : memN x set
      · rw [hb] at h; exact absurd h Bool.false_ne_true
      · rw [hb] at h
        rcases List.mem_cons.1 hi with rfl | hi
        · exact hmem _ _ hb
        · exact ih h i hi
  induction ex with
  | nil => exact absurd (show false = true from h) Bool.false_ne_true
  | cons e ex ih =>
    replace h : ite' (subsetN e set) true (listed ex set) = true := h
    cases hb : subsetN e set
    · rw [hb] at h
      obtain ⟨e', he', H⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he', H⟩
    · exact ⟨e, by simp, hsub e hb⟩

/-! ### Piece lists and their cells -/

/-- Pieces are nondegenerate and pairwise disjoint. -/
def Good (v : List Iv) : Prop :=
  (∀ p ∈ v, p.a < p.b) ∧ v.Pairwise (fun p q => p.b ≤ q.a ∨ q.b ≤ p.a)

/-- The cell `w` (in coarse units) lies in a piece. -/
def InP (v : List Iv) (w : ℕ) : Prop := ∃ p ∈ v, p.a ≤ w ∧ w < p.b

theorem cutP_inside (l h : ℕ) (hlh : l ≤ h) (p q : Iv) (hp : p.a < p.b) (hq : q ∈ cutP l h p) :
    p.a ≤ q.a ∧ q.a < q.b ∧ q.b ≤ p.b := by
  unfold cutP at hq
  split_ifs at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals (try (rcases hq with rfl | rfl)) <;> (try subst hq) <;> (try dsimp only) <;> omega

theorem cutP_pairwise (l h : ℕ) (hlh : l ≤ h) (p : Iv) :
    (cutP l h p).Pairwise (fun p q => p.b ≤ q.a ∨ q.b ≤ p.a) := by
  unfold cutP
  split_ifs <;> simp [hlh]

theorem cutP_cells (l h w : ℕ) (hlh : l ≤ h) (p : Iv) :
    InP (cutP l h p) w ↔ (p.a ≤ w ∧ w < p.b) ∧ ¬ (l ≤ w ∧ w < h) := by
  unfold cutP InP
  split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
    false_and, exists_false, or_and_right, exists_or, false_iff] <;> omega

theorem Good_sub1 (l h : ℕ) (hlh : l ≤ h) (v : List Iv) (G : Good v) : Good (sub1 l h v) := by
  constructor
  · intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact (cutP_inside l h hlh p q (G.1 p hp) hq).2.1
  · refine List.pairwise_flatMap.2 ⟨fun p _ => cutP_pairwise l h hlh p, ?_⟩
    refine G.2.imp_of_mem (fun {p q} hp hq hpq x hx y hy => ?_)
    have a := cutP_inside l h hlh p x (G.1 p hp) hx
    have b := cutP_inside l h hlh q y (G.1 q hq) hy
    omega

theorem InP_sub1 (l h w : ℕ) (hlh : l ≤ h) (v : List Iv) :
    InP (sub1 l h v) w ↔ InP v w ∧ ¬ (l ≤ w ∧ w < h) := by
  constructor
  · rintro ⟨q, hq, hw⟩
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    have := (cutP_cells l h w hlh p).1 ⟨q, hq, hw⟩
    exact ⟨⟨p, hp, this.1⟩, this.2⟩
  · rintro ⟨⟨p, hp, hw⟩, hn⟩
    obtain ⟨q, hq, hw'⟩ := (cutP_cells l h w hlh p).2 ⟨hw, hn⟩
    exact ⟨q, List.mem_flatMap.2 ⟨p, hp, hq⟩, hw'⟩

/-- The fine cells (`K` per coarse unit) of a piece list. -/
def cells (K : ℕ) (v : List Iv) : Finset ℕ :=
  v.foldr (fun p s => Finset.Ico (K * p.a) (K * p.b) ∪ s) ∅

theorem mem_cells (K z : ℕ) (v : List Iv) :
    z ∈ cells K v ↔ ∃ p ∈ v, K * p.a ≤ z ∧ z < K * p.b := by
  induction v with
  | nil => simp [cells]
  | cons p v ih =>
    show z ∈ Finset.Ico (K * p.a) (K * p.b) ∪ cells K v ↔ _
    simp [ih]

theorem fine_iff (K a b z : ℕ) (hK : 0 < K) : (K * a ≤ z ∧ z < K * b) ↔ (a ≤ z / K ∧ z / K < b) := by
  rw [Nat.le_div_iff_mul_le hK, Nat.div_lt_iff_lt_mul hK, mul_comm a, mul_comm b]

theorem mem_cells' (K z : ℕ) (hK : 0 < K) (v : List Iv) : z ∈ cells K v ↔ InP v (z / K) := by
  rw [mem_cells]; unfold InP
  simp only [fine_iff _ _ _ _ hK]

theorem mem_cells_sub1 (K z l h : ℕ) (hK : 0 < K) (hlh : l ≤ h) (v : List Iv) :
    z ∈ cells K (sub1 l h v) ↔ z ∈ cells K v ∧ ¬ (K * l ≤ z ∧ z < K * h) := by
  rw [mem_cells' _ _ hK, mem_cells' _ _ hK, fine_iff _ _ _ _ hK, InP_sub1 _ _ _ hlh]

theorem card_cells (K : ℕ) (hK : 0 < K) (v : List Iv) (G : Good v) :
    (cells K v).card = K * lenS v := by
  induction v with
  | nil => simp [cells, lenS]
  | cons p v ih =>
    have Gv : Good v := ⟨fun q hq => G.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.1 G.2).2⟩
    have hd : Disjoint (Finset.Ico (K * p.a) (K * p.b)) (cells K v) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      rw [Finset.mem_Ico, fine_iff _ _ _ _ hK] at hz
      rw [mem_cells' _ _ hK] at hz'
      obtain ⟨q, hq, hw⟩ := hz'
      have := (List.pairwise_cons.1 G.2).1 q hq
      omega
    show (Finset.Ico (K * p.a) (K * p.b) ∪ cells K v).card = _
    rw [Finset.card_union_of_disjoint hd, ih Gv, Nat.card_Ico, ← Nat.mul_sub]
    simp [lenS, mul_add]

/-! ### The covering problem in cells -/

/-- The members of a cover, in fine units: step, one cell interval per hole, data code. -/
structure Fam (ι : Type) where
  S : Finset ι
  s : ι → ℕ
  lo : ι → ℕ → ℕ
  hi : ι → ℕ → ℕ
  code : ι → ℕ

variable {ι : Type}

def Fam.I (F : Fam ι) (m : ι) (k : ℕ) : Finset ℕ := Finset.Ico (F.lo m k) (F.hi m k)

/-- The entry `t` represents the member `m`. -/
structure Rep (F : Fam ι) (n K nbar : ℕ) (m : ι) (t : T) : Prop where
  step : F.s m = K * t.s
  code : t.i = F.code m
  mask : t.m.testBit nbar = true
  lo : ∀ k < n, F.lo m k = K * (t.iv.getD k ⟨0, 0⟩).a
  hi : ∀ k < n, F.hi m k = K * (t.iv.getD k ⟨0, 0⟩).b

/-- Well-formed library entry. -/
def WfT (n fl : ℕ) (t : T) : Prop :=
  fl ≤ t.s ∧ t.iv.length = n ∧ ∀ v ∈ t.iv, v.a ≤ v.b

structure Prob (F : Fam ι) (n K : ℕ) (need : ℕ → Finset ℕ) : Prop where
  Kpos : 0 < K
  len : ∀ m ∈ F.S, ∀ k < n, F.hi m k - F.lo m k ≤ 2 * F.s m
  cover : ∀ k < n, ∀ z ∈ need k, ∃ m ∈ F.S, z ∈ F.I m k
  rmin : ∀ m ∈ F.S, ∃ k < n, ∃ z ∈ need k, z ∈ F.I m k ∧ ∀ m' ∈ F.S, m' ≠ m → z ∉ F.I m' k

/-- The piece lists describe the cells not covered by the chosen members `S \ Rm`. -/
structure Inv (F : Fam ι) (n K : ℕ) (need : ℕ → Finset ℕ) (Rm : Finset ι) (U : List (List Iv)) :
    Prop where
  len : U.length = n
  good : ∀ k < n, Good (U.getD k [])
  mem : ∀ k < n, ∀ z, z ∈ cells K (U.getD k []) ↔
    z ∈ need k ∧ ∀ m ∈ F.S, m ∉ Rm → z ∉ F.I m k

/-- Capacity bound: if every remaining member has step at most `K * σ`, then `M ≤ |Rm| cap(σ)`. -/
theorem cap_bound {F : Fam ι} {n K : ℕ} {need : ℕ → Finset ℕ} (P : Prob F n K need)
    {Rm : Finset ι} (hRm : Rm ⊆ F.S) {U : List (List Iv)} (V : Inv F n K need Rm U)
    (σ : ℕ) (hσ : ∀ m ∈ Rm, F.s m ≤ K * σ) :
    (U.map lenS).sum ≤ Rm.card * capL (2 * σ) (U.map lenS) := by
  classical
  rw [capL_eq, List.map_map, sum_map_getD U lenS [],
    sum_map_getD U ((fun x => min x (2 * σ)) ∘ lenS) [], V.len]
  refine Nat.le_of_mul_le_mul_left ?_ P.Kpos
  have h1 : ∀ k ∈ Finset.range n, K * lenS (U.getD k [])
      ≤ ∑ m ∈ Rm, K * min (lenS (U.getD k [])) (2 * σ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← card_cells K P.Kpos _ (V.good k hk)]
    have hsub : cells K (U.getD k []) ⊆ Rm.biUnion (fun m => cells K (U.getD k []) ∩ F.I m k) := by
      intro z hz
      have hz' := (V.mem k hk z).1 hz
      obtain ⟨m, hm, hzm⟩ := P.cover k hk z hz'.1
      rw [Finset.mem_biUnion]
      by_cases hR : m ∈ Rm
      · exact ⟨m, hR, Finset.mem_inter.2 ⟨hz, hzm⟩⟩
      · exact absurd hzm (hz'.2 m hm hR)
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [← Nat.mul_min_mul_left]
    refine le_min ?_ ?_
    · rw [← card_cells K P.Kpos _ (V.good k hk)]
      exact Finset.card_le_card Finset.inter_subset_left
    · refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      unfold Fam.I
      rw [Nat.card_Ico]
      refine (P.len m (hRm hm) k hk).trans ?_
      have := hσ m hm
      calc 2 * F.s m ≤ 2 * (K * σ) := by omega
        _ = K * (2 * σ) := by ring
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
  simp only [Function.comp_def]
  ring

/-- What the search establishes. -/
def Concl (F : Fam ι) (low : ℕ) (ex : List (List ℕ)) : Prop :=
  ∃ e ∈ ex, ∀ i ∈ e, ∃ m ∈ F.S, F.code m = i ∧ low ≤ F.s m

/-- Hypotheses of a node state, apart from the library suffix. -/
structure State (F : Fam ι) (n K fl nbar : ℕ) (need : ℕ → Finset ℕ) (rep : ι → T)
    (lib : List T) (Rm : Finset ι) (U : List (List Iv)) (set : List ℕ) (mask : ℕ) : Prop where
  sub : Rm ⊆ F.S
  inv : Inv F n K need Rm U
  repr : ∀ m ∈ Rm, (rep m ∈ lib ∧ Rep F n K nbar m (rep m)) ∨ F.s m < K * fl
  sorted : lib.Pairwise (fun a b => b.s ≤ a.s)
  wf : ∀ t ∈ lib, WfT n fl t
  set_ok : ∀ i ∈ set, ∃ m ∈ F.S, F.code m = i ∧ K * fl ≤ F.s m
  mask_ok : mask.testBit nbar = true

theorem State.tail {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ} {rep : ι → T}
    {t : T} {lib : List T} {Rm : Finset ι} {U : List (List Iv)} {set : List ℕ} {mask : ℕ}
    (h : State F n K fl nbar need rep (t :: lib) Rm U set mask)
    (hne : ∀ m ∈ Rm, ¬ Rep F n K nbar m t) :
    State F n K fl nbar need rep lib Rm U set mask where
  sub := h.sub
  inv := h.inv
  repr := fun m hm => by
    rcases h.repr m hm with ⟨h1, h2⟩ | h1
    · rcases List.mem_cons.1 h1 with e | h1
      · exact absurd (e ▸ h2) (hne m hm)
      · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  sorted := (List.pairwise_cons.1 h.sorted).2
  wf := fun t ht => h.wf t (List.mem_cons_of_mem _ ht)
  set_ok := h.set_ok
  mask_ok := h.mask_ok

/-- Under the head `t`, every remaining member has step at most that of `t`. -/
theorem State.step_le {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ} {rep : ι → T}
    {t : T} {lib : List T} {Rm : Finset ι} {U : List (List Iv)} {set : List ℕ} {mask : ℕ}
    (h : State F n K fl nbar need rep (t :: lib) Rm U set mask) :
    ∀ m ∈ Rm, F.s m ≤ K * t.s := by
  intro m hm
  rcases h.repr m hm with ⟨h1, h2⟩ | h1
  · rw [h2.step]
    apply Nat.mul_le_mul_left
    rcases List.mem_cons.1 h1 with e | h1
    · rw [e]
    · exact (List.pairwise_cons.1 h.sorted).1 _ h1
  · exact h1.le.trans (Nat.mul_le_mul_left _ (h.wf t (by simp)).1)

/-- If nothing is left uncovered, no member remains. -/
theorem none_left {F : Fam ι} {n K : ℕ} {need : ℕ → Finset ℕ} (P : Prob F n K need)
    {Rm : Finset ι} (hRm : Rm ⊆ F.S) {U : List (List Iv)} (V : Inv F n K need Rm U)
    (hM : (U.map lenS).sum = 0) : Rm = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  obtain ⟨k, hk, z, hz, _, hpriv⟩ := P.rmin m (hRm hm)
  have hzU : z ∈ cells K (U.getD k []) := by
    refine (V.mem k hk z).2 ⟨hz, fun m' hm' hn => hpriv m' hm' ?_⟩
    rintro rfl; exact hn hm
  have h0 : lenS (U.getD k []) = 0 := by
    have hkU : k < U.length := by rw [V.len]; exact hk
    have hmem : lenS (U.getD k []) ∈ U.map lenS := by
      rw [List.getD_eq_getElem _ _ hkU]
      exact List.mem_map_of_mem (List.getElem_mem _)
    exact List.sum_eq_zero_iff.1 hM _ hmem
  have := Finset.card_pos.2 ⟨z, hzU⟩
  rw [card_cells K P.Kpos _ (V.good k hk), h0] at this
  simp at this

/-- If something is left uncovered, a member remains. -/
theorem some_left {F : Fam ι} {n K : ℕ} {need : ℕ → Finset ℕ} (P : Prob F n K need)
    {Rm : Finset ι} {U : List (List Iv)} (V : Inv F n K need Rm U)
    (hM : (U.map lenS).sum ≠ 0) : Rm.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hR
  apply hM
  rw [List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hkU, rfl⟩ := List.mem_iff_getElem.1 hv
  have hk : k < n := by rw [← V.len]; exact hkU
  rw [← List.getD_eq_getElem U [] hkU]
  by_contra hne
  have hpos : 0 < (cells K (U.getD k [])).card := by
    rw [card_cells K P.Kpos _ (V.good k hk)]
    exact Nat.mul_pos P.Kpos (Nat.pos_of_ne_zero hne)
  obtain ⟨z, hz⟩ := Finset.card_pos.1 hpos
  have hz' := (V.mem k hk z).1 hz
  obtain ⟨m, hm, hzm⟩ := P.cover k hk z hz'.1
  exact hz'.2 m hm (by simp [hR]) hzm

/-- The exit `M = 0`. -/
theorem exit_zero {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ} (P : Prob F n K need)
    {rep : ι → T} {lib : List T} {Rm : Finset ι} {U : List (List Iv)} {set : List ℕ} {mask : ℕ}
    (h : State F n K fl nbar need rep lib Rm U set mask) {ex : List (List ℕ)}
    (hl : listed ex set = true) : Concl F (K * fl) ex := by
  obtain ⟨e, he, H⟩ := listed_sound ex set hl
  exact ⟨e, he, fun i hi => h.set_ok i (H i hi)⟩

/-- Choosing the member represented by the head gives a state for the child. -/
theorem State.child [DecidableEq ι] {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ}
    (P : Prob F n K need) {rep : ι → T} {t : T} {lib : List T} {Rm : Finset ι}
    {U : List (List Iv)} {set : List ℕ} {mask : ℕ}
    (h : State F n K fl nbar need rep (t :: lib) Rm U set mask)
    {m : ι} (hm : m ∈ Rm) (R : Rep F n K nbar m t) :
    State F n K fl nbar need rep lib (Rm.erase m) (subL U t.iv) (t.i :: set)
      (Nat.land mask t.m) := by
  have wt := h.wf t (by simp)
  have hlen : t.iv.length = U.length := by rw [wt.2.1, h.inv.len]
  have hab : ∀ k < n, (t.iv.getD k ⟨0, 0⟩).a ≤ (t.iv.getD k ⟨0, 0⟩).b := by
    intro k hk
    have hk' : k < t.iv.length := by rw [wt.2.1]; exact hk
    rw [List.getD_eq_getElem _ _ hk']
    exact wt.2.2 _ (List.getElem_mem _)
  refine ⟨(Finset.erase_subset _ _).trans h.sub, ⟨?_, ?_, ?_⟩, ?_,
    (List.pairwise_cons.1 h.sorted).2, fun t ht => h.wf t (List.mem_cons_of_mem _ ht), ?_, ?_⟩
  · rw [subL_length _ _ hlen, h.inv.len]
  · intro k hk
    rw [subL_getD _ _ hlen k (by rw [h.inv.len]; exact hk)]
    exact Good_sub1 _ _ (hab k hk) _ (h.inv.good k hk)
  · intro k hk z
    rw [subL_getD _ _ hlen k (by rw [h.inv.len]; exact hk),
      mem_cells_sub1 K z _ _ P.Kpos (hab k hk), h.inv.mem k hk z]
    have hI : z ∈ F.I m k ↔
        (K * (t.iv.getD k ⟨0, 0⟩).a ≤ z ∧ z < K * (t.iv.getD k ⟨0, 0⟩).b) := by
      unfold Fam.I; rw [Finset.mem_Ico, R.lo k hk, R.hi k hk]
    rw [← hI]
    constructor
    · rintro ⟨⟨hz, H⟩, hn⟩
      refine ⟨hz, fun m' hm' hn' => ?_⟩
      by_cases e : m' = m
      · rw [e]; exact hn
      · exact H m' hm' (fun hc => hn' (Finset.mem_erase.2 ⟨e, hc⟩))
    · rintro ⟨hz, H⟩
      exact ⟨⟨hz, fun m' hm' hn' => H m' hm' (fun hc => hn' (Finset.mem_of_mem_erase hc))⟩,
        H m (h.sub hm) (Finset.notMem_erase _ _)⟩
  · intro m' hm'
    obtain ⟨hne, hm'R⟩ := Finset.mem_erase.1 hm'
    rcases h.repr m' hm'R with ⟨h1, h2⟩ | h1
    · rcases List.mem_cons.1 h1 with e | h1
      · exfalso
        obtain ⟨k, hk, z, _, hzm, hpriv⟩ := P.rmin m (h.sub hm)
        apply hpriv m' (h.sub hm'R) hne
        have h2' : Rep F n K nbar m' t := e ▸ h2
        unfold Fam.I at hzm ⊢
        rw [h2'.lo k hk, h2'.hi k hk, ← R.lo k hk, ← R.hi k hk]
        exact hzm
      · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨m, h.sub hm, R.code.symm, ?_⟩
      rw [R.step]; exact Nat.mul_le_mul_left _ wt.1
    · exact h.set_ok i hi
  · change (mask &&& t.m).testBit nbar = true
    rw [Nat.testBit_and, h.mask_ok, R.mask]; rfl

theorem land_beq_false {mask tm nbar : ℕ} (h1 : mask.testBit nbar = true)
    (h2 : tm.testBit nbar = true) : Nat.beq (Nat.land mask tm) 0 = false := by
  rw [Bool.eq_false_iff]
  intro h
  have e : mask &&& tm = 0 := Nat.eq_of_beq_eq_true h
  have : (mask &&& tm).testBit nbar = true := by rw [Nat.testBit_and, h1, h2]; rfl
  rw [e, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

theorem blt_false_of {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; rw [Ne, Nat.blt_eq]; omega

/-- The private cell of a remaining member is an uncovered cell: the overlap filter keeps it. -/
theorem overlap_rep {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ} (P : Prob F n K need)
    {rep : ι → T} {t : T} {lib : List T} {Rm : Finset ι} {U : List (List Iv)} {set : List ℕ}
    {mask : ℕ} (h : State F n K fl nbar need rep (t :: lib) Rm U set mask)
    {m : ι} (hm : m ∈ Rm) (R : Rep F n K nbar m t) : ovl U t.iv = true := by
  have wt := h.wf t (by simp)
  have hlen : t.iv.length = U.length := by rw [wt.2.1, h.inv.len]
  obtain ⟨k, hk, z, hz, hzm, hpriv⟩ := P.rmin m (h.sub hm)
  have hzU : z ∈ cells K (U.getD k []) := by
    refine (h.inv.mem k hk z).2 ⟨hz, fun m' hm' hn => hpriv m' hm' ?_⟩
    rintro rfl; exact hn hm
  rw [mem_cells' _ _ P.Kpos] at hzU
  obtain ⟨p, hp, hw⟩ := hzU
  unfold Fam.I at hzm
  rw [Finset.mem_Ico, R.lo k hk, R.hi k hk, fine_iff _ _ _ _ P.Kpos] at hzm
  exact ovl_of U t.iv hlen k (by rw [h.inv.len]; exact hk) p hp (by omega) (by omega) (by omega)

/-- A node with at least two free slots. -/
theorem scan_sound [DecidableEq ι] {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ}
    (P : Prob F n K need) {rep : ι → T} {ex : List (List ℕ)} (r : ℕ)
    (child : List T → List (List Iv) → ℕ → ℕ → Bool)
    (U : List (List Iv)) (set : List ℕ) (mask : ℕ)
    (hchild : ∀ (lib : List T) (U' : List (List Iv)) (i nm : ℕ) (Rm : Finset ι),
      Rm.card + 1 ≤ r → State F n K fl nbar need rep lib Rm U' (i :: set) nm →
      child lib U' i nm = true → Concl F (K * fl) ex)
    (Rm : Finset ι) (hR : Rm.card ≤ r) (hM : (U.map lenS).sum ≠ 0) (lib : List T)
    (h : State F n K fl nbar need rep lib Rm U set mask)
    (hs : scan r fl U (U.map lenS) (U.map lenS).sum mask child lib = true) :
    Concl F (K * fl) ex := by
  have capb : ∀ σ, (∀ m ∈ Rm, F.s m ≤ K * σ) →
      (U.map lenS).sum ≤ r * capL (2 * σ) (U.map lenS) := fun σ hσ =>
    (cap_bound P h.sub h.inv σ hσ).trans (Nat.mul_le_mul_right _ hR)
  induction lib with
  | nil =>
    exfalso
    replace hs : Nat.blt (r * capL (2 * fl) (U.map lenS)) (U.map lenS).sum = true := hs
    rw [Nat.blt_eq] at hs
    have := capb fl (fun m hm => by
      rcases h.repr m hm with ⟨h1, _⟩ | h1
      · simp at h1
      · exact h1.le)
    omega
  | cons t lib ih =>
    have c2 := capb t.s h.step_le
    replace hs : ite' (Nat.blt (r * capL (2 * t.s) (U.map lenS)) (U.map lenS).sum) true
        (ite' (ovl U t.iv)
          (frc (Nat.land mask t.m) fun nm =>
            ite' (Nat.beq nm 0) (scan r fl U (U.map lenS) (U.map lenS).sum mask child lib)
              (ite' (subK U t.iv fun U' => child lib U' t.i nm)
                (scan r fl U (U.map lenS) (U.map lenS).sum mask child lib) false))
          (scan r fl U (U.map lenS) (U.map lenS).sum mask child lib)) = true := hs
    rw [blt_false_of c2, ite'_false, frc_eq, subK_eq] at hs
    by_cases hex : ∃ m ∈ Rm, Rep F n K nbar m t
    · obtain ⟨m, hm, R⟩ := hex
      rw [overlap_rep P h hm R, ite'_true, land_beq_false h.mask_ok R.mask, ite'_false] at hs
      have hc : child lib (subL U t.iv) t.i (Nat.land mask t.m) = true := by
        cases hb : child lib (subL U t.iv) t.i (Nat.land mask t.m)
        · rw [hb] at hs; exact absurd hs Bool.false_ne_true
        · rfl
      refine hchild lib _ _ _ (Rm.erase m) ?_ (h.child P hm R) hc
      have := Finset.card_erase_add_one hm
      omega
    · push Not at hex
      have ht := h.tail hex
      refine ih ht ?_
      cases hb : scan r fl U (U.map lenS) (U.map lenS).sum mask child lib
      · exfalso
        rw [hb] at hs
        cases h1 : ovl U t.iv
        · rw [h1] at hs; exact Bool.false_ne_true hs
        · rw [h1, ite'_true] at hs
          cases h2 : Nat.beq (Nat.land mask t.m) 0
          · rw [h2, ite'_false] at hs
            cases h3 : child lib (subL U t.iv) t.i (Nat.land mask t.m)
            · rw [h3] at hs; exact Bool.false_ne_true hs
            · rw [h3] at hs; exact Bool.false_ne_true hs
          · rw [h2] at hs; exact Bool.false_ne_true hs
      · rfl

/-- The last free slot. -/
theorem lastSlot_sound {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ}
    (P : Prob F n K need) {rep : ι → T} {ex : List (List ℕ)}
    (U : List (List Iv)) (set : List ℕ) (mask : ℕ)
    (m : ι) (lib : List T) (h : State F n K fl nbar need rep lib {m} U set mask)
    (hs : lastSlot fl ex U set mask (maxHull U) lib = true) : Concl F (K * fl) ex := by
  have hm : m ∈ ({m} : Finset ι) := Finset.mem_singleton_self m
  have hmS : m ∈ F.S := h.sub hm
  -- `m` covers every uncovered cell
  have covm : ∀ k < n, ∀ z, z ∈ cells K (U.getD k []) → z ∈ F.I m k := by
    intro k hk z hz
    have hz' := (h.inv.mem k hk z).1 hz
    obtain ⟨m', hm', hzm⟩ := P.cover k hk z hz'.1
    by_cases e : m' = m
    · exact e ▸ hzm
    · exact absurd hzm (hz'.2 m' hm' (by simpa using e))
  have ends : ∀ k < n, ∀ p ps, U.getD k [] = p :: ps →
      F.lo m k ≤ K * p.a ∧ K * lastB ps p.b ≤ F.hi m k := by
    intro k hk p ps e
    have G := h.inv.good k hk
    have hp : p ∈ U.getD k [] := by rw [e]; simp
    obtain ⟨q, hq, hqb⟩ := lastB_mem p ps
    rw [← e] at hq
    have hpg := G.1 p hp
    have hqg := G.1 q hq
    have c1 : K * p.a ∈ cells K (U.getD k []) := by
      rw [mem_cells' _ _ P.Kpos, Nat.mul_div_cancel_left _ P.Kpos]
      exact ⟨p, hp, le_rfl, hpg⟩
    have c2 : K * q.b - 1 ∈ cells K (U.getD k []) := by
      rw [mem_cells]
      refine ⟨q, hq, ?_, ?_⟩
      · have : K * (q.a + 1) ≤ K * q.b := Nat.mul_le_mul_left _ hqg
        rw [Nat.mul_add] at this
        have := P.Kpos
        omega
      · have : 0 < K * q.b := Nat.mul_pos P.Kpos (by omega)
        omega
    have h1 := covm k hk _ c1
    have h2 := covm k hk _ c2
    unfold Fam.I at h1 h2
    rw [Finset.mem_Ico] at h1 h2
    refine ⟨h1.1, ?_⟩
    rw [← hqb]
    have : 0 < K * q.b := Nat.mul_pos P.Kpos (by omega)
    omega
  have hull : K * maxHull U ≤ 2 * F.s m := by
    rcases maxHull_attained U with h0 | ⟨k, hkU, hh⟩
    · rw [h0]; simp
    · have hk : k < n := by rw [← h.inv.len]; exact hkU
      rw [← hh]
      cases e : U.getD k [] with
      | nil => simp [hullOf]
      | cons p ps =>
        have := ends k hk p ps e
        have l := P.len m hmS k hk
        show K * (lastB ps p.b - p.a) ≤ _
        rw [Nat.mul_sub]
        omega
  induction lib with
  | nil =>
    exfalso
    replace hs : Nat.blt (2 * fl) (maxHull U) = true := hs
    rw [Nat.blt_eq] at hs
    rcases h.repr m hm with ⟨h1, _⟩ | h1
    · simp at h1
    · have h2 : K * (2 * fl + 1) ≤ K * maxHull U := Nat.mul_le_mul_left _ hs
      rw [Nat.mul_add, Nat.mul_left_comm] at h2
      have := P.Kpos
      omega
  | cons t lib ih =>
    replace hs : ite' (Nat.blt (2 * t.s) (maxHull U)) true
        (ite' (contains U t.iv)
          (ite' (Nat.beq (Nat.land mask t.m) 0) (lastSlot fl ex U set mask (maxHull U) lib)
            (ite' (listed ex (t.i :: set)) (lastSlot fl ex U set mask (maxHull U) lib) false))
          (lastSlot fl ex U set mask (maxHull U) lib)) = true := hs
    have c2 : Nat.blt (2 * t.s) (maxHull U) = false := by
      refine blt_false_of ?_
      have h1 := h.step_le m hm
      refine Nat.le_of_mul_le_mul_left (c := K) ?_ P.Kpos
      rw [Nat.mul_left_comm]
      omega
    rw [c2, ite'_false] at hs
    by_cases R : Rep F n K nbar m t
    · have wt := h.wf t (by simp)
      have hlen : t.iv.length = U.length := by rw [wt.2.1, h.inv.len]
      have hc : contains U t.iv = true := by
        refine contains_of U t.iv hlen (fun k hkU p ps e => ?_)
        have hk : k < n := by rw [← h.inv.len]; exact hkU
        have := ends k hk p ps e
        rw [R.lo k hk, R.hi k hk] at this
        exact ⟨Nat.le_of_mul_le_mul_left this.1 P.Kpos, Nat.le_of_mul_le_mul_left this.2 P.Kpos⟩
      rw [hc, ite'_true, land_beq_false h.mask_ok R.mask, ite'_false] at hs
      have hl : listed ex (t.i :: set) = true := by
        cases hb : listed ex (t.i :: set)
        · rw [hb] at hs; exact absurd hs Bool.false_ne_true
        · rfl
      obtain ⟨e, he, H⟩ := listed_sound _ _ hl
      refine ⟨e, he, fun i hi => ?_⟩
      rcases List.mem_cons.1 (H i hi) with rfl | hi'
      · refine ⟨m, hmS, R.code.symm, ?_⟩
        rw [R.step]; exact Nat.mul_le_mul_left _ wt.1
      · exact h.set_ok i hi'
    · have ht := h.tail (fun m' hm' => by rw [Finset.mem_singleton.1 hm']; exact R)
      refine ih ht ?_
      cases hb : lastSlot fl ex U set mask (maxHull U) lib
      · exfalso
        rw [hb] at hs
        cases h1 : contains U t.iv
        · rw [h1] at hs; exact Bool.false_ne_true hs
        · rw [h1, ite'_true] at hs
          cases h2 : Nat.beq (Nat.land mask t.m) 0
          · rw [h2, ite'_false] at hs
            cases h3 : listed ex (t.i :: set)
            · rw [h3] at hs; exact Bool.false_ne_true hs
            · rw [h3] at hs; exact Bool.false_ne_true hs
          · rw [h2] at hs; exact Bool.false_ne_true hs
      · rfl

/-- **Soundness of a node.** -/
theorem node_sound [DecidableEq ι] {F : Fam ι} {n K fl nbar : ℕ} {need : ℕ → Finset ℕ}
    (P : Prob F n K need) {rep : ι → T} {ex : List (List ℕ)} (r : ℕ) :
    ∀ (lib : List T) (U : List (List Iv)) (set : List ℕ) (mask : ℕ) (Rm : Finset ι),
      Rm.card ≤ r → State F n K fl nbar need rep lib Rm U set mask →
      node fl ex r lib U set mask = true → Concl F (K * fl) ex := by
  induction r with
  | zero =>
    intro lib U set mask Rm hR h hs
    have hRm : Rm = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hR)
    replace hs : lensK U (fun ls => ite' (Nat.beq (sumL ls) 0) (listed ex set) true) = true := hs
    rw [lensK_eq, sumL_eq] at hs
    by_cases hM : (U.map lenS).sum = 0
    · rw [hM] at hs
      exact exit_zero P h hs
    · exact absurd (some_left P h.inv hM) (by simp [hRm])
  | succ r ih =>
    intro lib U set mask Rm hR h hs
    replace hs : lensK U (fun ls => frc (sumL ls) fun M =>
        ite' (Nat.beq M 0) (listed ex set)
          (@Nat.casesOn (fun _ => Bool) r
            (frc (maxHull U) fun hl => lastSlot fl ex U set mask hl lib)
            (fun _ => scan (Nat.succ r) fl U ls M mask
              (fun rest U' i nm => node fl ex r rest U' (i :: set) nm) lib))) = true := hs
    rw [lensK_eq, frc_eq, sumL_eq] at hs
    by_cases hM : (U.map lenS).sum = 0
    · rw [show Nat.beq (U.map lenS).sum 0 = true by rw [hM]; rfl, ite'_true] at hs
      exact exit_zero P h hs
    · have hne := some_left P h.inv hM
      rw [show Nat.beq (U.map lenS).sum 0 = false by
        rw [Bool.eq_false_iff]; intro hc; exact hM (Nat.eq_of_beq_eq_true hc), ite'_false] at hs
      cases r with
      | zero =>
        have h1 : Rm.card = 1 := by
          have := Finset.card_pos.2 hne
          omega
        obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h1
        replace hs : frc (maxHull U) (fun hl => lastSlot fl ex U set mask hl lib) = true := hs
        rw [frc_eq] at hs
        exact lastSlot_sound P U set mask m lib (hm ▸ h) hs
      | succ r' =>
        exact scan_sound P (r' + 2) _ U set mask
          (fun lib' U' i nm Rm' hc st hch => ih lib' U' (i :: set) nm Rm' (by omega) st hch)
          Rm hR hM lib h hs

/-- **Soundness of the search.**  `F.S` is a range-minimal cover of the cells `[lo k, hi k)`
(times `K`) by at most `r` members; each is represented in the sorted library or lies below the
floor; their representatives share the mask bit `nbar < 2520`.  If the kernel run returns `true`,
some listed code set consists of codes of members. -/
theorem search_sound {ι : Type} [DecidableEq ι] (F : Fam ι) (K fl nbar r : ℕ)
    (ranges : List Iv) (lib : List T) (ex : List (List ℕ)) (rep : ι → T)
    (hr : ∀ v ∈ ranges, v.a < v.b)
    (P : Prob F ranges.length K
      (fun k => Finset.Ico (K * (ranges.getD k ⟨0, 0⟩).a) (K * (ranges.getD k ⟨0, 0⟩).b)))
    (hrep : ∀ m ∈ F.S,
      (rep m ∈ lib ∧ Rep F ranges.length K nbar m (rep m)) ∨ F.s m < K * fl)
    (hsort : lib.Pairwise (fun a b => b.s ≤ a.s))
    (hwf : ∀ t ∈ lib, WfT ranges.length fl t)
    (hbar : nbar < 2520) (hcard : F.S.card ≤ r)
    (hrun : search fl ex r (ranges.map fun v => [v]) lib = true) :
    Concl F (K * fl) ex := by
  have hU : ∀ k < ranges.length,
      (ranges.map fun v => [v]).getD k [] = [ranges.getD k ⟨0, 0⟩] := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
      List.getElem_map]
  refine node_sound (rep := rep) (nbar := nbar) (fl := fl) P r lib _ [] fullMask F.S hcard ?_ hrun
  refine ⟨Finset.Subset.refl _, ⟨by simp, ?_, ?_⟩, hrep, hsort, hwf, by simp, ?_⟩
  · intro k hk
    rw [hU k hk]
    refine ⟨fun p hp => ?_, by simp⟩
    rw [List.mem_singleton.1 hp, List.getD_eq_getElem _ _ hk]
    exact hr _ (List.getElem_mem _)
  · intro k hk z
    rw [hU k hk, mem_cells]
    simp only [List.mem_singleton, exists_eq_left, Finset.mem_Ico]
    exact ⟨fun h => ⟨h, fun m hm hn => absurd hm hn⟩, fun h => h.1⟩
  · have key : ∀ W : ℕ, (Nat.sub (Nat.pow 2 W) 1).testBit nbar = decide (nbar < W) :=
      fun W => Nat.testBit_two_pow_sub_one W nbar
    unfold fullMask
    rw [key]
    exact decide_eq_true hbar

end J8
