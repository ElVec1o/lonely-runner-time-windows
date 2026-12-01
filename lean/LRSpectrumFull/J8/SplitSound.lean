/- J(8): soundness of the split run (`J8/Split.lean`). -/
import LRSpectrumFull.J8.GenComplete
import LRSpectrumFull.J8.Split

set_option autoImplicit false

namespace J8

theorem beqIvs_sound (a b : List Iv) (h : beqIvs a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => exact absurd (show false = true from h) Bool.false_ne_true
  | cons v a ih =>
    cases b with
    | nil => exact absurd (show false = true from h) Bool.false_ne_true
    | cons w ws =>
      replace h : ite' (Nat.beq v.a w.a && Nat.beq v.b w.b) (beqIvs a ws) false = true := h
      cases hb : (Nat.beq v.a w.a && Nat.beq v.b w.b)
      · rw [hb] at h; exact absurd h Bool.false_ne_true
      · rw [hb, ite'_true] at h
        rw [Bool.and_eq_true] at hb
        have e1 := Nat.eq_of_beq_eq_true hb.1
        have e2 := Nat.eq_of_beq_eq_true hb.2
        rw [ih ws h]
        cases v; cases w
        simp_all

theorem beqT_sound (t u : T) (h : beqT t u = true) : t = u := by
  unfold beqT at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e4 := beqIvs_sound _ _ h4
  cases t; cases u
  simp_all

theorem beqL_sound (a b : List T) (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => exact absurd (show false = true from h) Bool.false_ne_true
  | cons t a ih =>
    cases b with
    | nil => exact absurd (show false = true from h) Bool.false_ne_true
    | cons u us =>
      replace h : ite' (beqT t u) (beqL a us) false = true := h
      cases hb : beqT t u
      · rw [hb] at h; exact absurd h Bool.false_ne_true
      · rw [hb, ite'_true] at h
        rw [beqT_sound _ _ hb, ih us h]

/-! ### Pieces of the library -/

theorem genP_append (p h L : ℕ) (a b : List Tri) (acc : List T) :
    genP p h L (a ++ b) acc = genP p h L b (genP p h L a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons t a ih => exact ih _

theorem loopP_acc (g : ℕ → List T → List T) (H : ∀ m acc, g m acc = g m [] ++ acc) (n : ℕ)
    (acc : List T) : loopP g n acc = loopP g n [] ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    show loopP g n (g n acc) = loopP g n (g n []) ++ acc
    rw [ih (g n acc), ih (g n []), H n acc, List.append_assoc]

theorem triP_acc (p h L : ℕ) (t : Tri) (acc : List T) :
    triP p h L t acc = triP p h L t [] ++ acc := by
  unfold triP
  refine loopP_acc _ (fun i acc => ?_) _ _
  refine loopP_acc _ (fun i' acc => ?_) _ _
  unfold stepP
  split_ifs <;> rfl

theorem genP_acc (p h L : ℕ) (ts : List Tri) (acc : List T) :
    genP p h L ts acc = genP p h L ts [] ++ acc := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    show genP p h L ts (triP p h L t acc) = genP p h L ts (triP p h L t []) ++ acc
    rw [ih, ih (triP p h L t []), triP_acc, List.append_assoc]

theorem genEq_sound (p h L : ℕ) (ts : List Tri) (lit : List T) (H : genEq p h L ts lit = true) :
    genP p h L ts [] = lit := by
  unfold genEq at H
  rw [genK_eq] at H
  exact beqL_sound _ _ H

theorem genP_snoc (p h L : ℕ) (A ts : List Tri) (LA lit : List T)
    (HA : genP p h L A [] = LA) (H : genEq p h L ts lit = true) :
    genP p h L (A ++ ts) [] = lit ++ LA := by
  rw [genP_append, genP_acc, HA, genEq_sound p h L ts lit H]

/-! ### The cut top-level scan -/

theorem dropN_eq (n : ℕ) (l : List T) : dropN n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons t l => exact ih l

theorem scanSeg_chain (r fl : ℕ) (U : List (List Iv)) (lens : List ℕ) (M mask : ℕ)
    (child : List T → List (List Iv) → ℕ → ℕ → Bool) (l : List T) (k : ℕ)
    (h1 : scanSeg r fl U lens M mask child l k = true)
    (h2 : scan r fl U lens M mask child (l.drop k) = true) :
    scan r fl U lens M mask child l = true := by
  induction l generalizing k with
  | nil => exact h1
  | cons t l ih =>
    cases k with
    | zero => exact h2
    | succ k =>
      have IH : scanSeg r fl U lens M mask child l k = true →
          scan r fl U lens M mask child l = true := fun a => ih k a h2
      change ite' (Nat.blt (Nat.mul r (capL (Nat.mul 2 t.s) lens)) M) true
        (ite' (ovl U t.iv)
          (frc (Nat.land mask t.m) fun nm =>
            ite' (Nat.beq nm 0) (scanSeg r fl U lens M mask child l k)
              (ite' (subK U t.iv fun U' => child l U' t.i nm)
                (scanSeg r fl U lens M mask child l k) false))
          (scanSeg r fl U lens M mask child l k)) = true at h1
      change ite' (Nat.blt (Nat.mul r (capL (Nat.mul 2 t.s) lens)) M) true
        (ite' (ovl U t.iv)
          (frc (Nat.land mask t.m) fun nm =>
            ite' (Nat.beq nm 0) (scan r fl U lens M mask child l)
              (ite' (subK U t.iv fun U' => child l U' t.i nm)
                (scan r fl U lens M mask child l) false))
          (scan r fl U lens M mask child l)) = true
      cases hc : Nat.blt (Nat.mul r (capL (Nat.mul 2 t.s) lens)) M
      · rw [hc, ite'_false] at h1
        rw [ite'_false]
        cases ho : ovl U t.iv
        · rw [ho, ite'_false] at h1
          rw [ite'_false]
          exact IH h1
        · rw [ho, ite'_true] at h1
          rw [ite'_true]
          rw [frc_eq] at h1 ⊢
          cases hn : Nat.beq (Nat.land mask t.m) 0
          · rw [hn, ite'_false] at h1
            rw [ite'_false]
            cases hs : subK U t.iv fun U' => child l U' t.i (Nat.land mask t.m)
            · rw [hs, ite'_false] at h1
              exact absurd h1 Bool.false_ne_true
            · rw [hs, ite'_true] at h1
              rw [ite'_true]
              exact IH h1
          · rw [hn, ite'_true] at h1
            rw [ite'_true]
            exact IH h1
      · rw [ite'_true]

theorem scanSeg_full (r fl : ℕ) (U : List (List Iv)) (lens : List ℕ) (M mask : ℕ)
    (child : List T → List (List Iv) → ℕ → ℕ → Bool) (l : List T) (k : ℕ) (hk : l.length ≤ k) :
    scanSeg r fl U lens M mask child l k = scan r fl U lens M mask child l := by
  induction l generalizing k with
  | nil => rfl
  | cons t l ih =>
    cases k with
    | zero => exact absurd hk (by simp)
    | succ k =>
      have IH := ih k (by simpa using hk)
      change ite' (Nat.blt (Nat.mul r (capL (Nat.mul 2 t.s) lens)) M) true
        (ite' (ovl U t.iv)
          (frc (Nat.land mask t.m) fun nm =>
            ite' (Nat.beq nm 0) (scanSeg r fl U lens M mask child l k)
              (ite' (subK U t.iv fun U' => child l U' t.i nm)
                (scanSeg r fl U lens M mask child l k) false))
          (scanSeg r fl U lens M mask child l k)) = _
      rw [IH]
      rfl

/-- The whole top-level scan from position `a` on. -/
noncomputable def topRest (p h L den : ℕ) (lib : List T) (m : ℕ) (ex : List (List ℕ)) (a : ℕ) :
    Bool :=
  let U : List (List Iv) := (rangesOf p h L).map fun v => [v]
  lensK U fun ls => frc (sumL ls) fun M =>
    ite' (Nat.beq M 0) (listed ex [])
      (scan (Nat.succ (Nat.succ m)) (Nat.div L den) U ls M fullMask
        (fun rest U' i nm => node (Nat.div L den) ex (Nat.succ m) rest U' (i :: []) nm)
        (lib.drop a))

theorem topSeg_eq (p h L den : ℕ) (lib : List T) (m : ℕ) (ex : List (List ℕ)) (a k : ℕ) :
    topSeg p h L den lib m ex a k =
      (let U : List (List Iv) := (rangesOf p h L).map fun v => [v]
       lensK U fun ls => frc (sumL ls) fun M =>
        ite' (Nat.beq M 0) (listed ex [])
          (scanSeg (Nat.succ (Nat.succ m)) (Nat.div L den) U ls M fullMask
            (fun rest U' i nm => node (Nat.div L den) ex (Nat.succ m) rest U' (i :: []) nm)
            (lib.drop a) k)) := by
  unfold topSeg
  rw [forceIvs_eq, dropN_eq]

theorem topRest_step (p h L den : ℕ) (lib : List T) (m : ℕ) (ex : List (List ℕ)) (a k b : ℕ)
    (hb : a + k = b) (h1 : topSeg p h L den lib m ex a k = true)
    (h2 : topRest p h L den lib m ex b = true) : topRest p h L den lib m ex a = true := by
  rw [topSeg_eq] at h1
  unfold topRest at h2 ⊢
  simp only [lensK_eq, frc_eq] at h1 h2 ⊢
  revert h1 h2
  generalize hM : Nat.beq (sumL _) 0 = z
  cases z
  · simp only [ite'_false]
    intro h1 h2
    refine scanSeg_chain _ _ _ _ _ _ _ _ k h1 ?_
    rw [List.drop_drop, hb]
    exact h2
  · simp only [ite'_true]
    exact fun h _ => h

theorem topRest_last (p h L den : ℕ) (lib : List T) (m : ℕ) (ex : List (List ℕ)) (a k : ℕ)
    (hk : lib.length ≤ k) (h1 : topSeg p h L den lib m ex a k = true) :
    topRest p h L den lib m ex a = true := by
  rw [topSeg_eq] at h1
  unfold topRest
  simp only [lensK_eq, frc_eq] at h1 ⊢
  rw [scanSeg_full] at h1
  · exact h1
  · rw [List.length_drop]; omega

theorem searchCfg_of_top (p h L den : ℕ) (tris : List Tri) (lib : List T) (m : ℕ)
    (ex : List (List ℕ)) (hg : genP p h L tris [] = lib)
    (h0 : topRest p h L den lib m ex 0 = true) :
    searchCfg p h L den tris (m + 2) ex = true := by
  rw [searchCfg_eq, hg]
  exact h0

/-! ### The last slot at the root, with a truncated library -/

theorem lastSlot_append (fl : ℕ) (ex : List (List ℕ)) (U : List (List Iv)) (set : List ℕ)
    (mask hl : ℕ) (A B : List T) (hA : lastSlot fl ex U set mask hl A = true)
    (hfl : Nat.blt (Nat.mul 2 fl) hl = true)
    (hB : ∀ b ∈ B, Nat.blt (Nat.mul 2 b.s) hl = true) :
    lastSlot fl ex U set mask hl (A ++ B) = true := by
  induction A with
  | nil =>
    cases B with
    | nil => exact hfl
    | cons b B =>
      show ite' (Nat.blt (Nat.mul 2 b.s) hl) true _ = true
      rw [hB b (by simp), ite'_true]
  | cons t A ih =>
    change ite' (Nat.blt (Nat.mul 2 t.s) hl) true
      (ite' (contains U t.iv)
        (ite' (Nat.beq (Nat.land mask t.m) 0) (lastSlot fl ex U set mask hl A)
          (ite' (listed ex (t.i :: set)) (lastSlot fl ex U set mask hl A) false))
        (lastSlot fl ex U set mask hl A)) = true at hA
    change ite' (Nat.blt (Nat.mul 2 t.s) hl) true
      (ite' (contains U t.iv)
        (ite' (Nat.beq (Nat.land mask t.m) 0) (lastSlot fl ex U set mask hl (A ++ B))
          (ite' (listed ex (t.i :: set)) (lastSlot fl ex U set mask hl (A ++ B)) false))
        (lastSlot fl ex U set mask hl (A ++ B))) = true
    cases hc : Nat.blt (Nat.mul 2 t.s) hl
    · rw [hc, ite'_false] at hA
      rw [ite'_false]
      cases ho : contains U t.iv
      · rw [ho, ite'_false] at hA
        rw [ite'_false]
        exact ih hA
      · rw [ho, ite'_true] at hA
        rw [ite'_true]
        cases hn : Nat.beq (Nat.land mask t.m) 0
        · rw [hn, ite'_false] at hA
          rw [ite'_false]
          cases hs : listed ex (t.i :: set)
          · rw [hs, ite'_false] at hA
            exact absurd hA Bool.false_ne_true
          · rw [hs, ite'_true] at hA
            rw [ite'_true]
            exact ih hA
        · rw [hn, ite'_true] at hA
          rw [ite'_true]
          exact ih hA
    · rw [ite'_true]

theorem short_sound (p h L den : ℕ) (tris : List Tri) (ex : List (List ℕ)) (k : ℕ)
    (H : shortRun p h L den tris ex k = true) : searchCfg p h L den tris 1 ex = true := by
  unfold shortRun at H
  rw [forceIvs_eq] at H
  simp only [lensK_eq, frc_eq, Bool.and_eq_true, genK_eq] at H
  obtain ⟨⟨⟨hM, hfl⟩, hlo⟩, hrun⟩ := H
  rw [Bool.not_eq_true'] at hM
  rw [searchCfg_eq]
  have hlib : genP p h L tris [] =
      genP p h L (tris.drop k) [] ++ genP p h L (tris.take k) [] := by
    conv_lhs => rw [← List.take_append_drop k tris]
    rw [genP_append, genP_acc]
  rw [hlib]
  unfold search
  change lensK _ (fun ls => frc (sumL ls) fun M => ite' (Nat.beq M 0) (listed ex [])
    (frc (maxHull _) fun hl => lastSlot (L / den) ex _ [] fullMask hl _)) = true
  simp only [lensK_eq, frc_eq]
  rw [hM, ite'_false]
  refine lastSlot_append _ _ _ _ _ _ _ _ hrun hfl (fun b hb => ?_)
  rcases (mem_genP p h L _ [] b).1 hb with hb | ⟨t, ht, hf⟩
  · exact absurd hb (List.not_mem_nil)
  · rw [hf.s_eq]
    exact List.all_eq_true.1 hlo t ht

/-- Both kinds of run give the run used by `run_sound`. -/
theorem CfOk.run {c : Cf} (H : CfOk c) :
    cfgOk c.p c.den c.L c.tris = true ∧
      searchCfg c.p c.h c.L c.den c.tris c.r c.ex = true := by
  refine ⟨H.1, ?_⟩
  rcases H.2 with H | ⟨hr, k, H⟩
  · exact H
  · rw [hr]; exact short_sound _ _ _ _ _ _ k H

end J8
