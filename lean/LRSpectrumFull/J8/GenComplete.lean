/- J(8): completeness of the in-kernel library, and the bridge from a kernel run to the
mathematical covers of `J8/Defs.lean`.  Plan: the completeness notes (not shipped), section 5. -/
import LRSpectrumFull.J8.Defs
import LRSpectrumFull.J8.Gen
import LRSpectrumFull.J8.SearchSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace J8

universe u

/-! ### Direct forms of the forced generator -/

theorem forceIvs_eq {α : Sort u} (l : List Iv) (k : List Iv → α) : forceIvs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    show frc v.a (fun a => frc v.b fun b => forceIvs l fun rest => k (⟨a, b⟩ :: rest)) = _
    rw [frc_eq, frc_eq, ih]

theorem forceT_eq {α : Sort u} (t : T) (k : T → α) : forceT t k = k t := by
  unfold forceT
  rw [frc_eq, frc_eq, frc_eq, forceIvs_eq]

/-- The direct form of a loop over `m = n-1, ..., 0`. -/
def loopP (g : ℕ → List T → List T) : ℕ → List T → List T
  | 0, acc => acc
  | m + 1, acc => loopP g m (g m acc)

theorem loopK_eq {α : Sort u} (f : ℕ → List T → (List T → α) → α) (g : ℕ → List T → List T)
    (H : ∀ m acc k, f m acc k = k (g m acc)) (n : ℕ) (acc : List T) (k : List T → α) :
    loopK f n acc k = k (loopP g n acc) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    show f n acc (fun acc' => loopK f n acc' k) = _
    rw [H]; exact ih _

def stepP (p h L : ℕ) (t : Tri) (D M M' i i' : ℕ) (acc : List T) : List T :=
  if admB p h t.c t.c' t.n D (boxVal M i) (boxVal M' i') then
    entryOf p L t.c t.c' t.n D (boxVal M i) (boxVal M' i') :: acc
  else acc

def triP (p h L : ℕ) (t : Tri) (acc : List T) : List T :=
  loopP (fun i acc =>
      loopP (fun i' acc => stepP p h L t (t.c' - t.c) (boxB t.c t.n (t.c' - t.c))
          (boxB t.c' t.n (t.c' - t.c)) i i' acc)
        (2 * boxB t.c' t.n (t.c' - t.c) + 1) acc)
    (2 * boxB t.c t.n (t.c' - t.c) + 1) acc

def genP (p h L : ℕ) : List Tri → List T → List T
  | [], acc => acc
  | t :: l, acc => genP p h L l (triP p h L t acc)

theorem triK_eq {α : Sort u} (p h L : ℕ) (t : Tri) (acc : List T) (k : List T → α) :
    triK p h L t acc k = k (triP p h L t acc) := by
  unfold triK
  rw [frc_eq, frc_eq, frc_eq]
  refine loopK_eq _ _ (fun i acc k => ?_) _ _ _
  refine loopK_eq _ _ (fun i' acc k => ?_) _ _ _
  unfold stepP
  change ite' (admB p h t.c t.c' t.n (t.c' - t.c) _ _) _ _ = _
  cases hb : admB p h t.c t.c' t.n (t.c' - t.c)
      (boxVal (boxB t.c t.n (t.c' - t.c)) i) (boxVal (boxB t.c' t.n (t.c' - t.c)) i')
  · simp only [Nat.sub_eq, hb, ite'_false, Bool.false_eq_true, if_false]
  · simp only [Nat.sub_eq, hb, ite'_true, if_true, forceT_eq]

theorem genK_eq {α : Sort u} (p h L : ℕ) (tris : List Tri) (acc : List T) (k : List T → α) :
    genK p h L tris acc k = k (genP p h L tris acc) := by
  induction tris generalizing acc with
  | nil => rfl
  | cons t l ih =>
    show triK p h L t acc (fun acc' => genK p h L l acc' k) = _
    rw [triK_eq]; exact ih _

theorem searchCfg_eq (p h L den : ℕ) (tris : List Tri) (r : ℕ) (ex : List (List ℕ)) :
    searchCfg p h L den tris r ex
      = search (L / den) ex r ((rangesOf p h L).map fun v => [v]) (genP p h L tris []) := by
  unfold searchCfg
  rw [genK_eq, forceIvs_eq]
  rfl

/-! ### Membership in the generated list -/

theorem mem_loopP (g : ℕ → List T → List T) (A : ℕ → T → Prop)
    (H : ∀ m acc t, t ∈ g m acc ↔ t ∈ acc ∨ A m t) (n : ℕ) (acc : List T) (t : T) :
    t ∈ loopP g n acc ↔ t ∈ acc ∨ ∃ m < n, A m t := by
  induction n generalizing acc with
  | zero => simp [loopP]
  | succ n ih =>
    show t ∈ loopP g n (g n acc) ↔ _
    rw [ih, H]
    constructor
    · rintro ((h | h) | ⟨m, hm, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, by omega, h⟩
      · exact Or.inr ⟨m, by omega, h⟩
    · rintro (h | ⟨m, hm, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact Or.inr ⟨m, hm, h⟩
        · exact Or.inl (Or.inr h)

/-- `e` is an entry produced by the triple `t`. -/
def FromTri (p h L : ℕ) (t : Tri) (e : T) : Prop :=
  ∃ i < 2 * boxB t.c t.n (t.c' - t.c) + 1, ∃ i' < 2 * boxB t.c' t.n (t.c' - t.c) + 1,
    admB p h t.c t.c' t.n (t.c' - t.c) (boxVal (boxB t.c t.n (t.c' - t.c)) i)
        (boxVal (boxB t.c' t.n (t.c' - t.c)) i') = true ∧
    e = entryOf p L t.c t.c' t.n (t.c' - t.c) (boxVal (boxB t.c t.n (t.c' - t.c)) i)
        (boxVal (boxB t.c' t.n (t.c' - t.c)) i')

theorem mem_triP (p h L : ℕ) (t : Tri) (acc : List T) (e : T) :
    e ∈ triP p h L t acc ↔ e ∈ acc ∨ FromTri p h L t e := by
  unfold triP FromTri
  refine mem_loopP _ (fun i e => ∃ i' < 2 * boxB t.c' t.n (t.c' - t.c) + 1,
    admB p h t.c t.c' t.n (t.c' - t.c) (boxVal (boxB t.c t.n (t.c' - t.c)) i)
        (boxVal (boxB t.c' t.n (t.c' - t.c)) i') = true ∧
    e = entryOf p L t.c t.c' t.n (t.c' - t.c) (boxVal (boxB t.c t.n (t.c' - t.c)) i)
        (boxVal (boxB t.c' t.n (t.c' - t.c)) i')) (fun i acc e => ?_) _ _ _
  refine mem_loopP _ (fun i' e =>
    admB p h t.c t.c' t.n (t.c' - t.c) (boxVal (boxB t.c t.n (t.c' - t.c)) i)
        (boxVal (boxB t.c' t.n (t.c' - t.c)) i') = true ∧
    e = entryOf p L t.c t.c' t.n (t.c' - t.c) (boxVal (boxB t.c t.n (t.c' - t.c)) i)
        (boxVal (boxB t.c' t.n (t.c' - t.c)) i')) (fun i' acc e => ?_) _ _ _
  unfold stepP
  split_ifs with hb
  · rw [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr ⟨hb, h1⟩
      · exact Or.inl h1
    · rintro (h1 | ⟨_, h1⟩)
      · exact Or.inr h1
      · exact Or.inl h1
  · exact ⟨Or.inl, fun h1 => h1.elim id (fun h2 => absurd h2.1 hb)⟩

theorem mem_genP (p h L : ℕ) (tris : List Tri) (acc : List T) (e : T) :
    e ∈ genP p h L tris acc ↔ e ∈ acc ∨ ∃ t ∈ tris, FromTri p h L t e := by
  induction tris generalizing acc with
  | nil => simp [genP]
  | cons t l ih =>
    show e ∈ genP p h L l (triP p h L t acc) ↔ _
    rw [ih, mem_triP, or_assoc]
    simp only [List.mem_cons, exists_eq_or_imp]

/-! ### The list check -/

theorem allB_iff (f : ℕ → Bool) (n : ℕ) : allB f n = true ↔ ∀ m < n, f m = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact h2 m hm
      · exact h1
    · intro H
      exact ⟨H n (by omega), fun m hm => H m (by omega)⟩

structure CfgOk (p den L : ℕ) (tris : List Tri) : Prop where
  den_pos : 1 ≤ den
  den_dvd : L % den = 0
  even : L % 2 = 0
  Lpos : 1 ≤ L
  tri : ∀ t ∈ tris, t.c < t.c' ∧ 1 ≤ t.n ∧ t.n ≤ (t.c' - t.c) * den ∧ (L * (t.c' - t.c)) % t.n = 0
  sorted : sortedB tris = true
  all : ∀ c c' n, c < c' → c' ≤ 8 → isHoleB p c = true → isHoleB p c' = true → 1 ≤ n →
    n ≤ (c' - c) * den → ∃ t ∈ tris, t.c = c ∧ t.c' = c' ∧ t.n = n

theorem cfgOk_spec (p den L : ℕ) (tris : List Tri) (h : cfgOk p den L tris = true) :
    CfgOk p den L tris := by
  unfold cfgOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
    Nat.le_of_ble_eq_true h4, fun t ht => ?_, h6, fun c c' n hcc hc8 hc hc' hn hnb => ?_⟩
  · have := List.all_eq_true.1 h5 t ht
    unfold triOkB at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨⟨a, _⟩, _⟩, b⟩, c⟩, d⟩ := this
    exact ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b, Nat.le_of_ble_eq_true c,
      Nat.eq_of_beq_eq_true d⟩
  · unfold allTrisB at h7
    have a := (allB_iff _ _).1 h7 c (by omega)
    have b := (allB_iff _ _).1 a c' (by omega)
    have hb : (Nat.blt c c' && isHoleB p c && isHoleB p c') = true := by
      simp [Nat.blt_eq, hcc, hc, hc']
    rw [if_pos hb] at b
    have e := (allB_iff _ _).1 b (n - 1) (by simp only [Nat.sub_eq, Nat.mul_eq]; omega)
    unfold hasTri at e
    obtain ⟨t, ht, e⟩ := List.any_eq_true.1 e
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    have e3 := Nat.eq_of_beq_eq_true e3
    exact ⟨t, ht, Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, by omega⟩

/-! ### Sortedness and well-formedness -/

def sOf (L : ℕ) (t : Tri) : ℕ := L * (t.c' - t.c) / t.n

theorem FromTri.s_eq {p h L : ℕ} {t : Tri} {e : T} (H : FromTri p h L t e) : e.s = sOf L t := by
  obtain ⟨i, _, i', _, _, rfl⟩ := H
  rfl

theorem sOf_mono {p den L : ℕ} {tris : List Tri} (C : CfgOk p den L tris) {a b : Tri}
    (ha : a ∈ tris) (hb : b ∈ tris) (h : (a.c' - a.c) * b.n ≤ (b.c' - b.c) * a.n) :
    sOf L a ≤ sOf L b := by
  have ea : sOf L a * a.n = L * (a.c' - a.c) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (C.tri a ha).2.2.2)
  have eb : sOf L b * b.n = L * (b.c' - b.c) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (C.tri b hb).2.2.2)
  have na := (C.tri a ha).2.1
  have nb := (C.tri b hb).2.1
  refine Nat.le_of_mul_le_mul_right (c := a.n * b.n) ?_ (Nat.mul_pos na nb)
  calc sOf L a * (a.n * b.n) = L * ((a.c' - a.c) * b.n) := by rw [← Nat.mul_assoc, ea, Nat.mul_assoc]
    _ ≤ L * ((b.c' - b.c) * a.n) := Nat.mul_le_mul_left _ h
    _ = sOf L b * (a.n * b.n) := by
      rw [← Nat.mul_assoc, ← eb, Nat.mul_assoc, Nat.mul_comm b.n]

theorem sorted_head {p den L : ℕ} {tris : List Tri} (C : CfgOk p den L tris) :
    ∀ (t : Tri) (l : List Tri), (∀ x ∈ t :: l, x ∈ tris) → sortedB (t :: l) = true →
      (∀ u ∈ l, sOf L t ≤ sOf L u) ∧ sortedB l = true := by
  intro t l
  induction l generalizing t with
  | nil => intro _ _; exact ⟨by simp, rfl⟩
  | cons b l ih =>
    intro hmem hs
    rw [sortedB, Bool.and_eq_true] at hs
    have h1 : sOf L t ≤ sOf L b :=
      sOf_mono C (hmem t (by simp)) (hmem b (by simp)) (Nat.le_of_ble_eq_true hs.1)
    have h2 := ih b (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hs.2
    refine ⟨fun u hu => ?_, hs.2⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h1
    · exact h1.trans (h2.1 u hu)

theorem pairwise_loopP (g : ℕ → List T → List T) (Q : List T → Prop)
    (H : ∀ m acc, Q acc → Q (g m acc)) (n : ℕ) (acc : List T) (h : Q acc) :
    Q (loopP g n acc) := by
  induction n generalizing acc with
  | zero => exact h
  | succ n ih => exact ih _ (H _ _ h)

/-- Descending steps, all at most `b`. -/
def Desc (b : ℕ) (l : List T) : Prop :=
  l.Pairwise (fun x y => y.s ≤ x.s) ∧ ∀ e ∈ l, e.s ≤ b

theorem triP_desc (p h L : ℕ) (t : Tri) (acc : List T) (H : Desc (sOf L t) acc) :
    Desc (sOf L t) (triP p h L t acc) := by
  unfold triP
  refine pairwise_loopP _ (Desc (sOf L t)) (fun i acc h1 => ?_) _ _ H
  refine pairwise_loopP _ (Desc (sOf L t)) (fun i' acc h2 => ?_) _ _ h1
  unfold stepP
  split_ifs with hb
  · refine ⟨List.pairwise_cons.2 ⟨fun y hy => h2.2 y hy, h2.1⟩, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact le_of_eq rfl
    · exact h2.2 e he
  · exact h2

theorem genP_pairwise {p h den L : ℕ} {tris : List Tri} (C : CfgOk p den L tris) :
    ∀ (l : List Tri) (acc : List T), (∀ x ∈ l, x ∈ tris) → sortedB l = true →
      acc.Pairwise (fun x y => y.s ≤ x.s) → (∀ e ∈ acc, ∀ t ∈ l, e.s ≤ sOf L t) →
      (genP p h L l acc).Pairwise (fun x y => y.s ≤ x.s) := by
  intro l
  induction l with
  | nil => intro acc _ _ h _; exact h
  | cons t l ih =>
    intro acc hmem hs hp hb
    have hd := triP_desc p h L t acc ⟨hp, fun e he => hb e he t (by simp)⟩
    have hh := sorted_head C t l hmem hs
    refine ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hh.2 hd.1 (fun e he u hu => ?_)
    exact (hd.2 e he).trans (hh.1 u hu)

theorem length_holes (p h L : ℕ) : (rangesOf p h L).length = (holes1 p).length := by
  simp [rangesOf]

theorem clampIv_le (r : ℤ) (S W : ℕ) : (clampIv r S W).a ≤ (clampIv r S W).b := by
  unfold clampIv
  dsimp only
  split_ifs with h1 h2 h2
  all_goals first
    | exact le_refl _
    | exact le_of_lt (by simpa [Nat.blt_eq] using h2)
    | exact le_of_lt (by simpa [Nat.blt_eq] using h1)

theorem ivAt_le (p c c' n D L : ℕ) (rho rho' : ℤ) (x : ℕ) :
    (ivAt p c c' n D L rho rho' x).a ≤ (ivAt p c c' n D L rho rho' x).b := by
  unfold ivAt
  split_ifs
  · exact clampIv_le _ _ _
  · exact le_refl _

theorem genP_wf {p h den L : ℕ} {tris : List Tri} (C : CfgOk p den L tris) :
    ∀ e ∈ genP p h L tris [], WfT (rangesOf p h L).length (L / den) e := by
  intro e he
  rw [mem_genP] at he
  rcases he with he | ⟨t, ht, i, _, i', _, _, rfl⟩
  · simp at he
  refine ⟨?_, by simp [entryOf, rangesOf], fun v hv => ?_⟩
  · show L / den ≤ L * (t.c' - t.c) / t.n
    have hT := C.tri t ht
    rw [Nat.le_div_iff_mul_le hT.2.1]
    calc L / den * t.n ≤ L / den * ((t.c' - t.c) * den) := Nat.mul_le_mul_left _ hT.2.2.1
      _ = L / den * den * (t.c' - t.c) := by ring
      _ = L * (t.c' - t.c) := by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero C.den_dvd)]
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    exact ivAt_le _ _ _ _ _ _ _ _ _

/-! ### The mask -/

theorem testBit_geom (D pat : ℕ) (hD : 0 < D) (hp : pat < 2 ^ D) (G : ℕ → ℕ) (G0 : G 0 = 0)
    (Gs : ∀ k, G (k + 1) = 2 ^ D * G k + pat) (k i : ℕ) (hi : i < D * k) :
    (G k).testBit i = pat.testBit (i % D) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [Gs, Nat.testBit_two_pow_mul_add _ hp]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      rw [ih (i - D) (by omega), ← Nat.mod_eq_sub_mod (by omega)]

theorem maskB_testBit_aux (W D pat k i : ℕ) (hD : 0 < D) (hp : pat < 2 ^ D) (hk : D * k = W)
    (hi : i < W) :
    (maskW W D pat).testBit i = pat.testBit (i % D) := by
  have h2 : 2 ≤ 2 ^ D := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  let U : ℕ → ℕ := fun k => Nat.rec 0 (fun _ u => 2 ^ D * u + 1) k
  have hU : ∀ k, (2 ^ D - 1) * U k + 1 = 2 ^ (D * k) := by
    intro k
    induction k with
    | zero => simp [U]
    | succ k ih =>
      show (2 ^ D - 1) * (2 ^ D * U k + 1) + 1 = _
      rw [Nat.mul_succ D k, pow_add, ← ih]
      obtain ⟨a, ha⟩ : ∃ a, 2 ^ D = a + 1 := ⟨2 ^ D - 1, by omega⟩
      rw [ha, Nat.add_sub_cancel]
      ring
  have e1 : (2 ^ W - 1) / (2 ^ D - 1) = U k := by
    rw [← hk, ← hU k, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  change (pat * ((2 ^ W - 1) / (2 ^ D - 1))).testBit i = _
  rw [e1]
  refine testBit_geom D pat hD hp (fun k => pat * U k) (by simp [U]) (fun k => ?_) k i (by omega)
  show pat * (2 ^ D * U k + 1) = _
  ring

theorem patB_spec (c' n D : ℕ) (rho rho' : ℤ) (m : ℕ) :
    patB c' n D rho rho' m < 2 ^ m ∧
    ∀ i, (patB c' n D rho rho' m).testBit i = true ↔
      i < m ∧ (D : ℤ) ∣ (n : ℤ) * ((i : ℤ) - c') + rho - rho' := by
  induction m with
  | zero => exact ⟨by simp [patB], fun i => by simp [patB]⟩
  | succ m ih =>
    have hc : (Int.emod (Int.sub (Int.add (Int.mul (Int.ofNat n)
        (Int.sub (Int.ofNat m) (Int.ofNat c'))) rho) rho') (Int.ofNat D) == 0) = true
        ↔ (D : ℤ) ∣ (n : ℤ) * ((m : ℤ) - c') + rho - rho' := by
      rw [beq_iff_eq, Int.dvd_iff_emod_eq_zero]; rfl
    have e : patB c' n D rho rho' (m + 1) = patB c' n D rho rho' m
        + if (D : ℤ) ∣ (n : ℤ) * ((m : ℤ) - c') + rho - rho' then 2 ^ m else 0 := by
      rw [patB]
      by_cases h : (D : ℤ) ∣ (n : ℤ) * ((m : ℤ) - c') + rho - rho'
      · rw [if_pos (hc.2 h), if_pos h]; rfl
      · rw [if_neg (fun x => h (hc.1 x)), if_neg h]
    rw [e]
    by_cases h : (D : ℤ) ∣ (n : ℤ) * ((m : ℤ) - c') + rho - rho'
    · rw [if_pos h]
      refine ⟨by rw [pow_succ]; omega, fun i => ?_⟩
      rw [Nat.add_comm]
      rcases lt_trichotomy i m with hi | rfl | hi
      · rw [Nat.testBit_two_pow_add_gt hi, ih.2]
        exact ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨hi, x.2⟩⟩
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ih.1]
        simp [h]
      · have : 2 ^ m + patB c' n D rho rho' m < 2 ^ i := by
          have h1 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
          rw [pow_succ] at h1
          omega
        rw [Nat.testBit_lt_two_pow this]
        constructor
        · intro x; exact absurd x Bool.false_ne_true
        · intro x; omega
    · rw [if_neg h, Nat.add_zero]
      refine ⟨by rw [pow_succ]; omega, fun i => ?_⟩
      rw [ih.2]
      constructor
      · exact fun x => ⟨by omega, x.2⟩
      · intro x
        rcases Nat.lt_succ_iff_lt_or_eq.1 x.1 with hi | rfl
        · exact ⟨hi, x.2⟩
        · exact absurd x.2 h

theorem mod_cond (c' n D N : ℕ) (rho rho' : ℤ) :
    ((D : ℤ) ∣ (n : ℤ) * (((N % D : ℕ) : ℤ) - c') + rho - rho')
      ↔ (D : ℤ) ∣ (n : ℤ) * ((N : ℤ) - c') + rho - rho' := by
  have e : (n : ℤ) * ((N : ℤ) - c') + rho - rho'
      = ((n : ℤ) * (((N % D : ℕ) : ℤ) - c') + rho - rho') + (D : ℤ) * (n * ((N / D : ℕ) : ℤ)) := by
    have : (N : ℤ) = ((N % D : ℕ) : ℤ) + (D : ℤ) * ((N / D : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div N D).symm
    nth_rewrite 1 [this]; ring
  rw [e]
  exact (Int.dvd_add_left (Dvd.intro _ rfl)).symm

theorem maskB_testBit (D pat i : ℕ) (hD : 0 < D) (hp : pat < 2 ^ D) (hk : D * (2520 / D) = 2520)
    (hi : i < 2520) : (maskB D pat).testBit i = pat.testBit (i % D) := by
  have key : ∀ W, D * (W / D) = W → i < W → (maskW W D pat).testBit i = pat.testBit (i % D) :=
    fun W h1 h2 => maskB_testBit_aux W D pat (W / D) i hD hp h1 h2
  unfold maskB
  exact key 2520 hk hi

/-! ### Residues -/

theorem D_cast (d : Data) (h : d.c < d.c') : (d.D : ℚ) = (d.c' : ℚ) - d.c := by
  unfold Data.D; rw [Nat.cast_sub h.le]

theorem D_castZ (d : Data) (h : d.c < d.c') : (d.D : ℤ) = (d.c' : ℤ) - d.c := by
  unfold Data.D; omega

theorem D_pos (d : Data) (h : d.c < d.c') : 0 < d.D := by unfold Data.D; omega

/-- For `x` in the class, an integral residue is `resI`, and `resOkB` holds. -/
theorem resid_eq (d : Data) (h : d.c < d.c') (x : ℕ)
    (hx : (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)) (r : ℤ) (hr : d.resid x = r) :
    resI d.c d.c' d.n d.D d.rho d.rho' x = r ∧ resOkB d.c d.D x d.rho d.rho' = true := by
  obtain ⟨e, he⟩ := hx
  have hD : (d.D : ℚ) ≠ 0 := by
    have := D_pos d h; positivity
  have hDz : (d.D : ℤ) ≠ 0 := by
    have := D_pos d h; omega
  have heQ : (d.n : ℚ) * ((x : ℚ) - d.c) = d.D * e := by exact_mod_cast he
  -- the quotient `q = (x - c)(rho - rho') / D`
  set q : ℤ := d.rho + e * ((d.c' : ℤ) - x) - r with hq
  have hqD : ((x : ℤ) - d.c) * (d.rho - d.rho') = (d.D : ℤ) * q := by
    have key : (((x : ℤ) - d.c) * (d.rho - d.rho') : ℚ) = ((d.D : ℤ) : ℚ) * (q : ℚ) := by
      have hr' := hr
      unfold Data.resid Data.Q Data.j at hr'
      have hc' : (d.c' : ℚ) = d.c + d.D := by rw [D_cast d h]; ring
      rw [hc'] at hr'
      have hxn : (d.n : ℚ) * ((x : ℚ) - (d.c + d.D)) = d.D * (e - d.n) := by
        linear_combination heQ
      rw [hxn] at hr'
      rw [hq]
      push_cast
      rw [hc']
      field_simp at hr'
      linear_combination (-1 : ℚ) * hr' + (d.D : ℚ) * heQ
    exact_mod_cast key
  constructor
  · unfold resI
    dsimp only
    change d.rho + Int.ediv ((d.n : ℤ) * ((x : ℤ) - d.c)) d.D * ((d.c' : ℤ) - x)
        - Int.ediv (((x : ℤ) - d.c) * (d.rho - d.rho')) d.D = r
    have e1 : Int.ediv ((d.n : ℤ) * ((x : ℤ) - d.c)) d.D = e := by
      rw [he]; exact Int.mul_ediv_cancel_left _ hDz
    have e2 : Int.ediv (((x : ℤ) - d.c) * (d.rho - d.rho')) d.D = q := by
      rw [hqD]; exact Int.mul_ediv_cancel_left _ hDz
    rw [e1, e2, hq]; ring
  · unfold resOkB
    rw [beq_iff_eq]
    change (((x : ℤ) - d.c) * (d.rho - d.rho')) % (d.D : ℤ) = 0
    rw [hqD]; exact Int.mul_emod_right _ _

/-! ### Canonical data -/

/-- The quadratic form of `Q`. -/
theorem Q_expand (d : Data) (h : d.c < d.c') (N : ℚ) :
    d.Q N = (d.n : ℚ) / d.D * N ^ 2
      + (((d.rho : ℚ) - d.rho' - d.n * d.c') / d.D - d.n * d.c / d.D) * N
      + (-(((d.rho : ℚ) - d.rho' - d.n * d.c') / d.D) * d.c - d.rho) := by
  unfold Data.Q Data.j
  ring

theorem quad_unique (A β γ β' γ' a b : ℚ) (hab : a ≠ b)
    (ha : A * a ^ 2 + β * a + γ = A * a ^ 2 + β' * a + γ')
    (hb : A * b ^ 2 + β * b + γ = A * b ^ 2 + β' * b + γ') : β = β' ∧ γ = γ' := by
  have h1 : (β - β') * (a - b) = 0 := by linear_combination ha - hb
  have h2 : β = β' := by
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact absurd (by linarith : a = b) hab
  subst h2
  exact ⟨rfl, by linarith⟩

/-- Rebasing admissible data at two holes `a < b` of its class. -/
def rebase (d : Data) (a b : ℕ) (ra rb : ℤ) : Data :=
  ⟨a, b, d.n * (b - a) / d.D, ra, rb⟩

structure Rebased (P : Finset ℕ) (d e : Data) : Prop where
  same : SameType P d e
  step : (e.n : ℕ) * d.D = d.n * e.D
  npos : 1 ≤ e.n
  mask : ∀ N : ℕ, d.jInt N ↔ e.jInt N

theorem jInt_iff (d : Data) (h : d.c < d.c') (N : ℕ) :
    d.jInt N ↔ ∃ k : ℤ, d.j N = k := by
  have hD : (d.D : ℚ) ≠ 0 := by
    have := D_pos d h; positivity
  unfold Data.jInt Data.j
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hD]
    have := congrArg (Int.cast : ℤ → ℚ) hk
    push_cast at this
    linear_combination this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hD] at hk
    have : (((d.n : ℤ) * ((N : ℤ) - d.c') + d.rho - d.rho' : ℤ) : ℚ) = (((d.D : ℤ) * k : ℤ) : ℚ) := by
      push_cast
      linear_combination hk
    exact_mod_cast this

theorem rebase_spec (P : Finset ℕ) (d : Data) (h : d.c < d.c') (hn : 1 ≤ d.n) (a b : ℕ)
    (hab : a < b) (ha : InCls P d a) (hb : InCls P d b) (ra rb : ℤ) (hra : d.resid a = ra)
    (hrb : d.resid b = rb) : Rebased P d (rebase d a b ra rb) := by
  set e := rebase d a b ra rb with he
  have hec : e.c < e.c' := hab
  have hD : 0 < d.D := D_pos d h
  have hDq : (d.D : ℚ) ≠ 0 := by positivity
  have hDz : (d.D : ℤ) ≠ 0 := by omega
  have heD : e.D = b - a := rfl
  have heD0 : 0 < e.D := D_pos e hec
  have heDq : (e.D : ℚ) ≠ 0 := by positivity
  have hdvdZ : (d.D : ℤ) ∣ (d.n : ℤ) * ((b : ℤ) - a) := by
    have := Int.dvd_sub hb.2 ha.2
    have e1 : (d.n : ℤ) * ((b : ℤ) - d.c) - d.n * ((a : ℤ) - d.c) = d.n * ((b : ℤ) - a) := by ring
    rwa [e1] at this
  have hdvd : d.D ∣ d.n * (b - a) := by
    have : ((d.n * (b - a) : ℕ) : ℤ) = (d.n : ℤ) * ((b : ℤ) - a) := by
      push_cast [Nat.cast_sub hab.le]; ring
    rw [← Int.natCast_dvd_natCast, this]; exact hdvdZ
  have hstep : e.n * d.D = d.n * e.D := by
    rw [heD]; exact Nat.div_mul_cancel hdvd
  have hnpos : 1 ≤ e.n := by
    rcases Nat.eq_zero_or_pos e.n with h0 | h0
    · rw [h0, Nat.zero_mul] at hstep
      have := Nat.mul_pos (show 0 < d.n by omega) heD0
      omega
    · exact h0
  have hlead : (e.n : ℚ) / e.D = (d.n : ℚ) / d.D := by
    rw [div_eq_div_iff heDq hDq]; exact_mod_cast hstep
  have evA : e.Q a = d.Q a := by
    have h1 : e.Q a = -(ra : ℚ) := by
      show e.j a * ((a : ℚ) - a) - (ra : ℚ) = _
      ring
    have h2 : -d.Q a = ra := hra
    rw [h1, ← h2]; ring
  have evB : e.Q b = d.Q b := by
    have h1 : e.Q b = -(rb : ℚ) := by
      have hcast : (e.D : ℚ) = (b : ℚ) - a := D_cast e hec
      have hj : e.j b * ((b : ℚ) - a) = (ra : ℚ) - rb := by
        have : e.j b = ((ra : ℚ) - rb) / e.D := by
          show ((e.n : ℚ) * ((b : ℚ) - b) + ra - rb) / e.D = _
          rw [sub_self, mul_zero, zero_add]
        rw [this, ← hcast, div_mul_cancel₀ _ heDq]
      show e.j b * ((b : ℚ) - a) - (ra : ℚ) = _
      rw [hj]; ring
    have h2 : -d.Q b = rb := hrb
    rw [h1, ← h2]; ring
  have hQ : ∀ N : ℚ, d.Q N = e.Q N := by
    have hab' : (a : ℚ) ≠ b := by exact_mod_cast hab.ne
    rw [Q_expand e hec, Q_expand d h, hlead] at evA evB
    have := quad_unique _ _ _ _ _ _ _ hab' evA evB
    intro N
    rw [Q_expand e hec, Q_expand d h, hlead, this.1, this.2]
  have hcls : ∀ x, InCls P d x ↔ InCls P e x := by
    intro x
    refine and_congr_right (fun _ => ?_)
    have heDz : (e.D : ℤ) = (b : ℤ) - a := D_castZ e hec
    have hstepZ : (e.n : ℤ) * d.D = d.n * e.D := by exact_mod_cast hstep
    have heDz0 : (e.D : ℤ) ≠ 0 := by omega
    have shift : (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - d.c)
        ↔ (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - a) := by
      have e1 : (d.n : ℤ) * ((x : ℤ) - d.c)
          = d.n * ((x : ℤ) - a) + d.n * ((a : ℤ) - d.c) := by ring
      rw [e1]; exact (Int.dvd_add_left ha.2)
    rw [shift]
    show (d.D : ℤ) ∣ (d.n : ℤ) * ((x : ℤ) - a) ↔ (e.D : ℤ) ∣ (e.n : ℤ) * ((x : ℤ) - a)
    have key : (e.D : ℤ) * ((d.n : ℤ) * ((x : ℤ) - a))
        = (d.D : ℤ) * ((e.n : ℤ) * ((x : ℤ) - a)) := by
      linear_combination -((x : ℤ) - a) * hstepZ
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, mul_left_cancel₀ hDz ?_⟩
      rw [← key, hk]; ring
    · rintro ⟨k, hk⟩
      refine ⟨k, mul_left_cancel₀ heDz0 ?_⟩
      rw [key, hk]; ring
  have hmask : ∀ N : ℕ, d.jInt N ↔ e.jInt N := by
    obtain ⟨m, hm⟩ := ha.2
    have hmq : (d.n : ℚ) * ((a : ℚ) - d.c) = d.D * m := by exact_mod_cast hm
    have hj : ∀ N : ℚ, e.j N = d.j N + m := by
      intro N
      -- both are affine with the same slope; compare at `b`
      have slope : ∀ f : Data, f.j N = f.j b + (f.n : ℚ) / f.D * (N - b) := by
        intro f; unfold Data.j; ring
      rw [slope e, slope d, hlead]
      have at_b : e.j b = d.j b + m := by
        have hbq : e.Q b = d.Q b := (hQ b).symm
        have hcast : (e.D : ℚ) = (b : ℚ) - a := D_cast e hec
        have h1 : e.j b * ((b : ℚ) - a) - ra = d.Q b := hbq
        have h2 : (ra : ℚ) = -d.Q a := hra.symm
        have h3 : (d.j b + m) * ((b : ℚ) - a) - ra = d.Q b := by
          rw [h2]
          have hc' : (d.c' : ℚ) = d.c + d.D := by rw [D_cast d h]; ring
          unfold Data.Q Data.j
          rw [hc']
          field_simp
          linear_combination ((a : ℚ) - b) * hmq
        have h4 : e.j b * ((b : ℚ) - a) = (d.j b + m) * ((b : ℚ) - a) := by linarith
        exact mul_right_cancel₀ (hcast ▸ heDq) h4
      rw [at_b]; ring
    intro N
    rw [jInt_iff d h, jInt_iff e hec]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + m, by rw [hj, hk]; push_cast; ring⟩
    · rintro ⟨k, hk⟩
      refine ⟨k - m, ?_⟩
      rw [hj] at hk; push_cast; linarith
  exact ⟨⟨hQ, hcls⟩, hstep, hnpos, hmask⟩

theorem SameType.resid {P : Finset ℕ} {d e : Data} (h : SameType P d e) (x : ℕ) :
    d.resid x = e.resid x := by
  unfold Data.resid; rw [h.poly]

theorem Rebased.step_eq {P : Finset ℕ} {d e : Data} (R : Rebased P d e) (h : d.c < d.c')
    (he : e.c < e.c') : e.step = d.step := by
  unfold Data.step
  have h1 : (d.D : ℚ) ≠ 0 := by
    have := D_pos d h; positivity
  have h2 := R.npos
  have h3 : (e.n : ℚ) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos d.n with h0 | h0
  · have := R.step
    rw [h0, Nat.zero_mul] at this
    have := Nat.mul_pos (show 0 < e.n by omega) (D_pos d h)
    omega
  have h4 : (d.n : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff h3 h4]
  have : (e.n : ℚ) * d.D = d.n * e.D := by exact_mod_cast R.step
  linear_combination -this

theorem Rebased.L_eq {P : Finset ℕ} {d e : Data} (R : Rebased P d e) (h : d.c < d.c')
    (he : e.c < e.c') (x : ℕ) : e.L x = d.L x := by
  unfold Data.L; rw [R.step_eq h he, R.same.resid x]

/-- Canonicity: `c`, `c'` are the two smallest holes of the class at which `L` meets `R`. -/
def Canon (P H : Finset ℕ) (d : Data) : Prop :=
  ∀ x, x < d.c' → x ≠ d.c → InCls P d x → ¬ Meets H d x

theorem InCls.self {P : Finset ℕ} {d : Data} (h : IsHole P d.c) : InCls P d d.c :=
  ⟨h, by simp⟩

theorem InCls.other {P : Finset ℕ} {d : Data} (h : IsHole P d.c') (hlt : d.c < d.c') :
    InCls P d d.c' := by
  refine ⟨h, ?_⟩
  rw [D_castZ d hlt]
  exact Dvd.intro_left _ rfl

theorem exists_canon {P H : Finset ℕ} {d : Data} (A : Admissible P H d) :
    ∃ e, Admissible P H e ∧ Rebased P d e ∧ Canon P H e := by
  classical
  set M := (Finset.range 9).filter (fun x => InCls P d x ∧ Meets H d x) with hM
  have memM : ∀ x, x ∈ M ↔ InCls P d x ∧ Meets H d x := by
    intro x
    rw [hM, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by have := h.1.1.1; omega, h⟩⟩
  have m1 : d.c ∈ M := (memM _).2 ⟨InCls.self A.hole, A.meets⟩
  have m2 : d.c' ∈ M := (memM _).2 ⟨InCls.other A.hole' A.lt, A.meets'⟩
  have hne : M.Nonempty := ⟨_, m1⟩
  set a := M.min' hne with ha
  have haM : a ∈ M := M.min'_mem hne
  have hne' : (M.erase a).Nonempty := by
    by_cases h : d.c = a
    · exact ⟨d.c', Finset.mem_erase.2 ⟨by have := A.lt; omega, m2⟩⟩
    · exact ⟨d.c, Finset.mem_erase.2 ⟨h, m1⟩⟩
  set b := (M.erase a).min' hne' with hb
  have hbM' := (M.erase a).min'_mem hne'
  rw [← hb, Finset.mem_erase] at hbM'
  have hab : a < b := lt_of_le_of_ne (M.min'_le b hbM'.2) (Ne.symm hbM'.1)
  have A1 := (memM a).1 haM
  have B1 := (memM b).1 hbM'.2
  obtain ⟨ra, hra⟩ := A.integral a A1.1
  obtain ⟨rb, hrb⟩ := A.integral b B1.1
  have R := rebase_spec P d A.lt A.npos a b hab A1.1 B1.1 ra rb hra hrb
  set e := rebase d a b ra rb with he
  have hec : e.c < e.c' := hab
  have hL := R.L_eq A.lt hec
  have hMeets : ∀ x, Meets H e x ↔ Meets H d x := fun x => by unfold Meets; rw [hL]
  refine ⟨e, ?_, R, ?_⟩
  · refine ⟨hec, R.npos, A1.1.1, B1.1.1, fun x hx => ?_, ?_, (hMeets _).2 A1.2, (hMeets _).2 B1.2⟩
    · obtain ⟨r, hr⟩ := A.integral x ((R.same.cls x).2 hx)
      exact ⟨r, by rw [← R.same.resid]; exact hr⟩
    · obtain ⟨N, hN⟩ := A.mask
      exact ⟨N, (R.mask N).1 hN⟩
  · intro x hx hxa hcls hm
    have hxM : x ∈ M := (memM x).2 ⟨(R.same.cls x).2 hcls, (hMeets x).1 hm⟩
    have := (M.erase a).min'_le x (Finset.mem_erase.2 ⟨hxa, hxM⟩)
    rw [← hb] at this
    change x < b at hx
    omega

/-! ### Kernel tests against the definitions -/

/-- For concrete configurations: the bit mask `p` describes `P`. -/
theorem testBit_iff_mem (p k : ℕ) (P : Finset ℕ)
    (H : p < 2 ^ k ∧ (∀ x < k, (p.testBit x = true ↔ x ∈ P)) ∧ ∀ x ∈ P, x < k) (x : ℕ) :
    p.testBit x = true ↔ x ∈ P := by
  rcases lt_or_ge x k with h | h
  · exact H.2.1 x h
  · constructor
    · intro c
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le H.1 (Nat.pow_le_pow_right (by norm_num) h))] at c
      exact absurd c Bool.false_ne_true
    · intro c
      have := H.2.2 x c
      omega

/-- The bit masks describe `P` and `H`. -/
structure Bits (P H : Finset ℕ) (p h : ℕ) : Prop where
  p : ∀ x, p.testBit x = true ↔ x ∈ P
  h : ∀ x, h.testBit x = true ↔ x ∈ H

theorem isHoleB_iff {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (x : ℕ) :
    isHoleB p x = true ↔ IsHole P x := by
  unfold isHoleB IsHole
  rw [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, ← Bool.not_eq_true, B.p]

theorem inClsB_iff {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (d : Data) (x : ℕ) :
    inClsB p d.c d.n d.D x = true ↔ InCls P d x := by
  unfold inClsB InCls
  rw [Bool.and_eq_true, isHoleB_iff B, beq_iff_eq, Int.dvd_iff_emod_eq_zero]
  rfl

theorem zlB_eq {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (x : ℕ) : zlB h x = zL H x := by
  unfold zlB zL
  have : (Nat.ble 1 x && h.testBit (x.sub 1)) = true ↔ 1 ≤ x ∧ x - 1 ∈ H := by
    rw [Bool.and_eq_true, Nat.ble_eq, B.h]; rfl
  simp only [this]

theorem zrB_eq {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (x : ℕ) : zrB h x = zR H x := by
  unfold zrB zR
  simp only [B.h]

theorem zL_cases (H : Finset ℕ) (x : ℕ) : zL H x = 1 ∨ zL H x = 2 := by
  unfold zL; split_ifs <;> simp

theorem zR_cases (H : Finset ℕ) (x : ℕ) : zR H x = 1 ∨ zR H x = 2 := by
  unfold zR; split_ifs <;> simp

/-- `L_x` meets `R(x)` in integers. -/
theorem meets_iff {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (d : Data) (hlt : d.c < d.c')
    (hn : 1 ≤ d.n) (x : ℕ) (r : ℤ) (hr : d.resid x = r) :
    Meets H d x ↔
      ((r - 1) * d.D * zR H x ≤ (x : ℤ) * d.n ∧ -((x : ℤ) * d.n) ≤ (r + 1) * d.D * zL H x) := by
  have hD := D_pos d hlt
  have hnq : (0 : ℝ) < d.n := by exact_mod_cast hn
  have hzR : (0 : ℝ) < zR H x := by
    rcases zR_cases H x with e | e <;> rw [e] <;> norm_num
  have hzL : (0 : ℝ) < zL H x := by
    rcases zL_cases H x with e | e <;> rw [e] <;> norm_num
  have hstep : (0 : ℝ) < (d.D : ℝ) / d.n := by
    have : (0 : ℝ) < d.D := by exact_mod_cast hD
    positivity
  have hLeq : d.L x = Set.Icc (((r : ℝ) - 1) * ((d.D : ℝ) / d.n))
      (((r : ℝ) + 1) * ((d.D : ℝ) / d.n)) := by
    unfold Data.L Data.step
    rw [hr]; push_cast; rfl
  have c1 : ((r - 1) * d.D * zR H x ≤ (x : ℤ) * d.n)
      ↔ ((r : ℝ) - 1) * ((d.D : ℝ) / d.n) ≤ (x : ℝ) / zR H x := by
    rw [← mul_div_assoc, div_le_div_iff₀ hnq hzR]
    exact_mod_cast Iff.rfl
  have c2 : (-((x : ℤ) * d.n) ≤ (r + 1) * d.D * zL H x)
      ↔ -(x : ℝ) / zL H x ≤ ((r : ℝ) + 1) * ((d.D : ℝ) / d.n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hzL hnq, neg_mul]
    exact_mod_cast Iff.rfl
  have n1 : ((r : ℝ) - 1) * ((d.D : ℝ) / d.n) ≤ ((r : ℝ) + 1) * ((d.D : ℝ) / d.n) :=
    mul_le_mul_of_nonneg_right (by linarith) hstep.le
  have n2 : -(x : ℝ) / zL H x ≤ (x : ℝ) / zR H x := by
    have h1 : -(x : ℝ) / zL H x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp) hzL.le
    have h2 : 0 ≤ (x : ℝ) / zR H x := by positivity
    linarith
  rw [c1, c2]
  unfold Meets R
  rw [hLeq, Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  exact ⟨fun h => ⟨h.1.2, h.2.1⟩, fun h => ⟨⟨n1, h.1⟩, ⟨h.2, n2⟩⟩⟩

theorem meetsB_iff {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (d : Data) (hlt : d.c < d.c')
    (hn : 1 ≤ d.n) (x : ℕ) (r : ℤ) (hr : d.resid x = r) :
    meetsB h d.n d.D x r = true ↔ Meets H d x := by
  rw [meets_iff B d hlt hn x r hr]
  unfold meetsB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, zlB_eq B, zrB_eq B]
  rfl

theorem box_bound (H : Finset ℕ) (x n D : ℕ) (r : ℤ) (hD : 0 < D)
    (h1 : (r - 1) * D * zR H x ≤ (x : ℤ) * n) (h2 : -((x : ℤ) * n) ≤ (r + 1) * D * zL H x) :
    -(boxB x n D : ℤ) ≤ r ∧ r ≤ (boxB x n D : ℤ) := by
  have hb : (boxB x n D : ℤ) = ((x * n / D : ℕ) : ℤ) + 1 := by
    show (((x * n / D) + 1 : ℕ) : ℤ) = _
    push_cast; ring
  have key : ∀ s : ℤ, ∀ z : ℕ, (z = 1 ∨ z = 2) → s * D * z ≤ (x : ℤ) * n →
      s ≤ ((x * n / D : ℕ) : ℤ) := by
    intro s z hz hs
    rcases le_or_gt s 0 with h0 | h0
    · exact h0.trans (Int.natCast_nonneg _)
    have hsD : s * D ≤ (x : ℤ) * n := by
      have : s * D * 1 ≤ s * D * z := by
        apply mul_le_mul_of_nonneg_left
        · rcases hz with rfl | rfl <;> norm_num
        · positivity
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, by omega⟩
    have : k * D ≤ x * n := by exact_mod_cast hsD
    exact_mod_cast (Nat.le_div_iff_mul_le hD).2 this
  have u := key (r - 1) _ (zR_cases H x) h1
  have l := key (-r - 1) _ (zL_cases H x) (by
    have : (-r - 1) * (D : ℤ) * zL H x = -((r + 1) * D * zL H x) := by ring
    omega)
  omega

/-- The kernel's entry for the data `e`. -/
def entryD (p L : ℕ) (e : Data) : T := entryOf p L e.c e.c' e.n e.D e.rho e.rho'

theorem entryD_m (p L : ℕ) (e : Data) :
    (entryD p L e).m = maskB e.D (patB e.c' e.n e.D e.rho e.rho' e.D) := by
  simp only [entryD, entryOf]

/-- Admissible canonical data of step at least `1/den` pass the kernel filter and are listed. -/
theorem canon_mem {P H : Finset ℕ} {p h den L : ℕ} {tris : List Tri} (B : Bits P H p h)
    (C : CfgOk p den L tris) (e : Data) (A : Admissible P H e) (K : Canon P H e)
    (hfl : e.n ≤ e.D * den) : entryD p L e ∈ genP p h L tris [] := by
  have hlt := A.lt
  have hD := D_pos e hlt
  have hc8 : e.c' ≤ 8 := A.hole'.1
  have hres : ∀ x, InCls P e x → ∃ r : ℤ, e.resid x = r ∧
      resI e.c e.c' e.n e.D e.rho e.rho' x = r ∧ resOkB e.c e.D x e.rho e.rho' = true := by
    intro x hx
    obtain ⟨r, hr⟩ := A.integral x hx
    exact ⟨r, hr, resid_eq e hlt x hx.2 r hr⟩
  have r0 : e.resid e.c = e.rho := by
    show -(e.j e.c * ((e.c : ℚ) - e.c) - e.rho) = _
    ring
  have r1 : e.resid e.c' = e.rho' := by
    have hDq : (e.D : ℚ) ≠ 0 := by positivity
    have hcast := D_cast e hlt
    have : e.j e.c' * (e.D : ℚ) = (e.rho : ℚ) - e.rho' := by
      unfold Data.j
      rw [div_mul_cancel₀ _ hDq]; ring
    show -(e.j e.c' * ((e.c' : ℚ) - e.c) - e.rho) = _
    rw [← hcast, this]; ring
  have R0 : resI e.c e.c' e.n e.D e.rho e.rho' e.c = e.rho :=
    (resid_eq e hlt _ (InCls.self A.hole).2 _ r0).1
  have R1 : resI e.c e.c' e.n e.D e.rho e.rho' e.c' = e.rho' :=
    (resid_eq e hlt _ (InCls.other A.hole' hlt).2 _ r1).1
  have b0 := (meets_iff B e hlt A.npos _ _ r0).1 A.meets
  have b1 := (meets_iff B e hlt A.npos _ _ r1).1 A.meets'
  have B0 := box_bound H _ _ _ _ hD b0.1 b0.2
  have B1 := box_bound H _ _ _ _ hD b1.1 b1.2
  have hpat : patB e.c' e.n e.D e.rho e.rho' e.D ≠ 0 := by
    obtain ⟨N, hN⟩ := A.mask
    have : (patB e.c' e.n e.D e.rho e.rho' e.D).testBit (N % e.D) = true := by
      rw [(patB_spec _ _ _ _ _ _).2]
      exact ⟨Nat.mod_lt _ hD, (mod_cond _ _ _ _ _ _).2 hN⟩
    intro h0
    rw [h0, Nat.zero_testBit] at this
    exact Bool.false_ne_true this
  have hadm : admB p h e.c e.c' e.n e.D e.rho e.rho' = true := by
    unfold admB
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [R0]; exact (meetsB_iff B e hlt A.npos _ _ r0).2 A.meets
    · rw [R1]; exact (meetsB_iff B e hlt A.npos _ _ r1).2 A.meets'
    · unfold intAllB
      rw [allB_iff]
      intro x _
      split_ifs with hx
      · obtain ⟨_, _, _, h3⟩ := hres x ((inClsB_iff B e x).1 hx)
        exact h3
      · rfl
    · unfold canonB
      rw [allB_iff]
      intro x _
      split_ifs with hx
      · rw [Bool.and_eq_true, Bool.and_eq_true] at hx
        obtain ⟨⟨h1, h2⟩, h3⟩ := hx
        rw [Nat.blt_eq] at h1
        have h2' : x ≠ e.c := by
          intro c
          rw [c] at h2
          simp at h2
        have hx := (inClsB_iff B e x).1 h3
        obtain ⟨r, hr, hI, _⟩ := hres x hx
        rw [hI, Bool.not_eq_true', ← Bool.not_eq_true, meetsB_iff B e hlt A.npos x r hr]
        exact K x h1 h2' hx
      · rfl
    · rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hc
      exact hpat (Nat.eq_of_beq_eq_true hc)
  obtain ⟨t, ht, t1, t2, t3⟩ := C.all e.c e.c' e.n hlt hc8 ((isHoleB_iff B _).2 A.hole)
    ((isHoleB_iff B _).2 A.hole') A.npos hfl
  rw [mem_genP]
  refine Or.inr ⟨t, ht, ?_⟩
  unfold FromTri
  rw [t1, t2, t3]
  change ∃ i < 2 * boxB e.c e.n e.D + 1, ∃ i' < 2 * boxB e.c' e.n e.D + 1,
    admB p h e.c e.c' e.n e.D (boxVal (boxB e.c e.n e.D) i) (boxVal (boxB e.c' e.n e.D) i') = true ∧
    entryD p L e = entryOf p L e.c e.c' e.n e.D (boxVal (boxB e.c e.n e.D) i)
      (boxVal (boxB e.c' e.n e.D) i')
  have v : ∀ (M : ℕ) (r : ℤ), -(M : ℤ) ≤ r → boxVal M (r + M).toNat = r := by
    intro M r hr
    show (((r + M).toNat : ℕ) : ℤ) - (M : ℤ) = r
    omega
  refine ⟨(e.rho + boxB e.c e.n e.D).toNat, by omega, (e.rho' + boxB e.c' e.n e.D).toNat,
    by omega, ?_⟩
  rw [v _ _ B0.1, v _ _ B1.1]
  exact ⟨hadm, rfl⟩

/-- **Library completeness.**  The generated library of `(P, H)` with floor `1/den` contains, for
every admissible type of step at least `1/den`, the entry of canonical data of that type. -/
theorem lib_complete {P H : Finset ℕ} {p h den L : ℕ} {tris : List Tri} (B : Bits P H p h)
    (C : CfgOk p den L tris) (d : Data) (A : Admissible P H d) (hfl : d.n ≤ d.D * den) :
    ∃ e, Admissible P H e ∧ Rebased P d e ∧ Canon P H e ∧ e.n ≤ e.D * den ∧
      entryD p L e ∈ genP p h L tris [] := by
  obtain ⟨e, Ae, R, K⟩ := exists_canon A
  have hfl' : e.n ≤ e.D * den := by
    refine Nat.le_of_mul_le_mul_right (c := d.D) ?_ (D_pos d A.lt)
    calc e.n * d.D = d.n * e.D := R.step
      _ ≤ d.D * den * e.D := Nat.mul_le_mul_right _ hfl
      _ = e.D * den * d.D := by ring
  exact ⟨e, Ae, R, K, hfl', canon_mem B C e Ae K hfl'⟩

/-! ### The bridge -/

theorem clampIv_mem (r : ℤ) (S W z : ℕ) (hz : z < 2 * W) :
    ((clampIv r S W).a ≤ z ∧ z < (clampIv r S W).b) ↔
      ((r - 1) * S + W ≤ (z : ℤ) ∧ (z : ℤ) + 1 ≤ (r + 1) * S + W) := by
  unfold clampIv
  dsimp only
  change (_ ∧ _) ↔ _
  have e1 : Int.add (Int.mul (Int.sub r 1) (Int.ofNat S)) (Int.ofNat W) = (r - 1) * S + W := rfl
  have e2 : Int.add (Int.mul (Int.add r 1) (Int.ofNat S)) (Int.ofNat W) = (r + 1) * S + W := rfl
  rw [e1, e2]
  generalize (r - 1) * (S : ℤ) + W = A
  generalize (r + 1) * (S : ℤ) + W = Bb
  simp only [Nat.ble_eq, Nat.blt_eq, Nat.mul_eq]
  split_ifs <;> dsimp only <;> omega

theorem clampIv_len (r : ℤ) (S W : ℕ) : (clampIv r S W).b - (clampIv r S W).a ≤ 2 * S := by
  unfold clampIv
  dsimp only
  have e1 : Int.add (Int.mul (Int.sub r 1) (Int.ofNat S)) (Int.ofNat W) = (r - 1) * S + W := rfl
  have e2 : Int.add (Int.mul (Int.add r 1) (Int.ofNat S)) (Int.ofNat W) = (r + 1) * S + W := rfl
  rw [e1, e2]
  have e3 : (r + 1) * (S : ℤ) + W = ((r - 1) * S + W) + 2 * S := by ring
  rw [e3]
  generalize (r - 1) * (S : ℤ) + W = A
  simp only [Nat.ble_eq, Nat.blt_eq, Nat.mul_eq]
  split_ifs <;> dsimp only <;> omega

theorem clampIv_scale (K : ℕ) (hK : 0 < K) (r : ℤ) (S W : ℕ) :
    (clampIv r (K * S) (K * W)).a = K * (clampIv r S W).a ∧
    (clampIv r (K * S) (K * W)).b = K * (clampIv r S W).b := by
  have tn : ∀ x : ℤ, ((K : ℤ) * x).toNat = K * x.toNat := by
    intro x
    rcases le_total 0 x with h | h
    · rw [Int.toNat_mul (Int.natCast_nonneg _) h]; simp
    · rw [Int.toNat_of_nonpos h, Int.toNat_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h), Nat.mul_zero]
  have ea : ∀ q : ℤ, Int.add (Int.mul q (Int.ofNat (K * S))) (Int.ofNat (K * W))
      = (K : ℤ) * (q * S + W) := by
    intro q
    change q * ((K * S : ℕ) : ℤ) + ((K * W : ℕ) : ℤ) = _
    push_cast; ring
  have eb : ∀ q : ℤ, Int.add (Int.mul q (Int.ofNat S)) (Int.ofNat W) = q * S + W := fun _ => rfl
  unfold clampIv
  dsimp only
  rw [ea, ea, eb, eb, tn, tn]
  generalize (Int.sub r 1 * (S : ℤ) + W).toNat = a
  generalize (Int.add r 1 * (S : ℤ) + W).toNat = b
  have h1 : Nat.mul 2 (K * W) = K * Nat.mul 2 W := Nat.mul_left_comm 2 K W
  rw [h1]
  have h2 : Nat.ble (K * b) (K * Nat.mul 2 W) = Nat.ble b (Nat.mul 2 W) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
    exact Nat.mul_le_mul_left_iff hK
  rw [h2]
  have h3 : ∀ y, Nat.blt (K * a) (K * y) = Nat.blt a y := by
    intro y
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
    exact Nat.mul_lt_mul_left hK
  cases Nat.ble b (Nat.mul 2 W)
  · simp only [Bool.false_eq_true, if_false, h3]
    split_ifs <;> simp
  · simp only [if_true, h3]
    split_ifs <;> simp

/-- Real coordinate of the fine point `w`, at `Λ` units per unit. -/
noncomputable def phi (Λ : ℕ) (w : ℝ) : ℝ := w / Λ - 64

theorem phi_mem_Icc (Λ : ℕ) (hΛ : 0 < Λ) (lo hi w : ℝ) (a b : ℝ) (ha : a = (lo + 64) * Λ)
    (hb : b = (hi + 64) * Λ) : phi Λ w ∈ Set.Icc lo hi ↔ a ≤ w ∧ w ≤ b := by
  have h : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  unfold phi
  rw [Set.mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h, div_le_iff₀ h, ha, hb]

theorem mem_holes1 {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) (x : ℕ) :
    x ∈ holes1 p ↔ 1 ≤ x ∧ IsHole P x := by
  unfold holes1 IsHole
  rw [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, B.p]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩

/-- **A successful kernel run is exhaustive.**  If the list check and the run for `(P, H)` return
`true`, then every range-minimal weak cover of `(P, H)` by at most `r` admissible data with the mask
condition contains, for some listed code set `e ∈ ex`, for each code in `e`, a member of that type:
the code is that of canonical data of the same type. -/
theorem run_sound {P H : Finset ℕ} {p h den L r : ℕ} {tris : List Tri} {ex : List (List ℕ)}
    (B : Bits P H p h) (hcfg : cfgOk p den L tris = true)
    (hrun : searchCfg p h L den tris r ex = true)
    (T : Finset Data) (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T)
    (hmc : MaskCond T) (hrm : RangeMin P H T) (hcard : T.card ≤ r) :
    ∃ ee ∈ ex, ∀ i ∈ ee, ∃ d ∈ T, ∃ d0 : Data, Admissible P H d0 ∧ SameType P d d0 ∧
      Canon P H d0 ∧ d0.n ≤ d0.D * den ∧ i = encode d0.c d0.c' d0.n d0.rho d0.rho' := by
  classical
  have C := cfgOk_spec p den L tris hcfg
  rw [searchCfg_eq] at hrun
  obtain ⟨nbar, hbar, hjint⟩ := hmc
  have hLpos : 0 < L := C.Lpos
  -- canonical data of each member
  have hcan : ∀ d : Data, ∃ e : Data, d ∈ T →
      Admissible P H e ∧ Rebased P d e ∧ Canon P H e := by
    intro d
    by_cases hd : d ∈ T
    · obtain ⟨e, he⟩ := exists_canon (hadm d hd)
      exact ⟨e, fun _ => he⟩
    · exact ⟨d, fun c => absurd c hd⟩
  choose cn hcn using hcan
  -- the fine scale
  set K : ℕ := ∏ d ∈ T, d.n with hKdef
  have hKpos : 0 < K := Finset.prod_pos (fun d hd => (hadm d hd).npos)
  have hΛ : 0 < K * L := Nat.mul_pos hKpos hLpos
  set W : ℕ := K * (64 * L) with hWdef
  set S : Data → ℕ := fun d => K * L * d.D / d.n with hSdef
  have hSn : ∀ d ∈ T, S d * d.n = K * L * d.D := by
    intro d hd
    refine Nat.div_mul_cancel ?_
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hd) _) _
  set rr : Data → ℕ → ℤ := fun d x => ⌊d.resid x⌋ with hrrdef
  have hrr : ∀ d ∈ T, ∀ x, InCls P d x → d.resid x = (rr d x : ℚ) := by
    intro d hd x hx
    obtain ⟨z, hz⟩ := (hadm d hd).integral x hx
    simp only [hrrdef, hz, Int.floor_intCast]
  set iv : Data → ℕ → Iv := fun d x =>
    if InCls P d x then clampIv (rr d x) (S d) W else ⟨0, 0⟩ with hivdef
  set hole : ℕ → ℕ := fun k => (holes1 p).getD k 0 with hholedef
  let F : Fam Data :=
    { S := T
      s := S
      lo := fun d k => (iv d (hole k)).a
      hi := fun d k => (iv d (hole k)).b
      code := fun d => (entryD p L (cn d)).i }
  set n := (rangesOf p h L).length with hndef
  have hn : n = (holes1 p).length := length_holes p h L
  have hhole : ∀ k < n, hole k ∈ holes1 p := by
    intro k hk
    have hk' : k < (holes1 p).length := hn ▸ hk
    simp only [hholedef, List.getD_eq_getElem _ _ hk']
    exact List.getElem_mem _
  have hrange : ∀ k < n, (rangesOf p h L).getD k ⟨0, 0⟩ = rangeAt h L (hole k) := by
    intro k hk
    have hk' : k < (holes1 p).length := hn ▸ hk
    have hk'' : k < (rangesOf p h L).length := hk
    simp only [hholedef, List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk'']
    simp [rangesOf]
  -- facts on one range
  have rng : ∀ x, 1 ≤ x → x ≤ 8 →
      (rangeAt h L x).a < (rangeAt h L x).b ∧ (rangeAt h L x).b ≤ 2 * (64 * L) ∧
      (((rangeAt h L x).a : ℕ) : ℝ) = (-(x : ℝ) / zL H x + 64) * L ∧
      (((rangeAt h L x).b : ℕ) : ℝ) = ((x : ℝ) / zR H x + 64) * L := by
    intro x h1 h8
    have hL2 : 2 ∣ L := Nat.dvd_of_mod_eq_zero C.even
    have hL2' : 2 ≤ L := Nat.le_of_dvd hLpos hL2
    have q : ∀ z : ℕ, (z = 1 ∨ z = 2) → 1 ≤ x * L / z ∧ x * L / z ≤ 8 * L ∧
        (((x * L / z : ℕ)) : ℝ) = (x : ℝ) * L / z := by
      intro z hz
      have hdz : z ∣ x * L := by
        rcases hz with rfl | rfl
        · exact one_dvd _
        · exact Dvd.dvd.mul_left hL2 _
      have hge : L ≤ x * L := Nat.le_mul_of_pos_left _ h1
      refine ⟨?_, ?_, ?_⟩
      · rcases hz with rfl | rfl <;> omega
      · exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ h8)
      · rw [Nat.cast_div hdz (by rcases hz with rfl | rfl <;> norm_num)]
        push_cast; rfl
    have ql := q _ (zL_cases H x)
    have qr := q _ (zR_cases H x)
    have ea : (rangeAt h L x).a = 64 * L - x * L / zL H x := by
      show 64 * L - x * L / zlB h x = _
      rw [zlB_eq B]
    have eb : (rangeAt h L x).b = 64 * L + x * L / zR H x := by
      show 64 * L + x * L / zrB h x = _
      rw [zrB_eq B]
    rw [ea, eb]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), ql.2.2]; push_cast; ring
    · rw [Nat.cast_add, qr.2.2]; push_cast; ring
  -- facts on one limit interval
  have lim : ∀ d ∈ T, ∀ x, InCls P d x → ∀ w : ℝ, phi (K * L) w ∈ d.L x ↔
      (((rr d x - 1) * S d + W : ℤ) : ℝ) ≤ w ∧ w ≤ (((rr d x + 1) * S d + W : ℤ) : ℝ) := by
    intro d hd x hx w
    have hnq : (d.n : ℝ) ≠ 0 := by
      have := (hadm d hd).npos; positivity
    have hS : (S d : ℝ) * d.n = K * L * d.D := by exact_mod_cast hSn d hd
    have hS' : (S d : ℝ) = (d.D : ℝ) / d.n * (K * L) := by
      field_simp
      linear_combination hS
    unfold Data.L Data.step
    rw [hrr d hd x hx]
    refine phi_mem_Icc (K * L) hΛ _ _ _ _ _ ?_ ?_
    · push_cast [hWdef]; rw [hS']; ring
    · push_cast [hWdef]; rw [hS']; ring
  have needR : ∀ x, 1 ≤ x → x ≤ 8 → ∀ w : ℝ, phi (K * L) w ∈ R H x ↔
      ((K * (rangeAt h L x).a : ℕ) : ℝ) ≤ w ∧ w ≤ ((K * (rangeAt h L x).b : ℕ) : ℝ) := by
    intro x h1 h8 w
    have rx := rng x h1 h8
    unfold R
    refine phi_mem_Icc (K * L) hΛ _ _ _ _ _ ?_ ?_
    · rw [Nat.cast_mul, rx.2.2.1]; push_cast; ring
    · rw [Nat.cast_mul, rx.2.2.2]; push_cast; ring
  -- membership of a cell in a member
  have cell : ∀ d ∈ T, ∀ k, ∀ z : ℕ, z < 2 * W →
      (z ∈ F.I d k ↔ InCls P d (hole k) ∧ ((rr d (hole k) - 1) * S d + W ≤ (z : ℤ) ∧
        (z : ℤ) + 1 ≤ (rr d (hole k) + 1) * S d + W)) := by
    intro d _ k z hz
    show z ∈ Finset.Ico (iv d (hole k)).a (iv d (hole k)).b ↔ _
    rw [Finset.mem_Ico]
    by_cases hc : InCls P d (hole k)
    · simp only [hivdef, if_pos hc]
      rw [clampIv_mem _ _ _ _ hz]
      exact ⟨fun x => ⟨hc, x⟩, fun x => x.2⟩
    · simp only [hivdef, if_neg hc]
      exact ⟨fun x => absurd x.2 (Nat.not_lt_zero _), fun x => absurd x.1 hc⟩
  have needlt : ∀ k < n, ∀ z, z ∈ Finset.Ico (K * ((rangesOf p h L).getD k ⟨0, 0⟩).a)
        (K * ((rangesOf p h L).getD k ⟨0, 0⟩).b) →
      z < 2 * W ∧ K * (rangeAt h L (hole k)).a ≤ z ∧ z + 1 ≤ K * (rangeAt h L (hole k)).b := by
    intro k hk z hz
    rw [hrange k hk, Finset.mem_Ico] at hz
    have hx := (mem_holes1 B _).1 (hhole k hk)
    have rx := rng _ hx.1 hx.2.1
    have : K * (rangeAt h L (hole k)).b ≤ 2 * W := by
      calc K * (rangeAt h L (hole k)).b ≤ K * (2 * (64 * L)) := Nat.mul_le_mul_left _ rx.2.1
        _ = 2 * W := by rw [hWdef]; ring
    omega
  -- a cell of a member lies, as a real interval, in its limit interval
  have cellL : ∀ d ∈ T, ∀ k < n, ∀ z : ℕ, z < 2 * W → z ∈ F.I d k → ∀ w : ℝ, (z : ℝ) ≤ w →
      w ≤ z + 1 → InCls P d (hole k) ∧ phi (K * L) w ∈ d.L (hole k) := by
    intro d hd k _ z hz hzI w h1 h2
    obtain ⟨hc, a, b⟩ := (cell d hd k z hz).1 hzI
    refine ⟨hc, (lim d hd _ hc w).2 ⟨?_, ?_⟩⟩
    · have : (((rr d (hole k) - 1) * S d + W : ℤ) : ℝ) ≤ ((z : ℤ) : ℝ) := Int.cast_le.2 a
      rw [Int.cast_natCast] at this
      linarith
    · have : ((((z : ℤ) + 1 : ℤ)) : ℝ) ≤ (((rr d (hole k) + 1) * S d + W : ℤ) : ℝ) :=
        Int.cast_le.2 b
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at this
      linarith
  have Pr : Prob F n K (fun k => Finset.Ico (K * ((rangesOf p h L).getD k ⟨0, 0⟩).a)
      (K * ((rangesOf p h L).getD k ⟨0, 0⟩).b)) := by
    refine ⟨hKpos, ?_, ?_, ?_⟩
    · intro d _ k _
      show (iv d (hole k)).b - (iv d (hole k)).a ≤ 2 * S d
      simp only [hivdef]
      split_ifs
      · exact clampIv_len _ _ _
      · simp
    · intro k hk z hz
      have hx := (mem_holes1 B _).1 (hhole k hk)
      have nz := needlt k hk z hz
      have hmid : phi (K * L) ((z : ℝ) + 1 / 2) ∈ R H (hole k) := by
        rw [needR _ hx.1 hx.2.1]
        have a : ((K * (rangeAt h L (hole k)).a : ℕ) : ℝ) ≤ z := by exact_mod_cast nz.2.1
        have b : (z : ℝ) + 1 ≤ ((K * (rangeAt h L (hole k)).b : ℕ) : ℝ) := by exact_mod_cast nz.2.2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨d, hd, hc, hu⟩ := hwc _ hx.2 hx.1 _ hmid
      refine ⟨d, hd, (cell d hd k z nz.1).2 ⟨hc, ?_⟩⟩
      obtain ⟨a, b⟩ := (lim d hd _ hc _).1 hu
      constructor
      · by_contra hcon
        have : (z : ℤ) + 1 ≤ (rr d (hole k) - 1) * S d + W := by omega
        have : ((((z : ℤ) + 1 : ℤ)) : ℝ) ≤ (((rr d (hole k) - 1) * S d + W : ℤ) : ℝ) :=
          Int.cast_le.2 this
        rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at this
        linarith
      · by_contra hcon
        have : (rr d (hole k) + 1) * S d + W ≤ (z : ℤ) := by omega
        have : (((rr d (hole k) + 1) * S d + W : ℤ) : ℝ) ≤ ((z : ℤ) : ℝ) := Int.cast_le.2 this
        rw [Int.cast_natCast] at this
        linarith
    · intro d hd
      have hnc := hrm d hd
      unfold WeakCover at hnc
      push Not at hnc
      obtain ⟨x, hxh, hx1, u, hu, hun⟩ := hnc
      have hxm : x ∈ holes1 p := (mem_holes1 B x).2 ⟨hx1, hxh⟩
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hxm
      have hkn : k < n := by rw [hn]; exact hk
      have hhk : hole k = x := by
        simp only [hholedef, List.getD_eq_getElem _ _ hk, hkx]
      refine ⟨k, hkn, ?_⟩
      -- a cell not covered by the other members
      have ex1 : ∃ z ∈ Finset.Ico (K * ((rangesOf p h L).getD k ⟨0, 0⟩).a)
          (K * ((rangesOf p h L).getD k ⟨0, 0⟩).b), ∀ m' ∈ T, m' ≠ d → z ∉ F.I m' k := by
        by_contra hcon
        push Not at hcon
        have rx := rng x hx1 hxh.1
        set v : ℝ := (u + 64) * ((K * L : ℕ) : ℝ) with hv
        have hΛr : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast hΛ
        have huv : phi (K * L) v = u := by
          unfold phi; rw [hv, mul_div_cancel_right₀ _ hΛr.ne']; ring
        have hvb := (needR x hx1 hxh.1 v).1 (by rw [huv]; exact hu)
        have hv0 : 0 ≤ v := le_trans (Nat.cast_nonneg _) hvb.1
        have hlt : K * (rangeAt h L x).a < K * (rangeAt h L x).b :=
          Nat.mul_lt_mul_of_pos_left rx.1 hKpos
        set z := min ⌊v⌋₊ (K * (rangeAt h L x).b - 1) with hz
        have hz1 : K * (rangeAt h L x).a ≤ z :=
          le_min (Nat.le_floor hvb.1) (by omega)
        have hz2 : z < K * (rangeAt h L x).b := lt_of_le_of_lt (min_le_right _ _) (by omega)
        have hzv : (z : ℝ) ≤ v :=
          le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le hv0)
        have hvz : v ≤ z + 1 := by
          rcases le_total ⌊v⌋₊ (K * (rangeAt h L x).b - 1) with c | c
          · rw [hz, min_eq_left c]; exact (Nat.lt_floor_add_one v).le
          · rw [hz, min_eq_right c]
            have : K * (rangeAt h L x).b - 1 + 1 = K * (rangeAt h L x).b := by omega
            have : ((K * (rangeAt h L x).b - 1 : ℕ) : ℝ) + 1
                = ((K * (rangeAt h L x).b : ℕ) : ℝ) := by exact_mod_cast this
            rw [this]; exact hvb.2
        have hzmem : z ∈ Finset.Ico (K * ((rangesOf p h L).getD k ⟨0, 0⟩).a)
            (K * ((rangesOf p h L).getD k ⟨0, 0⟩).b) := by
          rw [hrange k hkn, hhk, Finset.mem_Ico]; exact ⟨hz1, hz2⟩
        obtain ⟨m', hm', hne, hI⟩ := hcon z hzmem
        have nz := needlt k hkn z hzmem
        obtain ⟨hc, hL⟩ := cellL m' hm' k hkn z nz.1 hI v hzv hvz
        rw [hhk] at hc hL
        rw [huv] at hL
        exact hun m' (Finset.mem_erase.2 ⟨hne, hm'⟩) hc hL
      obtain ⟨z, hz, H1⟩ := ex1
      refine ⟨z, hz, ?_, H1⟩
      have nz := needlt k hkn z hz
      have hx := (mem_holes1 B _).1 (hhole k hkn)
      -- `z` is covered by some member, which must be `d`
      have hmid : phi (K * L) ((z : ℝ) + 1 / 2) ∈ R H (hole k) := by
        rw [needR _ hx.1 hx.2.1]
        have a : ((K * (rangeAt h L (hole k)).a : ℕ) : ℝ) ≤ z := by exact_mod_cast nz.2.1
        have b : (z : ℝ) + 1 ≤ ((K * (rangeAt h L (hole k)).b : ℕ) : ℝ) := by exact_mod_cast nz.2.2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨m', hm', hc, hu'⟩ := hwc _ hx.2 hx.1 _ hmid
      have hI : z ∈ F.I m' k := by
        refine (cell m' hm' k z nz.1).2 ⟨hc, ?_⟩
        obtain ⟨a, b⟩ := (lim m' hm' _ hc _).1 hu'
        constructor
        · by_contra hcon
          have : (z : ℤ) + 1 ≤ (rr m' (hole k) - 1) * S m' + W := by omega
          have : ((((z : ℤ) + 1 : ℤ)) : ℝ) ≤ (((rr m' (hole k) - 1) * S m' + W : ℤ) : ℝ) :=
            Int.cast_le.2 this
          rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at this
          linarith
        · by_contra hcon
          have : (rr m' (hole k) + 1) * S m' + W ≤ (z : ℤ) := by omega
          have : (((rr m' (hole k) + 1) * S m' + W : ℤ) : ℝ) ≤ ((z : ℤ) : ℝ) :=
            Int.cast_le.2 this
          rw [Int.cast_natCast] at this
          linarith
      by_cases e : m' = d
      · exact e ▸ hI
      · exact absurd hI (H1 m' hm' e)
  -- representatives
  have hrep : ∀ d ∈ F.S, (entryD p L (cn d) ∈ genP p h L tris [] ∧
      Rep F n K nbar d (entryD p L (cn d))) ∨ F.s d < K * (L / den) := by
    intro d hd
    change d ∈ T at hd
    obtain ⟨Ae, Rb, Kc⟩ := hcn d hd
    have A := hadm d hd
    have hfl2 : L / den * den = L := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero C.den_dvd)
    by_cases hfl : d.n ≤ d.D * den
    · left
      have hfl' : (cn d).n ≤ (cn d).D * den := by
        refine Nat.le_of_mul_le_mul_right (c := d.D) ?_ (D_pos d A.lt)
        calc (cn d).n * d.D = d.n * (cn d).D := Rb.step
          _ ≤ d.D * den * (cn d).D := Nat.mul_le_mul_right _ hfl
          _ = (cn d).D * den * d.D := by ring
      have hmem := canon_mem B C (cn d) Ae Kc hfl'
      refine ⟨hmem, ?_⟩
      obtain ⟨t, ht, t1, t2, t3⟩ := C.all (cn d).c (cn d).c' (cn d).n Ae.lt Ae.hole'.1
        ((isHoleB_iff B _).2 Ae.hole) ((isHoleB_iff B _).2 Ae.hole') Ae.npos hfl'
      have hdvd : (cn d).n ∣ L * (cn d).D := by
        have := (C.tri t ht).2.2.2
        rw [t1, t2, t3] at this
        exact Nat.dvd_of_mod_eq_zero this
      set sc := L * (cn d).D / (cn d).n with hsc
      have hscn : sc * (cn d).n = L * (cn d).D := Nat.div_mul_cancel hdvd
      have hstep : S d = K * sc := by
        refine Nat.eq_of_mul_eq_mul_right (m := d.n * (cn d).n)
          (Nat.mul_pos A.npos Ae.npos) ?_
        calc S d * (d.n * (cn d).n) = S d * d.n * (cn d).n := by ring
          _ = K * L * (d.D * (cn d).n) := by rw [hSn d hd]; ring
          _ = K * L * (d.n * (cn d).D) := by rw [Nat.mul_comm d.D, Rb.step]
          _ = K * (L * (cn d).D) * d.n := by ring
          _ = K * sc * (d.n * (cn d).n) := by rw [← hscn]; ring
      have hiv : ∀ k < n, (iv d (hole k)).a
            = K * ((entryD p L (cn d)).iv.getD k ⟨0, 0⟩).a ∧
          (iv d (hole k)).b = K * ((entryD p L (cn d)).iv.getD k ⟨0, 0⟩).b := by
        intro k hk
        have hk' : k < (holes1 p).length := hn ▸ hk
        have hget : (entryD p L (cn d)).iv.getD k ⟨0, 0⟩
            = ivAt p (cn d).c (cn d).c' (cn d).n (cn d).D L (cn d).rho (cn d).rho' (hole k) := by
          have : (entryD p L (cn d)).iv = (holes1 p).map
              (ivAt p (cn d).c (cn d).c' (cn d).n (cn d).D L (cn d).rho (cn d).rho') := rfl
          rw [this, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map]
          simp only [hholedef, List.getD_eq_getElem _ _ hk']
        rw [hget]
        unfold ivAt
        have hclsiff : inClsB p (cn d).c (cn d).n (cn d).D (hole k) = true
            ↔ InCls P d (hole k) :=
          (inClsB_iff B (cn d) _).trans (Rb.same.cls _).symm
        by_cases hc : InCls P d (hole k)
        · rw [if_pos (hclsiff.2 hc)]
          simp only [hivdef, if_pos hc]
          have hce := (Rb.same.cls _).1 hc
          have hr : (cn d).resid (hole k) = (rr d (hole k) : ℚ) := by
            rw [← Rb.same.resid]; exact hrr d hd _ hc
          rw [(resid_eq (cn d) Ae.lt _ hce.2 _ hr).1, hstep, hWdef]
          exact clampIv_scale K hKpos _ _ _
        · rw [if_neg (fun x => hc (hclsiff.1 x))]
          simp only [hivdef, if_neg hc]
          simp
      refine ⟨hstep, rfl, ?_, fun k hk => (hiv k hk).1, fun k hk => (hiv k hk).2⟩
      rw [entryD_m]
      have hDe := D_pos (cn d) Ae.lt
      have hD8 : (cn d).D ≤ 8 := by
        have := Ae.hole'.1
        unfold Data.D; omega
      have hdiv : (cn d).D * (2520 / (cn d).D) = 2520 := by
        refine Nat.mul_div_cancel' ?_
        revert hDe hD8
        generalize (cn d).D = D
        intro h1 h2
        interval_cases D <;> norm_num
      have ps := patB_spec (cn d).c' (cn d).n (cn d).D (cn d).rho (cn d).rho' (cn d).D
      rw [maskB_testBit _ _ nbar hDe ps.1 hdiv hbar, ps.2]
      exact ⟨Nat.mod_lt _ hDe, (mod_cond _ _ _ _ _ _).2 ((Rb.mask nbar).1 (hjint d hd))⟩
    · right
      show S d < K * (L / den)
      refine Nat.lt_of_mul_lt_mul_right (a := d.n) ?_
      rw [hSn d hd]
      have h1 : d.D * den < d.n := by omega
      have h2 : 0 < K * (L / den) := by
        refine Nat.mul_pos hKpos (Nat.pos_of_ne_zero (fun c => ?_))
        rw [c, Nat.zero_mul] at hfl2
        omega
      calc K * L * d.D = K * (L / den) * (d.D * den) := by
            conv_lhs => rw [← hfl2]
            ring
        _ < K * (L / den) * d.n := Nat.mul_lt_mul_of_pos_left h1 h2
  have hranges : ∀ v ∈ rangesOf p h L, v.a < v.b := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have := (mem_holes1 B x).1 hx
    exact (rng x this.1 this.2.1).1
  have result := search_sound F K (L / den) nbar r (rangesOf p h L) (genP p h L tris []) ex
    (fun d => entryD p L (cn d)) hranges Pr hrep
    (genP_pairwise C tris [] (fun _ x => x) C.sorted (by simp) (by simp))
    (genP_wf C) hbar hcard hrun
  obtain ⟨ee, hee, H1⟩ := result
  refine ⟨ee, hee, fun i hi => ?_⟩
  obtain ⟨d, hd, hcode, hlow⟩ := H1 i hi
  change d ∈ T at hd
  change K * (L / den) ≤ S d at hlow
  obtain ⟨Ae, Rb, Kc⟩ := hcn d hd
  have hfl : d.n ≤ d.D * den := by
    have hfl2 : L / den * den = L := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero C.den_dvd)
    refine Nat.le_of_mul_le_mul_left (c := K * (L / den)) ?_
      (Nat.mul_pos hKpos (Nat.pos_of_ne_zero (fun c => by
        rw [c, Nat.zero_mul] at hfl2; omega)))
    calc K * (L / den) * d.n ≤ S d * d.n := Nat.mul_le_mul_right _ hlow
      _ = K * L * d.D := hSn d hd
      _ = K * (L / den) * (d.D * den) := by
          conv_lhs => rw [← hfl2]
          ring
  have hfl' : (cn d).n ≤ (cn d).D * den := by
    refine Nat.le_of_mul_le_mul_right (c := d.D) ?_ (D_pos d (hadm d hd).lt)
    calc (cn d).n * d.D = d.n * (cn d).D := Rb.step
      _ ≤ d.D * den * (cn d).D := Nat.mul_le_mul_right _ hfl
      _ = (cn d).D * den * d.D := by ring
  exact ⟨d, hd, cn d, Ae, Rb.same, Kc, hfl', hcode.symm⟩

end J8
