/- Soundness of the kernel checker `LRSpectrumFull.J7.Kernel`, reducing to `J9.JAt`. -/
import LRSpectrumFull.J7.Kernel
import LRSpectrumFull.J56.Reduce

namespace LRSpectrumFull.J7

open LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

def Q.toIv (q : Q) : Iv := ⟨q.an, q.ad, q.bn, q.bd⟩
def ofIv (I : Iv) : Q := ⟨I.an, I.ad, I.bn, I.bd⟩

@[simp] theorem toIv_ofIv (I : Iv) : (ofIv I).toIv = I := rfl

abbrev tl (G : List Q) : List Iv := G.map Q.toIv

theorem tl_cons (i : Q) (G : List Q) : tl (i :: G) = i.toIv :: tl G := rfl

theorem frc_eq {α : Sort _} (n : ℕ) (k : ℕ → α) : frc n k = k n := by
  cases n <;> rfl

@[simp] theorem ite'_true {α : Sort _} (x y : α) : ite' true x y = x := rfl
@[simp] theorem ite'_false {α : Sort _} (x y : α) : ite' false x y = y := rfl

theorem lnQ_eq (q : Q) : lnQ q = q.toIv.ln := rfl
theorem ldQ_eq (q : Q) : ldQ q = q.toIv.ld := rfl

/-! ### One piece -/

theorem pieceK_eq {α : Sort _} {N : ℕ} (hN : 2 ≤ N) (w z : ℕ) (i : Q) (no : α) (yes : Q → α) :
    pieceK N (N * w) z i no yes =
      match piece1 N w i.toIv z with
      | none => no
      | some P => yes (ofIv P) := by
  have e : z * N + 1 + (N - 2) = (z + 1) * N - 1 := by
    have : (z + 1) * N = z * N + N := by ring
    omega
  unfold pieceK
  rw [frc_eq, frc_eq]
  have e' : Nat.add (Nat.add (Nat.mul z N) 1) (Nat.sub N 2) = (z + 1) * N - 1 := e
  rw [e']
  unfold piece1 finK
  simp only [Q.toIv, Nat.mul_eq, Nat.add_eq]
  cases h1 : Nat.ble ((z * N + 1) * i.ad) (i.an * (N * w)) <;>
  cases h2 : Nat.ble (i.bn * (N * w)) (((z + 1) * N - 1) * i.bd) <;>
  simp only [ite'_true, ite'_false, cond_true, cond_false]
  all_goals
    first
    | (cases h3 : Nat.ble ((z * N + 1) * (N * w)) (((z + 1) * N - 1) * (N * w)) <;> rfl)
    | (cases h3 : Nat.ble ((z * N + 1) * i.bd) (i.bn * (N * w)) <;> rfl)
    | (cases h3 : Nat.ble (i.an * (N * w)) (((z + 1) * N - 1) * i.ad) <;> rfl)
    | (cases h3 : Nat.ble (i.an * i.bd) (i.bn * i.ad) <;> rfl)

/-! ### The good set -/

def zlo' (w : ℕ) (q : Q) : ℕ := w * q.an / q.ad
def zcnt (w : ℕ) (q : Q) : ℕ := w * q.bn / q.bd + 1 - zlo' w q

def pc (N w : ℕ) (q : Q) (z : ℕ) : Option Q := (piece1 N w q.toIv z).map ofIv

def goodP (N w : ℕ) (G : List Q) : List Q :=
  G.flatMap fun q => (List.range' (zlo' w q) (zcnt w q)).filterMap (pc N w q)

theorem zdown_eq {α : Sort _} {N : ℕ} (hN : 2 ≤ N) (w lo : ℕ) (i : Q) (k : List Q → α) :
    ∀ (c : ℕ) (acc : List Q),
      zdown N (N * w) lo i k c acc = k ((List.range' lo c).filterMap (pc N w i) ++ acc) := by
  intro c
  induction c with
  | zero => intro acc; rfl
  | succ c ih =>
    intro acc
    show pieceK N (N * w) (lo + c) i (zdown N (N * w) lo i k c acc)
      (fun P => zdown N (N * w) lo i k c (P :: acc)) = _
    rw [pieceK_eq hN, List.range'_concat, List.filterMap_append, Nat.one_mul]
    cases h : piece1 N w i.toIv (lo + c) with
    | none => simp [ih, pc, h]
    | some P => simp [ih, pc, h]

theorem goodGo_eq {α : Sort _} {N : ℕ} (hN : 2 ≤ N) (w : ℕ) :
    ∀ (G : List Q) (k : List Q → α), goodGo N (N * w) w G k = k (goodP N w G) := by
  intro G
  induction G with
  | nil => intro k; rfl
  | cons i G ih =>
    intro k
    show goodGo N (N * w) w G (fun rest => frc (w * i.an / i.ad) fun lo =>
      frc (w * i.bn / i.bd + 1 - lo) fun cnt => zdown N (N * w) lo i k cnt rest) = _
    rw [ih]
    simp only [frc_eq]
    rw [zdown_eq hN]
    rfl

theorem goodK_eq {α : Sort _} {N : ℕ} (hN : 2 ≤ N) (w : ℕ) (G : List Q) (k : List Q → α) :
    goodK N w G k = k (goodP N w G) := by
  unfold goodK
  rw [frc_eq]
  exact goodGo_eq hN w G k

theorem goodP_sound {N w : ℕ} (hN : 0 < N) (hw : 0 < w) {G : List Q} (hG : AllValid (tl G)) :
    AllValid (tl (goodP N w G)) ∧
    ∀ I ∈ tl (goodP N w G), ∀ t, I.Mem t → MemL (tl G) t ∧ Good N (w * t) := by
  have key : ∀ I ∈ tl (goodP N w G), ∃ q ∈ G, ∃ z, piece1 N w q.toIv z = some I := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hI
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨z, _, hz⟩ := List.mem_filterMap.1 hp
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact ⟨q, hq, z, by simpa using hP⟩
  constructor
  · intro I hI
    obtain ⟨q, hq, z, h⟩ := key I hI
    exact (piece1_sound hN hw (hG _ (List.mem_map.2 ⟨q, hq, rfl⟩)) h).1
  · intro I hI t ht
    obtain ⟨q, hq, z, h⟩ := key I hI
    have hqm : q.toIv ∈ tl G := List.mem_map.2 ⟨q, hq, rfl⟩
    have := (piece1_sound hN hw (hG _ hqm) h).2 t ht
    exact ⟨⟨q.toIv, hqm, this.1⟩, this.2⟩

theorem step_of_semP {N r w : ℕ} {G : List Q} (hN : 0 < N) (hw : 0 < w) (hG : AllValid (tl G))
    (h : Sem N r w (tl (goodP N w G))) : Step N r (tl G) w := by
  intro ws hlen hge
  obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := h ws hlen hge
  obtain ⟨h1, h2⟩ := (goodP_sound hN hw hG).2 I hI t ht
  exact ⟨t, h1, h2, hg⟩

/-! ### Longest piece -/

theorem longGo_eq {α : Sort _} (k : Q → α) :
    ∀ (G : List Q) (I : Q), ∃ J : Q, longGo G k I = k J ∧ J.toIv = (tl G).foldl pick I.toIv := by
  intro G
  induction G with
  | nil => intro I; exact ⟨I, rfl, rfl⟩
  | cons X G ih =>
    intro I
    have e : longGo (X :: G) k I
        = ite' (Nat.ble (X.toIv.ln * I.toIv.ld) (I.toIv.ln * X.toIv.ld))
            (longGo G k I) (longGo G k X) := rfl
    rw [e, tl_cons, List.foldl_cons]
    unfold pick
    cases h : Nat.ble (X.toIv.ln * I.toIv.ld) (I.toIv.ln * X.toIv.ld)
    · simp only [ite'_false, cond_false]; exact ih X
    · simp only [ite'_true, cond_true]; exact ih I

theorem longK_true {G : List Q} {k : Q → Bool} (h : longK G false k = true) :
    ∃ J : Q, longest (tl G) = some J.toIv ∧ k J = true := by
  cases G with
  | nil => exact absurd h (by show ¬ (false = true); simp)
  | cons I G =>
    obtain ⟨J, e, hJ⟩ := longGo_eq k G I
    refine ⟨J, ?_, ?_⟩
    · rw [hJ]; rfl
    · rw [← e]; exact h

/-! ### Big pieces -/

theorem thrK_thrS {N s : ℕ} (J : Q) :
    thrK (c1 N s) (c2 N s) J = thrS N s J.toIv.ln J.toIv.ld := by
  unfold thrK thrS c1 c2
  cases s with
  | zero => rfl
  | succ s => rfl

theorem bigK_bigP {N s w : ℕ} {P : Q} (h : bigK (c1 N s) (w * c2 N s) P = true) :
    bigP N s w P.toIv = true := by
  unfold bigK at h
  rw [Nat.ble_eq] at h
  change c1 N s * P.toIv.ld + 1 ≤ w * c2 N s * P.toIv.ln at h
  have hpos : 0 < w * c2 N s * P.toIv.ln := lt_of_lt_of_le (Nat.succ_pos _) h
  have hln : P.toIv.ln ≠ 0 := by
    intro e; rw [e, Nat.mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  have hc : c2 N s ≠ 0 := by
    intro e; rw [e, Nat.mul_zero, Nat.zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
  unfold bigP
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq]
  refine ⟨hln, ?_⟩
  rw [← thrK_thrS]
  unfold thrK
  rw [lnQ_eq, ldQ_eq]
  have : c1 N s * P.toIv.ld / (c2 N s * P.toIv.ln) < w := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hln)),
      ← Nat.mul_assoc]
    omega
  exact this

/-! ### Skip -/

/-- A value returned by the search comes from an actual long piece. -/
def Hit (N s w : ℕ) (G : List Q) (v : ℕ) : Prop :=
  ∃ q ∈ G, ∃ z B, reach N s w q.toIv z = some B ∧ v = max B w + 1

theorem zup_sound {N s w : ℕ} (hN : 2 ≤ N) {G : List Q} {i : Q} (hi : i ∈ G) {r : ℕ}
    (hr : r = 0 ∨ Hit N s w G r) :
    ∀ cnt z, zup N (N * w) w (c1 N s) (w * c2 N s) i r cnt z = 0 ∨
      Hit N s w G (zup N (N * w) w (c1 N s) (w * c2 N s) i r cnt z) := by
  intro cnt
  induction cnt with
  | zero => intro z; exact hr
  | succ c ih =>
    intro z
    have e : zup N (N * w) w (c1 N s) (w * c2 N s) i r (c + 1) z
        = pieceK N (N * w) z i (frc (z + 1) (zup N (N * w) w (c1 N s) (w * c2 N s) i r c))
          (fun P => ite' (bigK (c1 N s) (w * c2 N s) P)
            (Nat.succ (Nat.max (((z + 1) * N - 1) * P.bd / (N * P.bn)) w))
            (frc (z + 1) (zup N (N * w) w (c1 N s) (w * c2 N s) i r c))) := rfl
    rw [e, pieceK_eq hN]
    cases hP : piece1 N w i.toIv z with
    | none => simp only [frc_eq]; exact ih _
    | some P =>
      simp only [frc_eq]
      cases hb : bigK (c1 N s) (w * c2 N s) (ofIv P)
      · simp only [ite'_false]; exact ih _
      · simp only [ite'_true]
        refine Or.inr ⟨i, hi, z, ((z + 1) * N - 1) * P.bd / (N * P.bn), ?_, rfl⟩
        have := bigK_bigP hb
        rw [toIv_ofIv] at this
        unfold reach
        rw [hP]
        simp only [this, cond_true]

theorem scan_sound {N s w : ℕ} (hN : 2 ≤ N) {G : List Q} :
    ∀ l : List A, (∀ e ∈ l, e.q ∈ G) →
      scan N (N * w) w (c1 N s) (w * c2 N s) l = 0 ∨
      Hit N s w G (scan N (N * w) w (c1 N s) (w * c2 N s) l) := by
  intro l
  induction l with
  | nil => intro _; exact Or.inl rfl
  | cons a l ih =>
    intro h
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have e : scan N (N * w) w (c1 N s) (w * c2 N s) (a :: l)
        = ite' (Nat.ble a.t w)
          (frc (w * a.q.an / a.q.ad) fun lo =>
           frc (w * a.q.bn / a.q.bd + 1 - lo) fun cnt =>
           zup N (N * w) w (c1 N s) (w * c2 N s) a.q
             (scan N (N * w) w (c1 N s) (w * c2 N s) l) cnt lo)
          (scan N (N * w) w (c1 N s) (w * c2 N s) l) := rfl
    rw [e]
    cases Nat.ble a.t w
    · simp only [ite'_false]; exact ih'
    · simp only [ite'_true, frc_eq]
      exact zup_sound hN (h a List.mem_cons_self) ih' _ _

theorem annot_eq {α : Sort _} (a b : ℕ) :
    ∀ (G : List Q) (k : List A → α), ∃ l : List A, annot a b G k = k l ∧ ∀ e ∈ l, e.q ∈ G := by
  intro G
  induction G with
  | nil => intro k; exact ⟨[], rfl, by simp⟩
  | cons i G ih =>
    intro k
    have e : annot a b (i :: G) k = annot a b G (fun rest =>
        ite' (Nat.beq (lnQ i) 0) (k rest) (frc (thrK a b i) fun t => k (⟨t, i⟩ :: rest))) := rfl
    obtain ⟨l, h1, h2⟩ := ih (fun rest =>
        ite' (Nat.beq (lnQ i) 0) (k rest) (frc (thrK a b i) fun t => k (⟨t, i⟩ :: rest)))
    rw [e, h1]
    cases Nat.beq (lnQ i) 0
    · refine ⟨⟨thrK a b i, i⟩ :: l, by simp only [ite'_false, frc_eq], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2 x hx)
    · exact ⟨l, rfl, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

theorem skipK_sound {N s w tmin : ℕ} {on : Bool} (hN : 2 ≤ N) {G : List Q} {l : List A}
    (hl : ∀ e ∈ l, e.q ∈ G) :
    skipK N (c1 N s) (c2 N s) tmin on l w = 0 ∨
      Hit N s w G (skipK N (c1 N s) (c2 N s) tmin on l w) := by
  unfold skipK
  cases (on && Nat.ble tmin w)
  · exact Or.inl rfl
  · simp only [ite'_true, frc_eq]
    exact scan_sound hN l hl

/-- Range closed by one long piece (as `J56.skip_sound`, from the piece itself). -/
theorem reach_sound {N s w B z : ℕ} (hN : 2 * (s + 1) < N) (hw : 0 < w) {G : List Iv}
    (hG : AllValid G) {I : Iv} (hI : I ∈ G) (h : reach N s w I z = some B) :
    ∀ w', w ≤ w' → w' ≤ max B w → Step N (s + 1) G w' := by
  have hN0 : 0 < N := by omega
  unfold reach at h
  cases hP : piece1 N w I z with
  | none => rw [hP] at h; simp at h
  | some P =>
    rw [hP] at h
    simp only at h
    cases hb : bigP N s w P with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb] at h
      simp only [cond_true, Option.some.injEq] at h
      obtain ⟨hln, hthr⟩ := bigP_iff hb
      obtain ⟨hPv, hPs⟩ := piece1_sound hN0 hw (hG I hI) hP
      have hlo := piece1_lo hN0 hw (hG I hI) hP
      intro w' h1 h2 ws hlen hge
      obtain ⟨t, ht, hg⟩ := bigS hN hPv hln ws hlen
        (fun x hx => le_trans hthr (le_trans h1 (hge x hx)))
      refine ⟨t, ⟨I, hI, (hPs t ht).1⟩, ?_, hg⟩
      rcases eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]; exact (hPs t ht).2
      have hB : w' ≤ B := by
        rcases le_total B w with h4 | h4
        · rw [max_eq_right h4] at h2; omega
        · rwa [max_eq_left h4] at h2
      have hBm : B * (N * P.bn) ≤ ((z + 1) * N - 1) * P.bd := by
        rw [← h]; exact Nat.div_mul_le_self _ _
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
      have hwr : (0 : ℝ) < w := by exact_mod_cast hw
      have hbd : (0 : ℝ) < P.bd := by exact_mod_cast hPv.2.1
      have h1N : 1 ≤ (z + 1) * N := Nat.mul_pos (by omega) hN0
      have hup : (B : ℝ) * P.hi ≤ (z : ℝ) + 1 - 1 / N := by
        have hr : (B : ℝ) * (N * P.bn) ≤ (((z : ℝ) + 1) * N - 1) * P.bd := by
          have := (Nat.cast_le (α := ℝ)).2 hBm
          push_cast [Nat.cast_sub h1N] at this
          exact this
        have e : (z : ℝ) + 1 - 1 / N = (((z : ℝ) + 1) * N - 1) / N := by field_simp
        rw [e, Iv.hi, ← mul_div_assoc, div_le_div_iff₀ hbd hNr]
        linear_combination hr
      have hPlo0 : 0 ≤ P.lo := by unfold Iv.lo; positivity
      have ht0 : 0 ≤ t := le_trans hPlo0 ht.1
      have hw'r : (w : ℝ) ≤ w' := by exact_mod_cast h1
      have hBr : (w' : ℝ) ≤ B := by exact_mod_cast hB
      refine ⟨(z : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast]
        exact le_trans hlo (le_trans (mul_le_mul_of_nonneg_left ht.1 hwr.le)
          (mul_le_mul_of_nonneg_right hw'r ht0))
      · rw [Int.cast_natCast]
        exact le_trans (mul_le_mul hBr ht.2 ht0 (Nat.cast_nonneg _)) hup

/-! ### The loop -/

theorem loopK_sound {N s hi : ℕ} {G : List Q} {skip : ℕ → ℕ} {child : ℕ → Bool}
    (hN : 2 * (s + 1) < N) (hG : AllValid (tl G))
    (hs : ∀ w, skip w = 0 ∨ Hit N s w G (skip w))
    (hc : ∀ w, 0 < w → child w = true → Step N (s + 1) (tl G) w) :
    ∀ f w, 0 < w → loopK hi skip child f w = true → Cov N (s + 1) (tl G) w hi := by
  intro f
  induction f with
  | zero =>
    intro w _ h x a b
    change Nat.ble hi w = true at h
    rw [Nat.ble_eq] at h; omega
  | succ f ih =>
    intro w hw h x a b
    have e : loopK hi skip child (f + 1) w = ite' (Nat.ble hi w) true
        (@Nat.rec (fun _ => Bool) (ite' (child w) (frc (w + 1) (loopK hi skip child f)) false)
          (fun m _ => loopK hi skip child f (Nat.succ m)) (skip w)) := rfl
    rw [e] at h
    cases hb : Nat.ble hi w with
    | true => rw [Nat.ble_eq] at hb; omega
    | false =>
      rw [hb] at h
      simp only [ite'_false] at h
      rcases hs w with h0 | ⟨q, hq, z, B, hr, hv⟩
      · rw [h0] at h
        change ite' (child w) (frc (w + 1) (loopK hi skip child f)) false = true at h
        cases hcw : child w
        · rw [hcw] at h; exact Bool.noConfusion h
        rw [hcw, ite'_true, frc_eq] at h
        rcases eq_or_lt_of_le a with h1 | h1
        · rw [← h1]; exact hc w hw hcw
        · exact ih (w + 1) (by omega) h x h1 b
      · rw [hv] at h
        change loopK hi skip child f (max B w + 1) = true at h
        rcases le_or_gt x (max B w) with h1 | h1
        · exact reach_sound hN hw hG (List.mem_map.2 ⟨q, hq, rfl⟩) hr x a h1
        · exact ih (max B w + 1) (by omega) h x h1 b

theorem rangeK_sound {N s lo hi : ℕ} {G : List Q} {J : Q} {child : ℕ → Bool}
    (hN : 2 * (s + 1) < N) (hG : AllValid (tl G))
    (hc : ∀ w, 0 < w → child w = true → Step N (s + 1) (tl G) w)
    (hlo : 0 < lo) (h : rangeK N s lo hi G J child = true) : Cov N (s + 1) (tl G) lo hi := by
  unfold rangeK at h
  simp only [frc_eq] at h
  obtain ⟨l, e, hl⟩ := annot_eq (c1 N s) (c2 N s) G (fun l =>
    loopK hi (skipK N (c1 N s) (c2 N s) (thrK (c1 N s) (c2 N s) J)
      (Nat.ble (Nat.add (Nat.mul (c1 N s) N) 1) (Nat.mul (c2 N s) (Nat.sub N 2))) l)
      child (Nat.sub hi lo) lo)
  rw [e] at h
  exact loopK_sound hN hG (fun w => skipK_sound (by omega) hl) hc _ _ hlo h

/-! ### The leaf -/

theorem hasPtK_eq (q : ℕ) : ∀ G : List Q, hasPtK q G = hasPt (tl G) q := by
  intro G
  induction G with
  | nil => rfl
  | cons i G ih =>
    have e : hasPtK q (i :: G) = ite' (inIv q i.toIv) true (hasPtK q G) := rfl
    rw [e, ih]
    unfold hasPt
    rw [tl_cons, List.any_cons]
    cases inIv q i.toIv <;> rfl

theorem dstepK_eq (G : List Q) : ∀ (cnt q acc : ℕ),
    dstepK G cnt q acc = ((List.range' q cnt).filter (hasPt (tl G))).foldl Nat.lcm acc := by
  intro cnt
  induction cnt with
  | zero => intro q acc; rfl
  | succ c ih =>
    intro q acc
    have e : dstepK G (c + 1) q acc = ite' (hasPtK q G)
        (frc (acc * q / Nat.gcd acc q) fun a => frc (q + 1) fun q' => dstepK G c q' a)
        (frc (q + 1) fun q' => dstepK G c q' acc) := rfl
    rw [e, hasPtK_eq, List.range'_succ, List.filter_cons]
    cases hasPt (tl G) q
    · simp only [ite'_false, frc_eq, Bool.false_eq_true, if_false]; exact ih _ _
    · simp only [ite'_true, frc_eq, if_true, List.foldl_cons]; exact ih _ _

theorem zany_sound {N w : ℕ} (hN : 2 ≤ N) {i : Q} {r : Bool} : ∀ cnt z,
    zany N (N * w) i r cnt z = true →
    r = true ∨ ∃ y, z ≤ y ∧ y < z + cnt ∧ (piece1 N w i.toIv y).isSome = true := by
  intro cnt
  induction cnt with
  | zero => intro z h; exact Or.inl h
  | succ c ih =>
    intro z h
    have e : zany N (N * w) i r (c + 1) z = pieceK N (N * w) z i
        (frc (z + 1) (zany N (N * w) i r c)) (fun _ => true) := rfl
    rw [e, pieceK_eq hN] at h
    cases hP : piece1 N w i.toIv z with
    | none =>
      rw [hP] at h
      simp only [frc_eq] at h
      rcases ih _ h with h | ⟨y, a, b, c⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, by omega, by omega, c⟩
    | some P => exact Or.inr ⟨z, le_refl _, by omega, by rw [hP]; rfl⟩

theorem anyK_sound {N w : ℕ} (hN : 2 ≤ N) {G : List Q} (h : anyK N w G = true) :
    anyGood N w (tl G) = true := by
  unfold anyK at h
  rw [frc_eq] at h
  change @List.rec Q (fun _ => Bool) false
    (fun i _ ih =>
      frc (w * i.an / i.ad) fun lo =>
      frc (w * i.bn / i.bd + 1 - lo) fun cnt =>
      zany N (N * w) i ih cnt lo) G = true at h
  induction G with
  | nil => exact Bool.noConfusion h
  | cons i G ih =>
    simp only [frc_eq] at h ih
    unfold anyGood
    rw [tl_cons, List.any_cons, Bool.or_eq_true]
    rcases zany_sound hN _ _ h with h | ⟨y, a, b, c⟩
    · exact Or.inr (ih h)
    · refine Or.inl (List.any_eq_true.2 ⟨y, ?_, c⟩)
      rw [List.mem_range'_1]
      unfold zlo zlen zlo
      change w * i.an / i.ad - 1 ≤ y ∧
        y < w * i.an / i.ad - 1 + (w * i.bn / i.bd + 2 - (w * i.an / i.ad - 1))
      omega

theorem multsK_sound {f : ℕ → Bool} {M : ℕ} : ∀ cnt a, multsK f M cnt a = true →
    (List.range' a cnt).all (fun j => f (j * M)) = true := by
  intro cnt
  induction cnt with
  | zero => intro a _; rfl
  | succ c ih =>
    intro a h
    have e : multsK f M (c + 1) a
        = ite' (frc (a * M) f) (frc (a + 1) (multsK f M c)) false := rfl
    rw [e] at h
    simp only [frc_eq] at h
    cases hf : f (a * M)
    · rw [hf] at h; exact Bool.noConfusion h
    rw [hf, ite'_true] at h
    rw [List.range'_succ, List.all_cons, hf, Bool.true_and]
    exact ih _ h

theorem foldl_lcm_ne : ∀ (l : List ℕ) (a : ℕ), a ≠ 0 → (∀ q ∈ l, q ≠ 0) →
    l.foldl Nat.lcm a ≠ 0 := by
  intro l
  induction l with
  | nil => intro a h _; exact h
  | cons x l ih =>
    intro a h h'
    exact ih _ (Nat.lcm_ne_zero h (h' x List.mem_cons_self))
      (fun q hq => h' q (List.mem_cons_of_mem _ hq))

theorem leafK_sound {N plo wmin : ℕ} (hN : 2 < N) (hp : 0 < plo) (hm : 0 < wmin) {G : List Q}
    (hG : AllValid (tl G)) (h : leafK N plo wmin G = true) : Sem N 1 wmin (tl G) := by
  refine leafB_sound hN hp hm hG ?_
  unfold leafK at h
  obtain ⟨J, hJ, h⟩ := longK_true h
  cases hln : Nat.beq (lnQ J) 0
  swap
  · rw [hln] at h; exact Bool.noConfusion h
  rw [hln, ite'_false, frc_eq, thrK_thrS] at h
  have hln' : J.toIv.ln ≠ 0 := by
    intro e
    have : Nat.beq (lnQ J) 0 = true := by rw [lnQ_eq, e]; rfl
    rw [this] at hln; exact Bool.noConfusion hln
  have hM : dstep N plo (tl G) ≠ 0 := by
    unfold dstep
    refine foldl_lcm_ne _ _ one_ne_zero (fun q hq => ?_)
    rw [List.mem_filter, List.mem_range'_1] at hq
    omega
  unfold leafB
  rw [hJ]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  refine ⟨⟨hln', hM⟩, ?_⟩
  unfold mults
  cases ht : Nat.ble (thrS N 0 J.toIv.ln J.toIv.ld) wmin
  swap
  · rw [Nat.ble_eq] at ht
    have : (thrS N 0 J.toIv.ln J.toIv.ld + dstep N plo (tl G) - 1) / dstep N plo (tl G)
        - (wmin + dstep N plo (tl G) - 1) / dstep N plo (tl G) = 0 :=
      Nat.sub_eq_zero_of_le (Nat.div_le_div_right (by omega))
    rw [this]; rfl
  rw [ht, ite'_false, frc_eq, dstepK_eq] at h
  change ite' (Nat.beq (dstep N plo (tl G)) 0) false _ = true at h
  cases hz : Nat.beq (dstep N plo (tl G)) 0
  swap
  · rw [hz] at h; exact Bool.noConfusion h
  rw [hz, ite'_false] at h
  simp only [frc_eq] at h
  have := multsK_sound _ _ h
  rw [List.all_eq_true] at this ⊢
  intro j hj
  exact anyK_sound (by omega) (this j hj)

/-! ### The recursion -/

theorem runK_sound {N plo : ℕ} (hp : 0 < plo) : ∀ (r wmin : ℕ) (G : List Q), 2 * r < N →
    4 < N → 0 < wmin → AllValid (tl G) → runK N plo r wmin G = true → Sem N r wmin (tl G) := by
  intro r
  induction r with
  | zero => intro wmin G _ _ _ _ h; exact Bool.noConfusion h
  | succ r ih =>
    intro wmin G hr h4 hm hG h
    have hN0 : 0 < N := by omega
    cases r with
    | zero => exact leafK_sound (by omega) hp hm hG h
    | succ s =>
      change sortedK N s wmin G (fun w => goodK N w G (runK N plo (s + 1) w)) = true at h
      unfold sortedK at h
      obtain ⟨J, hJ, h⟩ := longK_true h
      cases hln : Nat.beq (lnQ J) 0
      swap
      · rw [hln] at h; exact Bool.noConfusion h
      rw [hln, ite'_false, frc_eq] at h
      change rangeK N s wmin (thrK (c1 N (s + 1)) (c2 N (s + 1)) J) G J _ = true at h
      rw [thrK_thrS] at h
      have hln' : J.toIv.ln ≠ 0 := by
        intro e
        have : Nat.beq (lnQ J) 0 = true := by rw [lnQ_eq, e]; rfl
        rw [this] at hln; exact Bool.noConfusion hln
      refine sem_of_cov (r := s + 1) (by omega) hG (longest_mem hJ) hln' le_rfl ?_
      refine rangeK_sound (by omega) hG (fun w hw hc => ?_) hm h
      rw [goodK_eq (by omega)] at hc
      exact step_of_semP hN0 hw hG
        (ih w _ (by omega) h4 hw (goodP_sound hN0 hw hG).1 hc)

/-! ### Paths, chunks, assembly -/

def pathP (N : ℕ) : List ℕ → List Q → List Q
  | [], G => G
  | w :: p, G => pathP N p (goodP N w G)

theorem pathK_eq {α : Sort _} {N : ℕ} (hN : 2 ≤ N) : ∀ (p : List ℕ) (G : List Q) (k : List Q → α),
    pathK N p G k = k (pathP N p G) := by
  intro p
  induction p with
  | nil => intro G k; rfl
  | cons w p ih =>
    intro G k
    change goodK N w G (fun G' => pathK N p G' k) = _
    rw [goodK_eq hN, ih]; rfl

theorem pathP_valid {N : ℕ} (hN : 0 < N) : ∀ (p : List ℕ) (G : List Q), (∀ w ∈ p, 0 < w) →
    AllValid (tl G) → AllValid (tl (pathP N p G)) := by
  intro p
  induction p with
  | nil => intro G _ h; exact h
  | cons w p ih =>
    intro G hp h
    exact ih _ (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (goodP_sound hN (hp w List.mem_cons_self) h).1

theorem pathP_snoc (N w : ℕ) : ∀ (p : List ℕ) (G : List Q),
    pathP N (p ++ [w]) G = goodP N w (pathP N p G) := by
  intro p
  induction p with
  | nil => intro G; rfl
  | cons a p ih => intro G; exact ih _

theorem windowK_tl (k m : ℕ) : tl (windowK k m) = window k m := rfl

/-- The node reached by the path `p` from the window of `J(7)` at `m`. -/
noncomputable abbrev node (m : ℕ) (p : List ℕ) : List Iv := tl (pathP (m + 8) p (windowK 7 m))

theorem node_valid {m : ℕ} (hm : 0 < m) {p : List ℕ} (hp : ∀ w ∈ p, 0 < w) :
    AllValid (node m p) :=
  pathP_valid (by omega) p _ hp (by rw [windowK_tl]; exact window_valid (by omega) hm)

theorem cov_chunkK {m N plo s lo hi : ℕ} {p : List ℕ} (hN : N = m + 8) (hm : 0 < m)
    (hp : ∀ w ∈ p, 0 < w) (hplo : 0 < plo) (hs : 2 * (s + 2) < N) (hlo : 0 < lo)
    (h : chunkK N plo p (windowK 7 m) s lo hi = true) : Cov N (s + 1) (node m p) lo hi := by
  subst hN
  have hG := node_valid hm hp
  unfold chunkK at h
  rw [pathK_eq (by omega)] at h
  obtain ⟨J, _, h⟩ := longK_true h
  refine rangeK_sound (by omega) hG (fun w hw hc => ?_) hlo h
  change goodK (m + 8) w _ (runK (m + 8) plo (s + 1) w) = true at hc
  rw [goodK_eq (by omega)] at hc
  exact step_of_semP (by omega) hw hG
    (runK_sound hplo _ _ _ (by omega) (by omega) hw (goodP_sound (by omega) hw hG).1 hc)

theorem sem_subK {m N plo r wmin : ℕ} {p : List ℕ} (hN : N = m + 8) (hm : 0 < m)
    (hp : ∀ w ∈ p, 0 < w) (hplo : 0 < plo) (hr : 2 * r < N) (hw : 0 < wmin)
    (h : subK N plo p (windowK 7 m) r wmin = true) : Sem N r wmin (node m p) := by
  subst hN
  unfold subK at h
  rw [pathK_eq (by omega)] at h
  exact runK_sound hplo _ _ _ hr (by omega) hw (node_valid hm hp) h

/-- A single smallest speed whose subtree was proved separately. -/
theorem cov_singleK {m N r w : ℕ} {p : List ℕ} (hN : N = m + 8) (hm : 0 < m)
    (hp : ∀ x ∈ p, 0 < x) (hw : 0 < w) (h : Sem N r w (node m (p ++ [w]))) :
    Cov N r (node m p) w (w + 1) := by
  subst hN
  refine cov_one (step_of_semP (by omega) hw (node_valid hm hp) ?_)
  unfold node at h
  rwa [pathP_snoc] at h

theorem sem_nodeK {m N s wmin hi : ℕ} {p : List ℕ} (hN : N = m + 8) (hm : 0 < m)
    (hp : ∀ w ∈ p, 0 < w) (hs : 2 * (s + 2) < N)
    (hg : guardK N p (windowK 7 m) s hi = true) (hc : Cov N (s + 1) (node m p) wmin hi) :
    Sem N (s + 2) wmin (node m p) := by
  subst hN
  refine sem_node hs (node_valid hm hp) ?_ hc
  unfold guardK at hg
  rw [pathK_eq (by omega)] at hg
  obtain ⟨J, hJ, h⟩ := longK_true hg
  cases hln : Nat.beq (lnQ J) 0
  swap
  · rw [hln] at h; exact Bool.noConfusion h
  rw [hln, ite'_false, Nat.ble_eq] at h
  change thrK (c1 (m + 8) (s + 1)) (c2 (m + 8) (s + 1)) J ≤ hi at h
  rw [thrK_thrS] at h
  have hln' : J.toIv.ln ≠ 0 := by
    intro e
    have : Nat.beq (lnQ J) 0 = true := by rw [lnQ_eq, e]; rfl
    rw [this] at hln; exact Bool.noConfusion hln
  unfold guardB node
  rw [hJ]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq]
  exact ⟨hln', h⟩

/-- From the root node to the real statement for `J(7)` at `m`. -/
theorem jat7_of_root {m N : ℕ} (hN : N = m + 8) (hm : 0 < m)
    (h : Sem N 7 (m + 1) (node m [])) (w : Fin 7 → ℕ) (hw : ∀ i, 0 < w i) :
    LRSpectrumFull.J9.JAt 7 m w := by
  subst hN
  exact jat_of_finOK hm h w hw

end LRSpectrumFull.J7
