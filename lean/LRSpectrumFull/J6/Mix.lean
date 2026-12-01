/- The split checker for J(6): speeds are split into `k` simple speeds
(`≤ T`) and `c` big speeds (`> T`); the length tests use the mixed sum of sharp Lemma 5 bounds. -/
import LRSpectrumFull.J56.Check

namespace LRSpectrumFull.J6

open LRSpectrumFull.J3 LRSpectrumFull.J56 MeasureTheory Set

/-- `J` cannot be covered by `a` speeds `≥ w` and `c` speeds `> T`. -/
def uncovP (N c T a w : ℕ) (J : Iv) : Bool :=
  !(J.ln == 0) && Nat.ble (2 * (N - 2) * J.ld * (a * (T + 1) + c * w) + 1)
    (J.ln * (N - 2 * (a + c)) * N * w * (T + 1))

theorem mix_good {N c T a w : ℕ} (hN : 2 * (a + c) < N) (hN2 : 2 ≤ N) (hw : 0 < w) {J : Iv}
    (hJ : J.valid) (h : uncovP N c T a w J = true)
    (ss cs : List ℕ) (hs : ss.length = a) (hc : cs.length = c) (hge : ∀ x ∈ ss, w ≤ x)
    (hbig : ∀ x ∈ cs, T < x) :
    ∃ t : ℝ, J.Mem t ∧ ∀ x ∈ ss ++ cs, Good N (x * t) := by
  unfold uncovP at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] at h
  obtain ⟨hln, h⟩ := h
  have hlnpos : 0 < J.ln := Nat.pos_of_ne_zero hln
  have hldpos : 0 < J.ld := Nat.mul_pos hJ.1 hJ.2.1
  set l : ℝ := (J.ln : ℝ) / J.ld with hl
  have hldr : (0 : ℝ) < J.ld := by exact_mod_cast hldpos
  have hl0 : 0 ≤ l := by positivity
  have hhi : J.lo + l = J.hi := (Iv.hi_eq hJ).symm
  have fin : ∀ t ∈ Set.Icc J.lo (J.lo + l), J.Mem t := fun t ht => ⟨ht.1, hhi ▸ ht.2⟩
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNr : (0 : ℝ) < N := by linarith
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set U : ℝ := (T : ℝ) + 1 with hU
  have hUr : (0 : ℝ) < U := by positivity
  have hpos : ∀ x ∈ ss ++ cs, 0 < x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact lt_of_lt_of_le hw (hge x hx)
    · exact lt_of_le_of_lt (Nat.zero_le _) (hbig x hx)
  have mono : ∀ (y x : ℕ), 0 < y → y ≤ x → BndS N x l ≤ BndS N y l := by
    intro y x hy hyx
    have hyr : (0 : ℝ) < y := by exact_mod_cast hy
    have hyxr : (y : ℝ) ≤ x := by exact_mod_cast hyx
    unfold BndS
    have : 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * x)
        ≤ 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * y) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left hyxr (by positivity))
    linarith
  have s1 : (ss.map (fun x => BndS N x l)).sum ≤ (a : ℝ) * BndS N w l := by
    have := List.sum_le_card_nsmul (ss.map (fun x => BndS N x l)) (BndS N w l) (by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact mono w x hw (hge x hx))
    rwa [List.length_map, hs, nsmul_eq_mul] at this
  have s2 : (cs.map (fun x => BndS N x l)).sum ≤ (c : ℝ) * BndS N (T + 1) l := by
    have := List.sum_le_card_nsmul (cs.map (fun x => BndS N x l)) (BndS N (T + 1) l) (by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact mono (T + 1) x (by omega) (hbig x hx))
    rwa [List.length_map, hc, nsmul_eq_mul] at this
  have lt : (a : ℝ) * BndS N w l + (c : ℝ) * BndS N (T + 1) l < l := by
    have h1 : (2 * ((N : ℝ) - 2) * J.ld * (a * U + c * w))
        < J.ln * ((N : ℝ) - 2 * ((a : ℝ) + c)) * N * w * U := by
      have h2 : 2 * (N - 2) * J.ld * (a * (T + 1) + c * w)
          < J.ln * (N - 2 * (a + c)) * N * w * (T + 1) := by omega
      have h3 := (Nat.cast_lt (α := ℝ)).2 h2
      rw [hU]
      push_cast [Nat.cast_sub hN2, Nat.cast_sub hN.le] at h3
      linear_combination h3
    have e : (a : ℝ) * BndS N w l + (c : ℝ) * BndS N (T + 1) l
        = l - (J.ln * ((N : ℝ) - 2 * ((a : ℝ) + c)) * N * w * U
            - 2 * ((N : ℝ) - 2) * J.ld * (a * U + c * w)) / (J.ld * (N : ℝ) ^ 2 * w * U) := by
      unfold BndS
      have : (((T + 1 : ℕ)) : ℝ) = U := by rw [hU]; push_cast; ring
      rw [this, hl]
      field_simp
      ring
    rw [e]
    have : 0 < (J.ln * ((N : ℝ) - 2 * ((a : ℝ) + c)) * N * w * U
            - 2 * ((N : ℝ) - 2) * J.ld * (a * U + c * w)) / (J.ld * (N : ℝ) ^ 2 * w * U) :=
      div_pos (by linarith) (by positivity)
    linarith
  by_contra hno
  have hlt' := le_sum_of_coveredS hN2 J.lo l hl0 (ss ++ cs) hpos (by
    intro t ht
    by_contra hcon
    push Not at hcon
    exact hno ⟨t, fin t ht, hcon⟩)
  rw [List.map_append, List.sum_append] at hlt'
  linarith

/-! ### Semantics -/

/-- Any `k` speeds in `[wmin, T]` and `c` speeds `> T` leave a common good point in `G`. -/
def SemC (N c T k wmin : ℕ) (G : List Iv) : Prop :=
  ∀ ss cs : List ℕ, ss.length = k → cs.length = c → (∀ s ∈ ss, wmin ≤ s ∧ s ≤ T) →
    (∀ w ∈ cs, T < w) → ∃ t : ℝ, MemL G t ∧ ∀ x ∈ ss ++ cs, Good N (x * t)

/-- One simple speed `w`, then `k` simple speeds in `[w, T]` and `c` big ones. -/
def StepC (N c T k : ℕ) (G : List Iv) (w : ℕ) : Prop :=
  ∀ ss cs : List ℕ, ss.length = k → cs.length = c → (∀ s ∈ ss, w ≤ s ∧ s ≤ T) →
    (∀ x ∈ cs, T < x) →
    ∃ t : ℝ, MemL G t ∧ Good N (w * t) ∧ ∀ x ∈ ss ++ cs, Good N (x * t)

def CovC (N c T k : ℕ) (G : List Iv) (lo hi : ℕ) : Prop :=
  ∀ w, lo ≤ w → w < hi → StepC N c T k G w

theorem covC_append {N c T k lo mid hi : ℕ} {G : List Iv} (h1 : CovC N c T k G lo mid)
    (h2 : CovC N c T k G mid hi) : CovC N c T k G lo hi := by
  intro w a b
  rcases lt_or_ge w mid with h | h
  · exact h1 w a h
  · exact h2 w h b

theorem stepC_of_semC {N c T k w : ℕ} {G : List Iv} (hN : 0 < N) (hw : 0 < w) (hG : AllValid G)
    (h : SemC N c T k w (goodL N w G)) : StepC N c T k G w := by
  intro ss cs hs hc hge hbig
  obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := h ss cs hs hc hge hbig
  obtain ⟨h1, h2⟩ := (goodL_sound hN hw hG hI).2 t ht
  exact ⟨t, h1, h2, hg⟩

theorem covC_single {N c T k w : ℕ} {G : List Iv} (hN : 0 < N) (hw : 0 < w) (hG : AllValid G)
    (h : SemC N c T k w (goodL N w G)) : CovC N c T k G w (w + 1) := by
  intro x a b
  have : x = w := by omega
  rw [this]; exact stepC_of_semC hN hw hG h

theorem semC_zero {N c T wmin : ℕ} {G : List Iv} (h : Sem N c (T + 1) G) :
    SemC N c T 0 wmin G := by
  intro ss cs hs hc _ hbig
  have : ss = [] := List.length_eq_zero_iff.1 hs
  subst this
  obtain ⟨t, ht, hg⟩ := h cs hc (fun w hw => hbig w hw)
  exact ⟨t, ht, fun x hx => hg x (by simpa using hx)⟩

def guardC (N c T k hi : ℕ) (G : List Iv) : Bool :=
  Nat.ble (T + 1) hi ||
    match longest G with
    | none => false
    | some J => uncovP N c T (k + 1) hi J

theorem semC_node {N c T k wmin hi : ℕ} {G : List Iv} (hN : 2 * (k + 1 + c) < N)
    (hG : AllValid G) (hm : 0 < wmin) (hg : guardC N c T k hi G = true)
    (hcov : CovC N c T k G wmin hi) : SemC N c T (k + 1) wmin G := by
  intro ss cs hs hc hge hbig
  have hne : ss.toFinset.Nonempty := by
    cases ss with
    | nil => simp at hs
    | cons a l => exact ⟨a, by simp⟩
  set w := ss.toFinset.min' hne with hw
  have hwm : w ∈ ss := List.mem_toFinset.1 (ss.toFinset.min'_mem hne)
  have hmin : ∀ x ∈ ss, w ≤ x := fun x hx => ss.toFinset.min'_le x (List.mem_toFinset.2 hx)
  by_cases hlt : w < hi
  · have hlen' : (ss.erase w).length = k := by
      rw [List.length_erase_of_mem hwm, hs]; rfl
    obtain ⟨t, ht, g1, g2⟩ := hcov w (hge w hwm).1 hlt (ss.erase w) cs hlen' hc
      (fun x hx => ⟨hmin x (List.mem_of_mem_erase hx), (hge x (List.mem_of_mem_erase hx)).2⟩)
      hbig
    refine ⟨t, ht, fun x hx => ?_⟩
    by_cases hxw : x = w
    · rw [hxw]; exact g1
    · apply g2
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ ((List.mem_erase_of_ne hxw).2 hx)
      · exact List.mem_append_right _ hx
  · have hhi : hi ≤ w := not_lt.1 hlt
    unfold guardC at hg
    rw [Bool.or_eq_true, Nat.ble_eq] at hg
    rcases hg with hg | hg
    · have := (hge w hwm).2; omega
    cases hJ : longest G with
    | none => rw [hJ] at hg; simp at hg
    | some J =>
      rw [hJ] at hg
      simp only at hg
      have hJm := longest_mem hJ
      have hhi0 : 0 < hi := by
        rcases Nat.eq_zero_or_pos hi with h0 | h0
        · rw [h0] at hg; simp [uncovP] at hg
        · exact h0
      obtain ⟨t, ht, g⟩ := mix_good hN (by omega) hhi0 (hG J hJm) hg ss cs hs hc
        (fun x hx => le_trans hhi (hmin x hx)) hbig
      exact ⟨t, ⟨J, hJm, ht⟩, g⟩

/-! ### Range skip -/

def reachC (N c T k w : ℕ) (I : Iv) (z : ℕ) : Option ℕ :=
  match piece1 N w I z with
  | none => none
  | some P => bif uncovP N c T k w P then some (((z + 1) * N - 1) * P.bd / (N * P.bn)) else none

def skipC (N c T k w : ℕ) (G : List Iv) : Option ℕ :=
  G.findSome? (fun I => (List.range' (zlo w I) (zlen w I)).findSome? (reachC N c T k w I))

theorem skipC_sound {N c T k w B : ℕ} (hN : 2 * (k + c) < N) (hN2 : 2 ≤ N) (hw : 0 < w)
    {G : List Iv} (hG : AllValid G) (h : skipC N c T k w G = some B) :
    ∀ w', w ≤ w' → w' ≤ max B w → StepC N c T k G w' := by
  have hN0 : 0 < N := by omega
  obtain ⟨I, hI, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨z, _, h⟩ := List.exists_of_findSome?_eq_some h
  unfold reachC at h
  cases hP : piece1 N w I z with
  | none => rw [hP] at h; simp at h
  | some P =>
    rw [hP] at h
    simp only at h
    cases hb : uncovP N c T k w P with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb] at h
      simp only [cond_true, Option.some.injEq] at h
      obtain ⟨hPv, hPs⟩ := piece1_sound hN0 hw (hG I hI) hP
      have hlo := piece1_lo hN0 hw (hG I hI) hP
      intro w' h1 h2 ss cs hs hc hge hbig
      obtain ⟨t, ht, hg⟩ := mix_good hN hN2 hw hPv hb ss cs hs hc
        (fun x hx => le_trans h1 (hge x hx).1) hbig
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

def loopC (N c T k hi : ℕ) (G : List Iv) (child : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => Nat.ble hi w
  | f + 1, w =>
    bif Nat.ble hi w then true else
      match skipC N c T k w G with
      | some B => loopC N c T k hi G child f (max B w + 1)
      | none => child w && loopC N c T k hi G child f (w + 1)

theorem loopC_sound {N c T k hi : ℕ} {G : List Iv} {child : ℕ → Bool} (hN : 2 * (k + c) < N)
    (hN2 : 2 ≤ N) (hG : AllValid G) (hc : ∀ w, 0 < w → child w = true → StepC N c T k G w) :
    ∀ f w, 0 < w → loopC N c T k hi G child f w = true → CovC N c T k G w hi := by
  intro f
  induction f with
  | zero =>
    intro w _ h x a b
    rw [loopC, Nat.ble_eq] at h; omega
  | succ f ih =>
    intro w hw h x a b
    rw [loopC] at h
    cases hb : Nat.ble hi w with
    | true => rw [Nat.ble_eq] at hb; omega
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      cases hs : skipC N c T k w G with
      | some B =>
        rw [hs] at h
        rcases le_or_gt x (max B w) with h1 | h1
        · exact skipC_sound hN hN2 hw hG hs x a h1
        · exact ih (max B w + 1) (by omega) h x h1 b
      | none =>
        rw [hs] at h
        simp only [Bool.and_eq_true] at h
        rcases eq_or_lt_of_le a with h1 | h1
        · rw [← h1]; exact hc w hw h.1
        · exact ih (w + 1) (by omega) h.2 x h1 b

/-! ### The recursive split checker -/

/-- Bound on the smallest of `a` simple speeds (with `c` big ones) on the piece `J`. -/
def topC (N c T a : ℕ) (J : Iv) : ℕ :=
  bif Nat.ble (J.ln * (N - 2 * (a + c)) * N * (T + 1)) (2 * c * (N - 2) * J.ld) then T + 1
  else min (2 * (N - 2) * a * (T + 1) * J.ld /
    (J.ln * (N - 2 * (a + c)) * N * (T + 1) - 2 * c * (N - 2) * J.ld) + 1) (T + 1)

/-- `runC N plo c T k wmin G`: `k` simple speeds `≥ wmin` and `c` big speeds. -/
def runC (N plo c T : ℕ) : ℕ → ℕ → List Iv → Bool
  | 0, _, G => run N plo c (T + 1) G
  | k + 1, wmin, G =>
    match longest G with
    | none => false
    | some J =>
      !(J.ln == 0) && guardC N c T k (topC N c T (k + 1) J) G &&
        loopC N c T k (topC N c T (k + 1) J) G
          (fun w => runC N plo c T k w (goodL N w G)) (topC N c T (k + 1) J - wmin) wmin

theorem runC_sound {N plo c T : ℕ} (hp : 0 < plo) (h4 : 4 < N) :
    ∀ (k wmin : ℕ) (G : List Iv), 2 * (k + c) < N → 0 < wmin → AllValid G →
      runC N plo c T k wmin G = true → SemC N c T k wmin G := by
  intro k
  induction k with
  | zero =>
    intro wmin G hN _ hG h
    rw [runC] at h
    exact semC_zero (run_sound hp _ _ _ (by omega) h4 (by omega) hG h)
  | succ k ih =>
    intro wmin G hN hm hG h
    rw [runC] at h
    cases hJ : longest G with
    | none => rw [hJ] at h; simp at h
    | some J =>
      rw [hJ] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨_, hg⟩, hl⟩ := h
      refine semC_node hN hG hm hg ?_
      exact loopC_sound (by omega) (by omega) hG
        (fun w hw hcw => stepC_of_semC (by omega) hw hG
          (ih w _ (by omega) hw (goodL_valid (by omega) hw hG) hcw)) _ _ hm hl

/-! ### Chunking -/

def childC (N plo c T k : ℕ) (G : List Iv) (w : ℕ) : Bool := runC N plo c T k w (goodL N w G)

theorem covC_chunk {N plo c T k lo hi : ℕ} {G : List Iv} (hp : 0 < plo) (h4 : 4 < N)
    (hN : 2 * (k + c) < N) (hG : AllValid G) (hlo : 0 < lo)
    (h : loopC N c T k hi G (childC N plo c T k G) (hi - lo) lo = true) :
    CovC N c T k G lo hi :=
  loopC_sound hN (by omega) hG (fun w hw hc => stepC_of_semC (by omega) hw hG
    (runC_sound hp h4 _ _ _ hN hw (goodL_valid (by omega) hw hG) hc)) _ _ hlo h

end LRSpectrumFull.J6
