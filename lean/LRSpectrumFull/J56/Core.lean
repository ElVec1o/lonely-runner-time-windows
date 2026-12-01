/- Finite part of J(k), general k: semantics of a search node, the big-speed threshold
(sharp Lemma 5), the lazy / range-skip test and the divisibility leaf. -/
import LRSpectrumFull.J56.Lemma5S
import LRSpectrumFull.J3.Checker

namespace LRSpectrumFull.J56

open LRSpectrumFull.J3 MeasureTheory Set

/-- `t` lies in one of the pieces. -/
def MemL (G : List Iv) (t : ℝ) : Prop := ∃ I ∈ G, I.Mem t

def AllValid (G : List Iv) : Prop := ∀ I ∈ G, I.valid

/-- Any `r` speeds `≥ wmin` are simultaneously good at some point of `G`. -/
def Sem (N r wmin : ℕ) (G : List Iv) : Prop :=
  ∀ ws : List ℕ, ws.length = r → (∀ w ∈ ws, wmin ≤ w) →
    ∃ t : ℝ, MemL G t ∧ ∀ w ∈ ws, Good N (w * t)

/-- The same with one more speed `w`, followed by `r` speeds `≥ w`. -/
def Step (N r : ℕ) (G : List Iv) (w : ℕ) : Prop :=
  ∀ ws : List ℕ, ws.length = r → (∀ x ∈ ws, w ≤ x) →
    ∃ t : ℝ, MemL G t ∧ Good N (w * t) ∧ ∀ x ∈ ws, Good N (x * t)

def Cov (N r : ℕ) (G : List Iv) (lo hi : ℕ) : Prop :=
  ∀ w, lo ≤ w → w < hi → Step N r G w

theorem cov_append {N r lo mid hi : ℕ} {G : List Iv} (h1 : Cov N r G lo mid)
    (h2 : Cov N r G mid hi) : Cov N r G lo hi := by
  intro w a b
  rcases lt_or_ge w mid with h | h
  · exact h1 w a h
  · exact h2 w h b

theorem cov_one {N r w : ℕ} {G : List Iv} (h : Step N r G w) : Cov N r G w (w + 1) := by
  intro x a b
  have : x = w := by omega
  rw [this]; exact h

/-- Threshold: `s+1` speeds, all at least this, cannot cover a piece of length `ln/ld`. -/
def thrS (N s ln ld : ℕ) : ℕ :=
  bif s == 0 then 2 * ld / (N * ln) + 1
  else 2 * (s + 1) * (N - 2) * ld / (N * (N - 2 * (s + 1)) * ln) + 1

/-- `s+1` speeds `≥ w` cannot cover the piece `J`. -/
def bigP (N s w : ℕ) (J : Iv) : Bool := !(J.ln == 0) && Nat.ble (thrS N s J.ln J.ld) w

/-- A piece that is too long for its speeds has a common good point. -/
theorem bigS {N s : ℕ} (hN : 2 * (s + 1) < N) {J : Iv} (hJ : J.valid) (hln : J.ln ≠ 0)
    (ws : List ℕ) (hlen : ws.length = s + 1) (hbig : ∀ x ∈ ws, thrS N s J.ln J.ld ≤ x) :
    ∃ t : ℝ, J.Mem t ∧ ∀ w ∈ ws, Good N (w * t) := by
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlnpos : 0 < J.ln := Nat.pos_of_ne_zero hln
  have hldpos : 0 < J.ld := Nat.mul_pos hJ.1 hJ.2.1
  set l : ℝ := (J.ln : ℝ) / J.ld with hl
  have hl0 : 0 ≤ l := by positivity
  have hlpos : 0 < l := by
    have : (0 : ℝ) < J.ln := by exact_mod_cast hlnpos
    have : (0 : ℝ) < J.ld := by exact_mod_cast hldpos
    positivity
  have hhi : J.lo + l = J.hi := (Iv.hi_eq hJ).symm
  have fin : ∀ t ∈ Set.Icc J.lo (J.lo + l), J.Mem t := fun t ht => ⟨ht.1, hhi ▸ ht.2⟩
  have hNr0 : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlnr : (0 : ℝ) < J.ln := by exact_mod_cast hlnpos
  have hldr : (0 : ℝ) < J.ld := by exact_mod_cast hldpos
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    match ws, hlen with
    | [w], _ =>
      have ht : 2 * J.ld / (N * J.ln) + 1 ≤ w := by
        have := hbig w List.mem_cons_self
        simpa [thrS] using this
      have hw0 : 0 < w := lt_of_lt_of_le (Nat.succ_pos _) ht
      have h2 := lt_of_div_succ_le (Nat.mul_pos hN0 hlnpos) ht
      have h2r : (2 : ℝ) * J.ld ≤ w * (N * J.ln) := by exact_mod_cast h2.le
      have h3 : 2 ≤ (N : ℝ) * w * l := by
        rw [hl, ← mul_div_assoc, le_div_iff₀ hldr]
        linear_combination h2r
      obtain ⟨t, htm, hg⟩ := lemma6 (N := N) hN2 hw0 J.lo l hl0 h3
      refine ⟨t, fin t htm, fun x hx => ?_⟩
      have : x = w := by simpa using hx
      rw [this]; exact hg
  · set k : ℕ := s + 1 with hk
    have h2k : 2 * k < N := hN
    have h2kr : (2 : ℝ) * k < N := by exact_mod_cast h2k
    have hNk : (0 : ℝ) < (N : ℝ) - 2 * k := by linarith
    set W : ℕ := thrS N s J.ln J.ld with hW
    have hWdef : W = 2 * k * (N - 2) * J.ld / (N * (N - 2 * k) * J.ln) + 1 := by
      have : (s == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hW]; unfold thrS; rw [this]; rfl
    have hWpos : 0 < W := lt_of_lt_of_eq (Nat.succ_pos _) hWdef.symm
    have h2 := lt_of_div_succ_le (w := W)
      (Nat.mul_pos (Nat.mul_pos hN0 (Nat.sub_pos_of_lt h2k)) hlnpos) (le_of_eq hWdef.symm)
    have h2r : (2 : ℝ) * k * ((N : ℝ) - 2) * J.ld
        < W * (N * ((N : ℝ) - 2 * k) * J.ln) := by
      have h4 : ((N - 2 * k : ℕ) : ℝ) = (N : ℝ) - 2 * k := by
        rw [Nat.cast_sub h2k.le]; push_cast; ring
      have h5 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub hN2]; push_cast; ring
      rw [← h4, ← h5]; exact_mod_cast h2
    have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
    have hsum : ((ws).map (fun w => BndS N w l)).sum < l := by
      have hle : ∀ b ∈ ws.map (fun w => BndS N w l), b ≤ BndS N W l := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
        have hxW : (W : ℝ) ≤ x := by exact_mod_cast hbig x hx
        unfold BndS
        have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        have : 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * x)
            ≤ 2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * W) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity)
            (mul_le_mul_of_nonneg_left hxW (by positivity))
        linarith
      have h5 := List.sum_le_card_nsmul _ _ hle
      rw [List.length_map, hlen, nsmul_eq_mul] at h5
      refine lt_of_le_of_lt h5 ?_
      have h6 : (k : ℝ) * (2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * W))
          < l * ((N : ℝ) - 2 * k) / N := by
        rw [hl, ← mul_div_assoc, div_mul_eq_mul_div, div_div,
          div_lt_div_iff₀ (by positivity) (by positivity)]
        have := mul_lt_mul_of_pos_left h2r hNr0
        linear_combination this
      have e : (k : ℝ) * BndS N W l
          = (k : ℝ) * (2 * ((N : ℝ) - 2) / ((N : ℝ) ^ 2 * W)) + 2 * k * l / N := by
        unfold BndS; ring
      have e2 : l * ((N : ℝ) - 2 * k) / N + 2 * k * l / N = l := by
        field_simp; ring
      rw [e]; linarith
    by_contra hno
    have hlt' := le_sum_of_coveredS hN2 J.lo l hl0 ws
      (fun x hx => lt_of_lt_of_le hWpos (hbig x hx)) (by
        intro t ht
        by_contra hc
        push Not at hc
        exact hno ⟨t, fin t ht, hc⟩)
    linarith

theorem bigP_iff {N s w : ℕ} {J : Iv} (h : bigP N s w J = true) :
    J.ln ≠ 0 ∧ thrS N s J.ln J.ld ≤ w := by
  simpa only [bigP, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] using h

/-! ### Search node with at least two speeds -/

/-- Assemble a node from a covered range of smallest speeds. -/
theorem sem_of_cov {N r wmin hi : ℕ} {G : List Iv} (hN : 2 * (r + 1) < N) (hG : AllValid G)
    {J : Iv} (hJ : J ∈ G) (hln : J.ln ≠ 0) (hthr : thrS N r J.ln J.ld ≤ hi)
    (hc : Cov N r G wmin hi) : Sem N (r + 1) wmin G := by
  intro ws hlen hge
  have hne : ws.toFinset.Nonempty := by
    cases ws with
    | nil => simp at hlen
    | cons a l => exact ⟨a, by simp⟩
  set w := ws.toFinset.min' hne with hw
  have hwm : w ∈ ws := List.mem_toFinset.1 (ws.toFinset.min'_mem hne)
  have hmin : ∀ x ∈ ws, w ≤ x := fun x hx => ws.toFinset.min'_le x (List.mem_toFinset.2 hx)
  by_cases hlt : w < hi
  · have hlen' : (ws.erase w).length = r := by
      rw [List.length_erase_of_mem hwm, hlen]; rfl
    obtain ⟨t, ht, g1, g2⟩ := hc w (hge w hwm) hlt (ws.erase w) hlen'
      (fun x hx => hmin x (List.mem_of_mem_erase hx))
    refine ⟨t, ht, fun x hx => ?_⟩
    by_cases hxw : x = w
    · rw [hxw]; exact g1
    · exact g2 x ((List.mem_erase_of_ne hxw).2 hx)
  · obtain ⟨t, ht, hg⟩ := bigS hN (hG J hJ) hln ws hlen
      (fun x hx => le_trans hthr (le_trans (not_lt.1 hlt) (hmin x hx)))
    exact ⟨t, ⟨J, hJ, ht⟩, hg⟩

theorem goodL_valid {N w : ℕ} (hN : 0 < N) (hw : 0 < w) {G : List Iv} (hG : AllValid G) :
    AllValid (goodL N w G) := fun _ hI => (goodL_sound hN hw hG hI).1

theorem step_of_sem {N r w : ℕ} {G : List Iv} (hN : 0 < N) (hw : 0 < w) (hG : AllValid G)
    (h : Sem N r w (goodL N w G)) : Step N r G w := by
  intro ws hlen hge
  obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := h ws hlen hge
  obtain ⟨h1, h2⟩ := (goodL_sound hN hw hG hI).2 t ht
  exact ⟨t, h1, h2, hg⟩

/-! ### Lazy test and range skip -/

theorem piece1_lo {N w z : ℕ} (hN : 0 < N) (hw : 0 < w) {I J : Iv} (hI : I.valid)
    (h : piece1 N w I z = some J) :
    (z : ℝ) + 1 / N ≤ w * J.lo := by
  have hNw : 0 < N * w := Nat.mul_pos hN hw
  have key : ((z * N + 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ) ≤ J.lo := by
    unfold piece1 at h
    simp only at h
    set p : ℕ × ℕ := bif Nat.ble ((z * N + 1) * I.ad) (I.an * (N * w))
      then (I.an, I.ad) else (z * N + 1, N * w) with hp
    set q : ℕ × ℕ := bif Nat.ble (I.bn * (N * w)) (((z + 1) * N - 1) * I.bd)
      then (I.bn, I.bd) else ((z + 1) * N - 1, N * w) with hq
    cases hc : Nat.ble (p.1 * q.2) (q.1 * p.2)
    · rw [hc] at h; simp at h
    rw [hc] at h
    simp only [cond_true, Option.some.injEq] at h
    subst h
    show ((z * N + 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ) ≤ (p.1 : ℝ) / p.2
    rw [hp]
    cases hc' : Nat.ble ((z * N + 1) * I.ad) (I.an * (N * w))
    · simp only [cond_false]; exact le_refl _
    · simp only [cond_true]
      rw [Nat.ble_eq] at hc'
      exact ratio_le hNw hI.1 hc'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have := mul_le_mul_of_nonneg_left key hwr.le
  have e : (w : ℝ) * (((z * N + 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ)) = z + 1 / N := by
    push_cast; field_simp
  rwa [e] at this

def zlo (w : ℕ) (I : Iv) : ℕ := w * I.an / I.ad - 1
def zlen (w : ℕ) (I : Iv) : ℕ := w * I.bn / I.bd + 2 - zlo w I

/-- Reach of the range skip given by the piece in window `z`, if it is long enough. -/
def reach (N s w : ℕ) (I : Iv) (z : ℕ) : Option ℕ :=
  match piece1 N w I z with
  | none => none
  | some P => bif bigP N s w P then some (((z + 1) * N - 1) * P.bd / (N * P.bn)) else none

/-- Lazy test with range skip: `s+1` further speeds. -/
def skip (N s w : ℕ) (G : List Iv) : Option ℕ :=
  G.findSome? (fun I => (List.range' (zlo w I) (zlen w I)).findSome? (reach N s w I))

theorem skip_sound {N s w B : ℕ} (hN : 2 * (s + 1) < N) (hw : 0 < w) {G : List Iv}
    (hG : AllValid G) (h : skip N s w G = some B) :
    ∀ w', w ≤ w' → w' ≤ max B w → Step N (s + 1) G w' := by
  have hN0 : 0 < N := by omega
  obtain ⟨I, hI, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨z, _, h⟩ := List.exists_of_findSome?_eq_some h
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

/-- Run over the smallest speed `w ∈ [w, hi)`, skipping whole ranges closed by the lazy test. -/
def loop (N s hi : ℕ) (G : List Iv) (child : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => Nat.ble hi w
  | f + 1, w =>
    bif Nat.ble hi w then true else
      match skip N s w G with
      | some B => loop N s hi G child f (max B w + 1)
      | none => child w && loop N s hi G child f (w + 1)

theorem loop_sound {N s hi : ℕ} {G : List Iv} {child : ℕ → Bool} (hN : 2 * (s + 1) < N)
    (hG : AllValid G) (hc : ∀ w, 0 < w → child w = true → Step N (s + 1) G w) :
    ∀ f w, 0 < w → loop N s hi G child f w = true → Cov N (s + 1) G w hi := by
  intro f
  induction f with
  | zero =>
    intro w _ h x a b
    rw [loop, Nat.ble_eq] at h; omega
  | succ f ih =>
    intro w hw h x a b
    rw [loop] at h
    cases hb : Nat.ble hi w with
    | true => rw [Nat.ble_eq] at hb; omega
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      cases hs : skip N s w G with
      | some B =>
        rw [hs] at h
        rcases le_or_gt x (max B w) with h1 | h1
        · exact skip_sound hN hw hG hs x a h1
        · exact ih (max B w + 1) (by omega) h x h1 b
      | none =>
        rw [hs] at h
        simp only [Bool.and_eq_true] at h
        rcases eq_or_lt_of_le a with h1 | h1
        · rw [← h1]; exact hc w hw h.1
        · exact ih (w + 1) (by omega) h.2 x h1 b

/-! ### The last speed: divisibility leaf -/

/-- A pivot `1/q`, `q ≤ N`, is good for every `w` not divisible by `q`. -/
theorem pivot_good {N q w : ℕ} (hq : 0 < q) (hqN : q ≤ N) (h : ¬ q ∣ w) :
    Good N (w * (1 / (q : ℝ))) := by
  have e : (w : ℝ) * (1 / (q : ℝ)) = (w : ℝ) / q := by ring
  rw [e]
  have hr0 : 0 < w % q := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
  have hr1 : w % q < q := Nat.mod_lt _ hq
  have hw := Nat.div_add_mod w q
  set k := w / q
  set r := w % q
  refine good_of_nat (z := k) (by omega) hq ?_ ?_
  · have h1 : q ≤ r * N := le_trans hqN (Nat.le_mul_of_pos_left _ hr0)
    calc (k * N + 1) * q = q * k * N + q := by ring
      _ ≤ q * k * N + r * N := by omega
      _ = w * N := by rw [← hw]; ring
  · have h2 : r * N + q ≤ q * N := by
      have h3 : (r + 1) * N ≤ q * N := Nat.mul_le_mul_right _ hr1
      have h4 : (r + 1) * N = r * N + N := by ring
      omega
    calc w * N + q = q * k * N + (r * N + q) := by rw [← hw]; ring
      _ ≤ q * k * N + q * N := by omega
      _ = (k + 1) * N * q := by ring

/-- The point `1/q` lies in `I`. -/
def inIv (q : ℕ) (I : Iv) : Bool := Nat.ble (I.an * q) I.ad && Nat.ble I.bd (q * I.bn)

def hasPt (G : List Iv) (q : ℕ) : Bool := G.any (inIv q)

theorem inIv_mem {q : ℕ} (hq : 0 < q) {I : Iv} (hI : I.valid) (h : inIv q I = true) :
    I.Mem (1 / (q : ℝ)) := by
  unfold inIv at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  have e : (1 : ℝ) / q = ((1 : ℕ) : ℝ) / (q : ℕ) := by simp
  constructor
  · rw [e]; exact ratio_le hI.1 hq (by omega)
  · rw [e]; exact ratio_le hq hI.2.1 (by rw [Nat.one_mul, Nat.mul_comm]; exact h.2)

theorem hasPt_mem {G : List Iv} {q : ℕ} (hq : 0 < q) (hG : AllValid G) (h : hasPt G q = true) :
    MemL G (1 / (q : ℝ)) := by
  obtain ⟨I, hI, h⟩ := List.any_eq_true.1 h
  exact ⟨I, hI, inIv_mem hq (hG I hI) h⟩

/-- `w` has a good point somewhere in `G`. -/
def anyGood (N w : ℕ) (G : List Iv) : Bool :=
  G.any (fun I => (List.range' (zlo w I) (zlen w I)).any (fun z => (piece1 N w I z).isSome))

theorem anyGood_sound {N w : ℕ} (hN : 0 < N) (hw : 0 < w) {G : List Iv} (hG : AllValid G)
    (h : anyGood N w G = true) : ∃ t : ℝ, MemL G t ∧ Good N (w * t) := by
  obtain ⟨I, hI, h⟩ := List.any_eq_true.1 h
  obtain ⟨z, _, h⟩ := List.any_eq_true.1 h
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hPv, hPs⟩ := piece1_sound hN hw (hG I hI) hP
  have : P.Mem P.lo := ⟨le_refl _, ratio_le hPv.1 hPv.2.1 hPv.2.2⟩
  exact ⟨P.lo, ⟨I, hI, (hPs _ this).1⟩, (hPs _ this).2⟩

/-- The last speed is a multiple of every pivot (from `plo` to `N`) lying in `G`. -/
def dstep (N plo : ℕ) (G : List Iv) : ℕ :=
  ((List.range' plo (N + 1 - plo)).filter (hasPt G)).foldl Nat.lcm 1

theorem foldl_lcm_dvd (w : ℕ) : ∀ (l : List ℕ) (a : ℕ), a ∣ w → (∀ q ∈ l, q ∣ w) →
    l.foldl Nat.lcm a ∣ w := by
  intro l
  induction l with
  | nil => intro a h _; exact h
  | cons x l ih =>
    intro a h h'
    exact ih _ (Nat.lcm_dvd h (h' x List.mem_cons_self))
      (fun q hq => h' q (List.mem_cons_of_mem _ hq))

/-- Multiples of `M` in `[lo, lo']`, i.e. below `hi`, all satisfy `f`. -/
def mults (M lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' ((lo + M - 1) / M) ((hi + M - 1) / M - (lo + M - 1) / M)).all (fun j => f (j * M))

theorem mults_sound {M lo hi w : ℕ} {f : ℕ → Bool} (hM : 0 < M) (h : mults M lo hi f = true)
    (hd : M ∣ w) (h1 : lo ≤ w) (h2 : w < hi) : f w = true := by
  obtain ⟨j, hj⟩ := hd
  have a : (lo + M - 1) / M ≤ j := by
    have : (lo + M - 1) / M < j + 1 := by
      rw [Nat.div_lt_iff_lt_mul hM]
      have : (j + 1) * M = M * j + M := by ring
      omega
    omega
  have b : j < (hi + M - 1) / M := by
    have : j + 1 ≤ (hi + M - 1) / M := by
      rw [Nat.le_div_iff_mul_le hM]
      have : (j + 1) * M = M * j + M := by ring
      omega
    omega
  have := List.all_eq_true.1 h j (by rw [List.mem_range'_1]; omega)
  rwa [Nat.mul_comm, ← hj] at this

def leafB (N plo wmin : ℕ) (G : List Iv) : Bool :=
  match longest G with
  | none => false
  | some J =>
    !(J.ln == 0) && !(dstep N plo G == 0) &&
      mults (dstep N plo G) wmin (thrS N 0 J.ln J.ld) (fun w => anyGood N w G)

theorem leafB_sound {N plo wmin : ℕ} (hN : 2 < N) (hp : 0 < plo) (hm : 0 < wmin) {G : List Iv}
    (hG : AllValid G) (h : leafB N plo wmin G = true) : Sem N 1 wmin G := by
  have hN0 : 0 < N := by omega
  unfold leafB at h
  cases hJ : longest G with
  | none => rw [hJ] at h; simp at h
  | some J =>
    rw [hJ] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨hln, hM⟩, hall⟩ := h
    have hJm := longest_mem hJ
    intro ws hlen hge
    match ws, hlen with
    | [w], _ =>
      have hw : wmin ≤ w := hge w List.mem_cons_self
      have hw0 : 0 < w := lt_of_lt_of_le hm hw
      have fin : ∀ t, MemL G t → Good N (w * t) →
          ∃ t : ℝ, MemL G t ∧ ∀ x ∈ [w], Good N (x * t) := fun t a b =>
        ⟨t, a, fun x hx => by
          have : x = w := by simpa using hx
          rw [this]; exact b⟩
      by_cases hd : dstep N plo G ∣ w
      · by_cases hlt : w < thrS N 0 J.ln J.ld
        · have := mults_sound (Nat.pos_of_ne_zero hM) hall hd hw hlt
          obtain ⟨t, a, b⟩ := anyGood_sound hN0 hw0 hG this
          exact fin t a b
        · obtain ⟨t, a, b⟩ := bigS (N := N) (s := 0) (by omega) (hG J hJm) hln [w] rfl
            (fun x hx => by
              have : x = w := by simpa using hx
              rw [this]; omega)
          exact ⟨t, ⟨J, hJm, a⟩, b⟩
      · have : ¬ ∀ q ∈ (List.range' plo (N + 1 - plo)).filter (hasPt G), q ∣ w :=
          fun c => hd (foldl_lcm_dvd w _ 1 (one_dvd _) c)
        push Not at this
        obtain ⟨q, hq, hqd⟩ := this
        rw [List.mem_filter, List.mem_range'_1] at hq
        exact fin _ (hasPt_mem (by omega) hG hq.2)
          (pivot_good (by omega) (by omega) hqd)

end LRSpectrumFull.J56
