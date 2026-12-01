/- J(3), finite part: a Bool checker on `ℕ`-encoded rationals and its soundness proof. -/
import LRSpectrumFull.J3.Measure

namespace LRSpectrumFull.J3

/-- A closed interval `[an/ad, bn/bd]`. -/
structure Iv where
  an : ℕ
  ad : ℕ
  bn : ℕ
  bd : ℕ

def Iv.valid (I : Iv) : Prop := 0 < I.ad ∧ 0 < I.bd ∧ I.an * I.bd ≤ I.bn * I.ad

noncomputable def Iv.lo (I : Iv) : ℝ := (I.an : ℝ) / I.ad
noncomputable def Iv.hi (I : Iv) : ℝ := (I.bn : ℝ) / I.bd
def Iv.Mem (I : Iv) (t : ℝ) : Prop := I.lo ≤ t ∧ t ≤ I.hi

/-- Length numerator and denominator. -/
def Iv.ln (I : Iv) : ℕ := I.bn * I.ad - I.an * I.bd
def Iv.ld (I : Iv) : ℕ := I.ad * I.bd

/-- The part of `I` on which `w t ∈ [z + 1/N, z + 1 - 1/N]`. -/
def piece1 (N w : ℕ) (I : Iv) (z : ℕ) : Option Iv :=
  let p : ℕ × ℕ := bif Nat.ble ((z * N + 1) * I.ad) (I.an * (N * w))
    then (I.an, I.ad) else (z * N + 1, N * w)
  let q : ℕ × ℕ := bif Nat.ble (I.bn * (N * w)) (((z + 1) * N - 1) * I.bd)
    then (I.bn, I.bd) else ((z + 1) * N - 1, N * w)
  bif Nat.ble (p.1 * q.2) (q.1 * p.2) then some ⟨p.1, p.2, q.1, q.2⟩ else none

/-- Good set of the speed `w` inside `I` (an under-approximation is all that soundness needs). -/
def goodIv (N w : ℕ) (I : Iv) : List Iv :=
  (List.range' (w * I.an / I.ad - 1) (w * I.bn / I.bd + 2 - (w * I.an / I.ad - 1))).filterMap
    (piece1 N w I)

def goodL (N w : ℕ) (G : List Iv) : List Iv := G.flatMap (goodIv N w)

def pick (I J : Iv) : Iv := bif Nat.ble (J.ln * I.ld) (I.ln * J.ld) then I else J

def longest : List Iv → Option Iv
  | [] => none
  | I :: G => some (G.foldl pick I)

/-- Threshold beyond which `r+1` speeds cannot cover an interval of length `ln/ld`. -/
def thr (N r ln ld : ℕ) : ℕ :=
  bif r == 0 then 2 * ld / (N * ln) + 1
  else 2 * (r + 1) * (N + 2) * ld / (N * (N - 2 * (r + 1)) * ln) + 1

/-- `check N r wmin G`: any `r` speeds `≥ wmin` leave a good point in `G`. -/
def check (N : ℕ) : ℕ → ℕ → List Iv → Bool
  | 0, _, G => !G.isEmpty
  | r + 1, wmin, G =>
    match longest G with
    | none => false
    | some J =>
      !(J.ln == 0) &&
        (List.range' wmin (thr N r J.ln J.ld - wmin)).all
          (fun w => check N r w (goodL N w G))

theorem ratio_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ) / b ≤ (c : ℝ) / d := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast h

theorem good_of_between {N w z : ℕ} (hN : 0 < N) (hw : 0 < w) {t : ℝ}
    (h1 : ((z * N + 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ) ≤ t)
    (h2 : t ≤ (((z + 1) * N - 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ)) : Good N (w * t) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have h1N : 1 ≤ (z + 1) * N := Nat.mul_pos (by omega) hN
  rw [Nat.cast_sub h1N] at h2
  push_cast at h1 h2
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast]
    have e : (z : ℝ) + 1 / N = ((z : ℝ) * N + 1) / N := by field_simp
    rw [e, div_le_iff₀ hNr]; linear_combination h1
  · rw [Int.cast_natCast]
    have e : (z : ℝ) + 1 - 1 / N = (((z : ℝ) + 1) * N - 1) / N := by field_simp
    rw [e, le_div_iff₀ hNr]; linear_combination h2

theorem piece1_sound {N w z : ℕ} (hN : 0 < N) (hw : 0 < w) {I J : Iv} (hI : I.valid)
    (h : piece1 N w I z = some J) :
    J.valid ∧ ∀ t, J.Mem t → I.Mem t ∧ Good N (w * t) := by
  obtain ⟨had, hbd, _⟩ := hI
  have hNw : 0 < N * w := Nat.mul_pos hN hw
  unfold piece1 at h
  simp only at h
  set p : ℕ × ℕ := bif Nat.ble ((z * N + 1) * I.ad) (I.an * (N * w))
    then (I.an, I.ad) else (z * N + 1, N * w) with hp
  set q : ℕ × ℕ := bif Nat.ble (I.bn * (N * w)) (((z + 1) * N - 1) * I.bd)
    then (I.bn, I.bd) else ((z + 1) * N - 1, N * w) with hq
  have P : 0 < p.2 ∧ I.lo ≤ (p.1 : ℝ) / p.2 ∧
      ((z * N + 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ) ≤ (p.1 : ℝ) / p.2 := by
    rw [hp]
    cases hc : Nat.ble ((z * N + 1) * I.ad) (I.an * (N * w))
    · simp only [cond_false]
      refine ⟨hNw, ?_, le_refl _⟩
      have : ¬ (z * N + 1) * I.ad ≤ I.an * (N * w) := by
        intro h'; rw [← Nat.ble_eq] at h'; rw [h'] at hc; exact Bool.noConfusion hc
      exact ratio_le had hNw (by omega)
    · simp only [cond_true]
      rw [Nat.ble_eq] at hc
      exact ⟨had, le_refl _, ratio_le hNw had hc⟩
  have Q : 0 < q.2 ∧ (q.1 : ℝ) / q.2 ≤ I.hi ∧
      (q.1 : ℝ) / q.2 ≤ (((z + 1) * N - 1 : ℕ) : ℝ) / ((N * w : ℕ) : ℝ) := by
    rw [hq]
    cases hc : Nat.ble (I.bn * (N * w)) (((z + 1) * N - 1) * I.bd)
    · simp only [cond_false]
      refine ⟨hNw, ?_, le_refl _⟩
      have : ¬ I.bn * (N * w) ≤ ((z + 1) * N - 1) * I.bd := by
        intro h'; rw [← Nat.ble_eq] at h'; rw [h'] at hc; exact Bool.noConfusion hc
      exact ratio_le hNw hbd (by omega)
    · simp only [cond_true]
      rw [Nat.ble_eq] at hc
      exact ⟨hbd, le_refl _, ratio_le hbd hNw hc⟩
  cases hc : Nat.ble (p.1 * q.2) (q.1 * p.2)
  · rw [hc] at h; simp at h
  rw [hc] at h
  simp only [cond_true, Option.some.injEq] at h
  rw [Nat.ble_eq] at hc
  subst h
  refine ⟨⟨P.1, Q.1, hc⟩, fun t ht => ?_⟩
  obtain ⟨t1, t2⟩ := ht
  simp only [Iv.lo, Iv.hi] at t1 t2
  exact ⟨⟨le_trans P.2.1 t1, le_trans t2 Q.2.1⟩,
    good_of_between hN hw (le_trans P.2.2 t1) (le_trans t2 Q.2.2)⟩

theorem goodL_sound {N w : ℕ} (hN : 0 < N) (hw : 0 < w) {G : List Iv}
    (hG : ∀ I ∈ G, I.valid) {J : Iv} (hJ : J ∈ goodL N w G) :
    J.valid ∧ ∀ t, J.Mem t → (∃ I ∈ G, I.Mem t) ∧ Good N (w * t) := by
  unfold goodL at hJ
  obtain ⟨I, hI, hJ⟩ := List.mem_flatMap.1 hJ
  unfold goodIv at hJ
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.1 hJ
  obtain ⟨v, s⟩ := piece1_sound hN hw (hG I hI) hz
  exact ⟨v, fun t ht => ⟨⟨I, hI, (s t ht).1⟩, (s t ht).2⟩⟩

theorem foldl_pick_mem : ∀ (G : List Iv) (I : Iv), G.foldl pick I ∈ I :: G := by
  intro G
  induction G with
  | nil => intro I; simp
  | cons J G ih =>
    intro I
    rw [List.foldl_cons]
    have h := ih (pick I J)
    have hp : pick I J = I ∨ pick I J = J := by
      unfold pick
      cases Nat.ble (J.ln * I.ld) (I.ln * J.ld)
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases List.mem_cons.1 h with h | h
    · rcases hp with hp | hp
      · rw [h, hp]; exact List.mem_cons_self
      · rw [h, hp]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem longest_mem {G : List Iv} {J : Iv} (h : longest G = some J) : J ∈ G := by
  cases G with
  | nil => simp [longest] at h
  | cons I G =>
    simp only [longest, Option.some.injEq] at h
    rw [← h]; exact foldl_pick_mem G I

theorem Iv.hi_eq {J : Iv} (h : J.valid) : J.hi = J.lo + (J.ln : ℝ) / J.ld := by
  obtain ⟨ha, hb, hle⟩ := h
  have har : (0 : ℝ) < J.ad := by exact_mod_cast ha
  have hbr : (0 : ℝ) < J.bd := by exact_mod_cast hb
  unfold Iv.hi Iv.lo Iv.ln Iv.ld
  rw [Nat.cast_sub hle]; push_cast; field_simp; ring

/-- Natural division threshold: `w ≥ X / D + 1` implies `X < w D`. -/
theorem lt_of_div_succ_le {X D w : ℕ} (hD : 0 < D) (h : X / D + 1 ≤ w) : X < w * D :=
  (Nat.div_lt_iff_lt_mul hD).1 (by omega)

/-- **Soundness of the checker.** -/
theorem check_sound {N : ℕ} (hN : 6 < N) :
    ∀ (r wmin : ℕ) (G : List Iv), r ≤ 3 → 0 < wmin → (∀ I ∈ G, I.valid) →
      check N r wmin G = true →
      ∀ ws : List ℕ, ws.length = r → ws.Pairwise (· ≤ ·) → (∀ w ∈ ws, wmin ≤ w) →
        ∃ t : ℝ, (∃ I ∈ G, I.Mem t) ∧ ∀ w ∈ ws, Good N (w * t) := by
  have hN0 : 0 < N := by omega
  intro r
  induction r with
  | zero =>
    intro wmin G _ _ hG h ws hlen _ _
    have hws : ws = [] := List.length_eq_zero_iff.1 hlen
    subst hws
    cases G with
    | nil => simp [check] at h
    | cons I G =>
      have v := hG I List.mem_cons_self
      refine ⟨I.lo, ⟨I, List.mem_cons_self, le_refl _, ?_⟩, by simp⟩
      exact ratio_le v.1 v.2.1 v.2.2
  | succ r ih =>
    intro wmin G hr hmin hG h ws hlen hsort hge
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      rw [check] at h
      cases hJ : longest G with
      | none => rw [hJ] at h; exact absurd h (by simp)
      | some J =>
        rw [hJ] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
        obtain ⟨hln, hall⟩ := h
        have hJm := longest_mem hJ
        have hJv := hG J hJm
        have hwmin : wmin ≤ w := hge w List.mem_cons_self
        have hw0 : 0 < w := lt_of_lt_of_le hmin hwmin
        have hlen' : rest.length = r := by simpa using hlen
        rw [List.pairwise_cons] at hsort
        by_cases hlt : w < thr N r J.ln J.ld
        · have hmem : w ∈ List.range' wmin (thr N r J.ln J.ld - wmin) := by
            rw [List.mem_range'_1]; omega
          have hc := List.all_eq_true.1 hall w hmem
          have hG' : ∀ I ∈ goodL N w G, I.valid :=
            fun I hI => (goodL_sound hN0 hw0 hG hI).1
          obtain ⟨t, ⟨I, hI, htI⟩, hgood⟩ :=
            ih w (goodL N w G) (by omega) hw0 hG' hc rest hlen' hsort.2 hsort.1
          obtain ⟨hmemG, hgw⟩ := (goodL_sound hN0 hw0 hG hI).2 t htI
          refine ⟨t, hmemG, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hgw
          · exact hgood x hx
        · have hbig : ∀ x ∈ w :: rest, thr N r J.ln J.ld ≤ x := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · exact le_trans (by omega) (hsort.1 x hx)
          have hlnpos : 0 < J.ln := Nat.pos_of_ne_zero hln
          have hldpos : 0 < J.ld := Nat.mul_pos hJv.1 hJv.2.1
          set l : ℝ := (J.ln : ℝ) / J.ld with hl
          have hl0 : 0 ≤ l := by positivity
          have hhi : J.lo + l = J.hi := (Iv.hi_eq hJv).symm
          have fin : ∀ t ∈ Set.Icc J.lo (J.lo + l), (∃ I ∈ G, I.Mem t) :=
            fun t ht => ⟨J, hJm, ht.1, hhi ▸ ht.2⟩
          have hNr : (6 : ℝ) < N := by exact_mod_cast hN
          have hNr0 : (0 : ℝ) < N := by linarith
          have hlnr : (0 : ℝ) < J.ln := by exact_mod_cast hlnpos
          have hldr : (0 : ℝ) < J.ld := by exact_mod_cast hldpos
          rcases Nat.eq_zero_or_pos r with hr0 | hr0
          · subst hr0
            have hrest : rest = [] := List.length_eq_zero_iff.1 hlen'
            have ht : thr N 0 J.ln J.ld ≤ w := hbig w List.mem_cons_self
            have ht' : 2 * J.ld / (N * J.ln) + 1 ≤ w := by simpa [thr] using ht
            have h2 := lt_of_div_succ_le (Nat.mul_pos hN0 hlnpos) ht'
            have h2r : (2 : ℝ) * J.ld ≤ w * (N * J.ln) := by exact_mod_cast h2.le
            have h3 : 2 ≤ (N : ℝ) * w * l := by
              rw [hl, ← mul_div_assoc, le_div_iff₀ hldr]
              linear_combination h2r
            obtain ⟨t, htm, hg⟩ := lemma6 (N := N) (by omega) hw0 J.lo l hl0 h3
            refine ⟨t, fin t htm, fun x hx => ?_⟩
            rw [hrest] at hx
            have : x = w := by simpa using hx
            rw [this]; exact hg
          · set k : ℕ := r + 1 with hk
            have hk3 : k ≤ 3 := hr
            have h2k : 2 * k < N := by omega
            set W : ℕ := thr N r J.ln J.ld with hW
            have hWdef : W = 2 * k * (N + 2) * J.ld / (N * (N - 2 * k) * J.ln) + 1 := by
              have : (r == 0) = false := by
                rw [beq_eq_false_iff_ne]; omega
              rw [hW]; unfold thr; rw [this]; rfl
            have hWpos : 0 < W := lt_of_lt_of_eq (Nat.succ_pos _) hWdef.symm
            have h2 := lt_of_div_succ_le (w := W)
              (Nat.mul_pos (Nat.mul_pos hN0 (Nat.sub_pos_of_lt h2k)) hlnpos) (le_of_eq hWdef.symm)
            have h2r : (2 : ℝ) * k * ((N : ℝ) + 2) * J.ld
                ≤ W * (N * ((N : ℝ) - 2 * k) * J.ln) := by
              have h3 := Nat.le_of_lt h2
              have h4 : ((N - 2 * k : ℕ) : ℝ) = (N : ℝ) - 2 * k := by
                rw [Nat.cast_sub h2k.le]; push_cast; ring
              rw [← h4]; exact_mod_cast h3
            have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
            have hsum : ((w :: rest).map (Bnd N l)).sum ≤ l := by
              have hle : ∀ b ∈ (w :: rest).map (Bnd N l), b ≤ Bnd N l W := by
                intro b hb
                obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
                have hxW : (W : ℝ) ≤ x := by exact_mod_cast hbig x hx
                unfold Bnd
                have : 2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * x)
                    ≤ 2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * W) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left hxW (by positivity))
                linarith
              have h5 := List.sum_le_card_nsmul _ _ hle
              rw [List.length_map, hlen, nsmul_eq_mul] at h5
              refine le_trans h5 ?_
              have h6 : (k : ℝ) * (2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * W))
                  ≤ l * ((N : ℝ) - 2 * k) / N := by
                rw [hl, ← mul_div_assoc, div_mul_eq_mul_div, div_div,
                  div_le_div_iff₀ (by positivity) (by positivity)]
                have := mul_le_mul_of_nonneg_left h2r (show (0:ℝ) ≤ (N:ℝ) by positivity)
                linear_combination this
              have e : (k : ℝ) * Bnd N l W
                  = (k : ℝ) * (2 * ((N : ℝ) + 2) / ((N : ℝ) ^ 2 * W)) + 2 * k * l / N := by
                unfold Bnd; ring
              have e2 : l * ((N : ℝ) - 2 * k) / N + 2 * k * l / N = l := by
                field_simp; ring
              rw [e]; linarith
            by_contra hno
            have hlt' := lt_sum_of_covered hN0 J.lo l hl0 (w :: rest)
              (fun x hx => lt_of_lt_of_le hWpos (hbig x hx)) (by
                intro t ht
                by_contra hc
                push Not at hc
                exact hno ⟨t, fin t ht, hc⟩)
            linarith

/-- The check for one `m`. -/
def checkM (m : ℕ) : Bool :=
  check (m + 4) 3 (m + 1) [⟨1, m + 4, m + 3, m * (m + 4)⟩]

theorem wit_sorted_of_check {m a b c : ℕ} (hm : 3 ≤ m) (h : checkM m = true)
    (ha : m + 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : Wit m a b c := by
  have hm0 : 0 < m := by omega
  have hv : ∀ I ∈ [(⟨1, m + 4, m + 3, m * (m + 4)⟩ : Iv)], I.valid := by
    intro I hI
    rw [List.mem_singleton] at hI
    subst hI
    refine ⟨by show 0 < m + 4; omega, by show 0 < m * (m + 4); exact Nat.mul_pos hm0 (by omega),
      ?_⟩
    show 1 * (m * (m + 4)) ≤ (m + 3) * (m + 4)
    rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨t, ⟨I, hI, ht⟩, hg⟩ := check_sound (N := m + 4) (by omega) 3 (m + 1) _ (le_refl _)
    (by omega) hv h [a, b, c] rfl
    (by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      omega)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
  rw [List.mem_singleton] at hI
  subst hI
  obtain ⟨t1, t2⟩ := ht
  simp only [Iv.lo, Iv.hi] at t1 t2
  refine ⟨t, ⟨?_, ?_⟩, hg a (by simp), hg b (by simp), hg c (by simp)⟩
  · simpa using t1
  · simpa using t2

end LRSpectrumFull.J3
