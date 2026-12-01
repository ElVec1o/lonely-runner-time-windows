/- J(k) finite part: a faster checker (lazy leaf test), proved to imply the J3 checker, plus
chunking lemmas. -/
import LRSpectrumFull.J45.Sound

namespace LRSpectrumFull.J45

open LRSpectrumFull.J3

/-- The piece `J` alone is long enough: `r+1` speeds `≥ w` cannot cover it. -/
def bigP (N r w : ℕ) (J : Iv) : Bool := !(J.ln == 0) && Nat.ble (thr N r J.ln J.ld) w

/-- Lazy test: some good piece of `w` is already long enough for the remaining speeds. -/
def lazyOk (N : ℕ) : ℕ → ℕ → List Iv → Bool
  | 0, _, _ => false
  | r + 1, w, G => G.any (fun I => (goodIv N w I).any (bigP N r w))

def fcheck (N : ℕ) : ℕ → ℕ → List Iv → Bool
  | 0, _, G => !G.isEmpty
  | r + 1, wmin, G =>
    match longest G with
    | none => false
    | some J =>
      !(J.ln == 0) &&
        (List.range' wmin (thr N r J.ln J.ld - wmin)).all
          (fun w => lazyOk N r w G || fcheck N r w (goodL N w G))

def step (N r : ℕ) (G : List Iv) (w : ℕ) : Bool := lazyOk N r w G || fcheck N r w (goodL N w G)

def branch (N r : ℕ) (G : List Iv) (lo len : ℕ) : Bool := (List.range' lo len).all (step N r G)

/-- The longest piece of `G` needs no first speed beyond `wmin + len`. -/
def guard (N r : ℕ) (G : List Iv) (wmin len : ℕ) : Bool :=
  match longest G with
  | none => false
  | some J => !(J.ln == 0) && Nat.ble (thr N r J.ln J.ld) (wmin + len)

theorem branch_append {N r : ℕ} {G : List Iv} {lo a c b n : ℕ} (h1 : branch N r G lo a = true)
    (h2 : branch N r G c b = true) (hc : c = lo + a) (hn : n = a + b) :
    branch N r G lo n = true := by
  subst hc hn
  unfold branch at *
  rw [← List.range'_append_1, List.all_append, h1, h2]; rfl

theorem branch_one {N r w : ℕ} {G : List Iv} (h : fcheck N r w (goodL N w G) = true) :
    branch N r G w 1 = true := by
  unfold branch step; simp [h]

/-- Assemble one node of the search from its branches. -/
theorem fcheck_of_branch {N r wmin len : ℕ} {G : List Iv} (hg : guard N r G wmin len = true)
    (h : branch N r G wmin len = true) : fcheck N (r + 1) wmin G = true := by
  unfold guard at hg
  rw [fcheck]
  cases hJ : longest G with
  | none => rw [hJ] at hg; simp at hg
  | some J =>
    rw [hJ] at hg
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg ⊢
    refine ⟨hg.1, ?_⟩
    unfold branch at h
    rw [List.all_eq_true] at h ⊢
    intro w hw
    apply h w
    rw [List.mem_range'_1] at hw ⊢
    omega

/-! ### Soundness: `fcheck` implies `check` -/

theorem ratio_trans {a b c d e f : ℕ} (hd : 0 < d) (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d) :
    a * f ≤ e * b := by
  refine Nat.le_of_mul_le_mul_right (c := d) ?_ hd
  calc a * f * d = a * d * f := by ring
    _ ≤ c * b * f := Nat.mul_le_mul_right _ h1
    _ = c * f * b := by ring
    _ ≤ e * d * b := Nat.mul_le_mul_right _ h2
    _ = e * b * d := by ring

theorem pick_spec (I J : Iv) (hI : 0 < I.ld) (hJ : 0 < J.ld) :
    (pick I J = I ∨ pick I J = J) ∧ I.ln * (pick I J).ld ≤ (pick I J).ln * I.ld ∧
      J.ln * (pick I J).ld ≤ (pick I J).ln * J.ld := by
  unfold pick
  cases h : Nat.ble (J.ln * I.ld) (I.ln * J.ld)
  · have h' : ¬ J.ln * I.ld ≤ I.ln * J.ld := by
      intro c; rw [← Nat.ble_eq] at c; rw [c] at h; exact Bool.noConfusion h
    exact ⟨Or.inr rfl, by simp only [cond_false]; omega, by simp only [cond_false]; exact le_refl _⟩
  · rw [Nat.ble_eq] at h
    exact ⟨Or.inl rfl, by simp only [cond_true]; exact le_refl _, by simpa only [cond_true] using h⟩

theorem foldl_pick_max : ∀ (G : List Iv) (I : Iv), (∀ X ∈ I :: G, 0 < X.ld) →
    ∀ X ∈ I :: G, X.ln * (G.foldl pick I).ld ≤ (G.foldl pick I).ln * X.ld := by
  intro G
  induction G with
  | nil =>
    intro I _ X hX
    rw [List.mem_singleton] at hX
    subst hX; exact le_refl _
  | cons J G ih =>
    intro I hpos X hX
    have hI := hpos I List.mem_cons_self
    have hJ := hpos J (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hp, p1, p2⟩ := pick_spec I J hI hJ
    have hP : 0 < (pick I J).ld := by
      rcases hp with h | h <;> rw [h] <;> assumption
    have hpos' : ∀ Y ∈ pick I J :: G, 0 < Y.ld := by
      intro Y hY
      rcases List.mem_cons.1 hY with h | h
      · rw [h]; exact hP
      · exact hpos Y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have top := ih (pick I J) hpos' (pick I J) List.mem_cons_self
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hX with h | h
    · rw [h]; exact ratio_trans hP p1 top
    rcases List.mem_cons.1 h with h | h
    · rw [h]; exact ratio_trans hP p2 top
    · exact ih (pick I J) hpos' X (List.mem_cons_of_mem _ h)

theorem div_ratio_mono {c d a b a' b' : ℕ} (ha : 0 < a) (ha' : 0 < a') (h : a' * b ≤ a * b') :
    c * b / (d * a) ≤ c * b' / (d * a') := by
  rcases Nat.eq_zero_or_pos (d * a) with h0 | h0
  · rw [h0, Nat.div_zero]; exact Nat.zero_le _
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at h0; omega)
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hd ha')]
  refine Nat.le_of_mul_le_mul_right (c := a) ?_ ha
  have hq := Nat.div_mul_le_self (c * b) (d * a)
  calc c * b / (d * a) * (d * a') * a = c * b / (d * a) * (d * a) * a' := by ring
    _ ≤ c * b * a' := Nat.mul_le_mul_right _ hq
    _ = c * (a' * b) := by ring
    _ ≤ c * (a * b') := Nat.mul_le_mul_left _ h
    _ = c * b' * a := by ring

theorem thr_mono {N r : ℕ} {P L : Iv} (hP : 0 < P.ln) (h : P.ln * L.ld ≤ L.ln * P.ld)
    (hL : 0 < L.ln) : thr N r L.ln L.ld ≤ thr N r P.ln P.ld := by
  unfold thr
  cases hr : (r == 0)
  · simp only [cond_false]
    exact Nat.succ_le_succ (div_ratio_mono (c := 2 * (r + 1) * (N + 2))
      (d := N * (N - 2 * (r + 1))) hL hP h)
  · simp only [cond_true]
    exact Nat.succ_le_succ (div_ratio_mono (c := 2) (d := N) hL hP h)

theorem check_of_lazy {N r w : ℕ} (hN : 0 < N) (hw : 0 < w) {G : List Iv}
    (hG : ∀ I ∈ G, I.valid) (h : lazyOk N (r + 1) w G = true) :
    check N (r + 1) w (goodL N w G) = true := by
  simp only [lazyOk, List.any_eq_true] at h
  obtain ⟨I, hI, P, hP, hb⟩ := h
  have hPm : P ∈ goodL N w G := List.mem_flatMap.2 ⟨I, hI, hP⟩
  have hv : ∀ X ∈ goodL N w G, X.valid := fun X hX => (goodL_sound hN hw hG hX).1
  have hld : ∀ X ∈ goodL N w G, 0 < X.ld := fun X hX => Nat.mul_pos (hv X hX).1 (hv X hX).2.1
  simp only [bigP, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq] at hb
  obtain ⟨hPn, hPt⟩ := hb
  have hPpos : 0 < P.ln := Nat.pos_of_ne_zero hPn
  cases hG' : goodL N w G with
  | nil => rw [hG'] at hPm; exact absurd hPm List.not_mem_nil
  | cons X Y =>
    rw [hG'] at hPm hld
    set L := Y.foldl pick X with hLdef
    have hlong : longest (X :: Y) = some L := rfl
    have hmax := foldl_pick_max Y X hld P hPm
    have hLm : L ∈ X :: Y := longest_mem hlong
    rw [← hLdef] at hmax
    have hLpos : 0 < L.ln := by
      have h1 : 0 < P.ln * L.ld := Nat.mul_pos hPpos (hld L hLm)
      have h2 := lt_of_lt_of_le h1 hmax
      exact Nat.pos_of_mul_pos_right h2
    have ht : thr N r L.ln L.ld ≤ w := le_trans (thr_mono hPpos hmax hLpos) hPt
    rw [check, hlong]
    have e : thr N r L.ln L.ld - w = 0 := by omega
    have hn : (L.ln == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp [e, hn]

theorem check_of_fcheck {N : ℕ} (hN : 0 < N) : ∀ (r wmin : ℕ) (G : List Iv), 0 < wmin →
    (∀ I ∈ G, I.valid) → fcheck N r wmin G = true → check N r wmin G = true := by
  intro r
  induction r with
  | zero => intro wmin G _ _ h; simpa [fcheck, check] using h
  | succ r ih =>
    intro wmin G hmin hG h
    rw [fcheck] at h
    rw [check]
    cases hJ : longest G with
    | none => rw [hJ] at h; simp at h
    | some J =>
      rw [hJ] at h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [List.all_eq_true] at h2 ⊢
      intro w hw
      have hw0 : 0 < w := by
        rw [List.mem_range'_1] at hw; omega
      have h3 := h2 w hw
      rw [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · cases r with
        | zero => simp [lazyOk] at h3
        | succ r' => exact check_of_lazy hN hw0 hG h3
      · exact ih w _ hw0 (fun I hI => (goodL_sound hN hw0 hG hI).1) h3

end LRSpectrumFull.J45
