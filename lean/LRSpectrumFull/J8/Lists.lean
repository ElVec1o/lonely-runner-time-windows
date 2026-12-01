/- J(8): from the verified runs to the lists (module 8).  A configuration table that passes the
runs (`AllCf`), the checks (`AllChk`) and is complete gives: every range-minimal weak cover with
nonempty type set, the mask condition and size at most 8 has size 7 or 8; of size 7 it is one of
the families `SB`; of size 8 with a centre at every hole it is one of the families `SA`. -/
import LRSpectrumFull.J8.SplitSound
import LRSpectrumFull.J8.Check

set_option autoImplicit false

namespace J8

/-! ### Decoding -/

/-- The data with code `i`. -/
def dec (i : ℕ) : Data := ⟨dC i, dC' i, dN i, dR i, dR' i⟩

theorem dec_encode (c c' n : ℕ) (rho rho' : ℤ) (hc : c < 16) (hc' : c' < 16) (hn : n < 4096)
    (h1 : -2048 ≤ rho) (h2 : rho < 2048) (h3 : -2048 ≤ rho') (h4 : rho' < 2048) :
    dec (encode c c' n rho rho') = ⟨c, c', n, rho, rho'⟩ := by
  have e1 : encInt rho = (rho + 2048).toNat := rfl
  have e2 : encInt rho' = (rho' + 2048).toNat := rfl
  have b1 : encInt rho < 4096 := by rw [e1]; omega
  have v1 : ((encInt rho : ℕ) : ℤ) = rho + 2048 := by rw [e1]; omega
  have v2 : ((encInt rho' : ℕ) : ℤ) = rho' + 2048 := by rw [e2]; omega
  set a := encInt rho with ha
  set b := encInt rho' with hb
  have en : encode c c' n rho rho' = c + 16 * (c' + 16 * (n + 4096 * (a + 4096 * b))) := by
    rw [ha, hb]; rfl
  rw [en]
  unfold dec dC dC' dN dR dR'
  have q1 : (c + 16 * (c' + 16 * (n + 4096 * (a + 4096 * b)))) % 16 = c := by omega
  have q2 : (c + 16 * (c' + 16 * (n + 4096 * (a + 4096 * b)))) / 16 % 16 = c' := by omega
  have q3 : (c + 16 * (c' + 16 * (n + 4096 * (a + 4096 * b)))) / 256 % 4096 = n := by omega
  have q4 : (c + 16 * (c' + 16 * (n + 4096 * (a + 4096 * b)))) / 1048576 % 4096 = a := by omega
  have q5 : (c + 16 * (c' + 16 * (n + 4096 * (a + 4096 * b)))) / 4294967296 = b := by omega
  rw [q1, q2, q3, q4, q5]
  have r1 : Int.sub (Int.ofNat a) 2048 = rho := by
    change (a : ℤ) - 2048 = rho
    omega
  have r2 : Int.sub (Int.ofNat b) 2048 = rho' := by
    change (b : ℤ) - 2048 = rho'
    omega
  rw [r1, r2]

theorem resid_c (d : Data) : d.resid d.c = d.rho := by
  unfold Data.resid Data.Q; ring

theorem resid_c' (d : Data) (h : d.c < d.c') : d.resid d.c' = d.rho' := by
  have hD : (d.D : ℚ) ≠ 0 := by
    have := D_pos d h; positivity
  have hc : (d.c' : ℚ) - d.c = d.D := by rw [D_cast d h]
  unfold Data.resid Data.Q Data.j
  rw [hc]
  field_simp
  ring

/-- Canonical data of step at least `1/den` are recovered from their code. -/
theorem dec_encode_adm {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) {d : Data}
    (A : Admissible P H d) (den : ℕ)
    (hden : den ≤ 16) (hfl : d.n ≤ d.D * den) :
    dec (encode d.c d.c' d.n d.rho d.rho') = d := by
  have h8 : d.c' ≤ 8 := A.hole'.1
  have hlt := A.lt
  have hD := D_pos d hlt
  have hD8 : d.D ≤ 8 := by unfold Data.D; omega
  have hn : d.n ≤ 128 := hfl.trans (Nat.mul_le_mul hD8 hden)
  have box : ∀ x ≤ 8, ∀ r : ℤ, d.resid x = r → Meets H d x → -2048 ≤ r ∧ r < 2048 := by
    intro x hx r hr hm
    obtain ⟨a, b⟩ := (meets_iff B d hlt A.npos x r hr).1 hm
    have bb := box_bound H x d.n d.D r hD a b
    have h1 : x * d.n / d.D ≤ 1024 := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hx hn)
    have h2 : boxB x d.n d.D ≤ 1025 := Nat.add_le_add_right h1 1
    omega
  have b0 := box d.c (by omega) d.rho (resid_c d) A.meets
  have b1 := box d.c' h8 d.rho' (resid_c' d hlt) A.meets'
  rw [dec_encode _ _ _ _ _ (by omega) (by omega) (by omega) b0.1 b0.2 b1.1 b1.2]

/-! ### Same type -/

theorem SameType.step {P : Finset ℕ} {d e : Data} (h : SameType P d e) (hd : d.c < d.c')
    (he : e.c < e.c') (nd : 1 ≤ d.n) (ne : 1 ≤ e.n) :
    (d.n : ℚ) / d.D = (e.n : ℚ) / e.D ∧ d.step = e.step := by
  have h0 := h.poly 0
  have h1 := h.poly 1
  have h2 := h.poly 2
  rw [Q_expand d hd, Q_expand e he] at h0 h1 h2
  have key : (d.n : ℚ) / d.D = (e.n : ℚ) / e.D := by linear_combination (h2 - 2 * h1 + h0) / 2
  refine ⟨key, ?_⟩
  unfold Data.step
  rw [← inv_div, key, inv_div]

theorem SameType.L {P : Finset ℕ} {d e : Data} (h : SameType P d e) (hd : d.c < d.c')
    (he : e.c < e.c') (nd : 1 ≤ d.n) (ne : 1 ≤ e.n) (x : ℕ) : d.L x = e.L x := by
  unfold Data.L; rw [(h.step hd he nd ne).2, SameType.resid h x]

theorem SameType.symm' {P : Finset ℕ} {d e : Data} (h : SameType P d e) : SameType P e d :=
  ⟨fun N => (h.poly N).symm, fun x => (h.cls x).symm⟩

theorem SameType.trans' {P : Finset ℕ} {d e f : Data} (h : SameType P d e)
    (k : SameType P e f) : SameType P d f :=
  ⟨fun N => (h.poly N).trans (k.poly N), fun x => (h.cls x).trans (k.cls x)⟩

/-- A type has only one canonical data. -/
theorem canon_unique {P H : Finset ℕ} {d e : Data} (A : Admissible P H d)
    (B : Admissible P H e) (K : Canon P H d) (M : Canon P H e) (S : SameType P d e) : d = e := by
  have hL : ∀ x, d.L x = e.L x := S.L A.lt B.lt A.npos B.npos
  have hm : ∀ x, Meets H d x ↔ Meets H e x := fun x => by unfold Meets; rw [hL]
  have ec : InCls P d e.c ∧ Meets H d e.c := ⟨(S.cls _).2 (InCls.self B.hole), (hm _).2 B.meets⟩
  have ec' : InCls P d e.c' ∧ Meets H d e.c' :=
    ⟨(S.cls _).2 (InCls.other B.hole' B.lt), (hm _).2 B.meets'⟩
  have dc : InCls P e d.c ∧ Meets H e d.c := ⟨(S.cls _).1 (InCls.self A.hole), (hm _).1 A.meets⟩
  have dc' : InCls P e d.c' ∧ Meets H e d.c' :=
    ⟨(S.cls _).1 (InCls.other A.hole' A.lt), (hm _).1 A.meets'⟩
  have l1 := A.lt
  have l2 := B.lt
  have k1 : e.c < d.c' → e.c = d.c := fun h => by
    by_contra c; exact K _ h c ec.1 ec.2
  have k2 : d.c < e.c' → d.c = e.c := fun h => by
    by_contra c; exact M _ h c dc.1 dc.2
  have hc : d.c = e.c := by
    by_cases a : e.c < d.c'
    · exact (k1 a).symm
    · by_cases b : d.c < e.c'
      · exact k2 b
      · omega
  have hc' : d.c' = e.c' := by
    rcases lt_trichotomy d.c' e.c' with h | h | h
    · exact absurd dc'.2 (M _ h (by omega) dc'.1)
    · exact h
    · exact absurd ec'.2 (K _ h (by omega) ec'.1)
  have hD : d.D = e.D := by unfold Data.D; rw [hc, hc']
  have hn : d.n = e.n := by
    have h := (S.step A.lt B.lt A.npos B.npos).1
    have : (d.D : ℚ) ≠ 0 := by
      have := D_pos d A.lt; positivity
    rw [← hD, div_left_inj' this] at h
    exact_mod_cast h
  have hr : d.rho = e.rho := by
    have h := SameType.resid S d.c
    rw [resid_c, hc, resid_c] at h
    exact_mod_cast h
  have hr' : d.rho' = e.rho' := by
    have h := SameType.resid S d.c'
    rw [resid_c' d A.lt, hc', resid_c' e B.lt] at h
    exact_mod_cast h
  cases d; cases e
  dsimp only at hc hc' hn hr hr'
  subst hc hc' hn hr hr'
  rfl

/-! ### The kernel cover test -/

theorem coverGo_sound (p L : ℕ) (ee : List ℕ) (U : List (List Iv))
    (hlen : U.length = (holes1 p).length) (h : coverGo p L ee U = true) (k : ℕ)
    (hk : k < U.length) (z : ℕ) (hz : InP (U.getD k []) z) :
    ∃ i ∈ ee, ((ivsOf p L i).getD k ⟨0, 0⟩).a ≤ z ∧ z < ((ivsOf p L i).getD k ⟨0, 0⟩).b := by
  induction ee generalizing U with
  | nil =>
    change lensK U (fun ls => Nat.beq (sumL ls) 0) = true at h
    rw [lensK_eq, sumL_eq] at h
    have h0 := Nat.eq_of_beq_eq_true h
    obtain ⟨q, hq, hw⟩ := hz
    have hv : U.getD k [] ∈ U := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    have h1 : lenS (U.getD k []) = 0 :=
      List.sum_eq_zero_iff.1 h0 _ (List.mem_map_of_mem hv)
    have h2 : q.b - q.a = 0 := List.sum_eq_zero_iff.1 h1 _
      (List.mem_map_of_mem (f := fun p : Iv => p.b - p.a) hq)
    omega
  | cons i ee ih =>
    change subK U (ivsOf p L i) (fun U' => coverGo p L ee U') = true at h
    rw [subK_eq] at h
    have hl : (ivsOf p L i).length = U.length := by rw [hlen]; simp [ivsOf]
    have hki : k < (ivsOf p L i).length := by omega
    have hle : ((ivsOf p L i).getD k ⟨0, 0⟩).a ≤ ((ivsOf p L i).getD k ⟨0, 0⟩).b := by
      rw [List.getD_eq_getElem _ _ hki]
      simp only [ivsOf, List.getElem_map]
      exact ivAt_le _ _ _ _ _ _ _ _ _
    by_cases c : ((ivsOf p L i).getD k ⟨0, 0⟩).a ≤ z ∧ z < ((ivsOf p L i).getD k ⟨0, 0⟩).b
    · exact ⟨i, by simp, c⟩
    · obtain ⟨j, hj, H⟩ := ih (subL U (ivsOf p L i)) (by rw [subL_length _ _ hl, hlen]) h
        (by rw [subL_length _ _ hl]; exact hk)
        (by rw [subL_getD _ _ hl _ hk]; exact (InP_sub1 _ _ _ hle _).2 ⟨hz, c⟩)
      exact ⟨j, List.mem_cons_of_mem _ hj, H⟩

/-- A code set that passes the kernel cover test is a weak cover. -/
theorem coverB_sound {P H : Finset ℕ} {p h L : ℕ} (B : Bits P H p h) (hL : 0 < L)
    (heven : L % 2 = 0) (ee : List ℕ)
    (hadm : ∀ i ∈ ee, Admissible P H (dec i) ∧ L * (dec i).D % (dec i).n = 0)
    (hc : coverB p h L ee = true) (x : ℕ) (hx : IsHole P x) (h1 : 1 ≤ x) (u : ℝ)
    (hu : u ∈ R H x) : ∃ i ∈ ee, InCls P (dec i) x ∧ u ∈ (dec i).L x := by
  have h8 : x ≤ 8 := hx.1
  have hxm : x ∈ holes1 p := (mem_holes1 B x).2 ⟨h1, hx⟩
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hxm
  set W := 64 * L with hW
  have hL2 : 2 ∣ L := Nat.dvd_of_mod_eq_zero heven
  have hL2' : 2 ≤ L := Nat.le_of_dvd hL hL2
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
  have ea : (rangeAt h L x).a = W - x * L / zL H x := by
    show 64 * L - x * L / zlB h x = _
    rw [zlB_eq B]
  have eb : (rangeAt h L x).b = W + x * L / zR H x := by
    show 64 * L + x * L / zrB h x = _
    rw [zrB_eq B]
  have hab : (rangeAt h L x).a < (rangeAt h L x).b := by rw [ea, eb]; omega
  have hb2 : (rangeAt h L x).b ≤ 2 * W := by rw [eb]; omega
  have car : (((rangeAt h L x).a : ℕ) : ℝ) = (-(x : ℝ) / zL H x + 64) * L := by
    rw [ea, Nat.cast_sub (by omega), ql.2.2, hW]; push_cast; ring
  have cbr : (((rangeAt h L x).b : ℕ) : ℝ) = ((x : ℝ) / zR H x + 64) * L := by
    rw [eb, Nat.cast_add, qr.2.2, hW]; push_cast; ring
  set v : ℝ := (u + 64) * (L : ℝ) with hv
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have huv : phi L v = u := by
    unfold phi; rw [hv, mul_div_cancel_right₀ _ hLr.ne']; ring
  have hvb : ((rangeAt h L x).a : ℝ) ≤ v ∧ v ≤ ((rangeAt h L x).b : ℝ) := by
    refine (phi_mem_Icc L hL _ _ _ _ _ car cbr).1 ?_
    rw [huv]; exact hu
  have hv0 : 0 ≤ v := le_trans (Nat.cast_nonneg _) hvb.1
  set z := min ⌊v⌋₊ ((rangeAt h L x).b - 1) with hz
  have hz1 : (rangeAt h L x).a ≤ z := le_min (Nat.le_floor hvb.1) (by omega)
  have hz2 : z < (rangeAt h L x).b := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hzv : (z : ℝ) ≤ v := le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le hv0)
  have hvz : v ≤ z + 1 := by
    rcases le_total ⌊v⌋₊ ((rangeAt h L x).b - 1) with c | c
    · rw [hz, min_eq_left c]; exact (Nat.lt_floor_add_one v).le
    · rw [hz, min_eq_right c]
      have : (rangeAt h L x).b - 1 + 1 = (rangeAt h L x).b := by omega
      have : (((rangeAt h L x).b - 1 : ℕ) : ℝ) + 1 = (((rangeAt h L x).b : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [this]; exact hvb.2
  have hlen : ((rangesOf p h L).map fun v => [v]).length = (holes1 p).length := by
    simp [rangesOf]
  have hk' : k < ((rangesOf p h L).map fun v => [v]).length := by rw [hlen]; exact hk
  have hget : ((rangesOf p h L).map fun v => [v]).getD k [] = [rangeAt h L x] := by
    rw [List.getD_eq_getElem _ _ hk']
    simp only [rangesOf, List.getElem_map, hkx]
  obtain ⟨i, hi, c1, c2⟩ := coverGo_sound p L ee _ hlen hc k hk' z
    (by rw [hget]; exact ⟨_, by simp, hz1, hz2⟩)
  obtain ⟨A, hdvd⟩ := hadm i hi
  set d := dec i with hd
  have hiv : (ivsOf p L i).getD k ⟨0, 0⟩ = ivAt p d.c d.c' d.n d.D L d.rho d.rho' x := by
    have hk'' : k < (ivsOf p L i).length := by simpa [ivsOf] using hk
    rw [List.getD_eq_getElem _ _ hk'']
    simp only [ivsOf, List.getElem_map, hkx]
    rfl
  rw [hiv] at c1 c2
  have hcls : InCls P d x := by
    by_contra c
    have : inClsB p d.c d.n d.D x = false := by
      rw [Bool.eq_false_iff]; exact fun t => c ((inClsB_iff B d x).1 t)
    unfold ivAt at c2
    rw [this] at c2
    exact Nat.not_lt_zero _ c2
  have hcb : inClsB p d.c d.n d.D x = true := (inClsB_iff B d x).2 hcls
  obtain ⟨r, hr⟩ := A.integral x hcls
  unfold ivAt at c1 c2
  rw [if_pos hcb, (resid_eq d A.lt x hcls.2 r hr).1] at c1 c2
  set S := L * d.D / d.n with hS
  have c3 := (clampIv_mem r S W z (by omega)).1 ⟨c1, c2⟩
  have hSn : S * d.n = L * d.D := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hnq : (d.n : ℝ) ≠ 0 := by
    have := A.npos; positivity
  have hS' : (S : ℝ) = (d.D : ℝ) / d.n * (L : ℝ) := by
    have : (S : ℝ) * d.n = L * d.D := by exact_mod_cast hSn
    field_simp
    linear_combination this
  refine ⟨i, hi, hcls, ?_⟩
  rw [← huv, ← hd]
  unfold Data.L Data.step
  rw [hr]
  refine (phi_mem_Icc L hL _ _ _ (((r - 1) * S + W : ℤ) : ℝ) (((r + 1) * S + W : ℤ) : ℝ)
    ?_ ?_).2 ⟨?_, ?_⟩
  · push_cast [hW]; rw [hS']; ring
  · push_cast [hW]; rw [hS']; ring
  · have : (((r - 1) * S + W : ℤ) : ℝ) ≤ ((z : ℤ) : ℝ) := Int.cast_le.2 c3.1
    rw [Int.cast_natCast] at this
    linarith
  · have : ((((z : ℤ) + 1 : ℤ)) : ℝ) ≤ (((r + 1) * S + W : ℤ) : ℝ) := Int.cast_le.2 c3.2
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at this
    linarith

/-! ### One configuration -/

/-- The scale makes the step of `d` integral. -/
def L_ok (L : ℕ) (d : Data) : Prop := L * d.D % d.n = 0


/-- The types of `T` are exactly the types with the codes in `ee`. -/
structure Match (P H : Finset ℕ) (T : Finset Data) (ee : List ℕ) : Prop where
  card : T.card = ee.length
  of_mem : ∀ d ∈ T, ∃ i ∈ ee, SameType P d (dec i)
  of_code : ∀ i ∈ ee, Admissible P H (dec i) ∧ ∃ d ∈ T, SameType P d (dec i)

theorem nodupB_sound (l : List ℕ) (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun c => ?_, ih h.2⟩
    have : l.contains a = true := List.contains_iff_mem.2 c
    rw [h.1] at this
    exact Bool.false_ne_true this

theorem match_cfg {SB SA : List Fm} {c : Cf} (ok : CfOk c) (chk : checkCf SB SA c = true)
    {P H : Finset ℕ} (B : Bits P H c.p c.h) (T : Finset Data) (hadm : ∀ d ∈ T, Admissible P H d)
    (hwc : WeakCover P H T) (hmc : MaskCond T) (hrm : RangeMin P H T) (hcard : T.card ≤ c.r) :
    ∃ ee, Match P H T ee ∧ checkEE SB SA c.p c.h c.L ee = true ∧
      minimalB c.p c.h c.L ee = true := by
  classical
  unfold checkCf at chk
  simp only [Bool.and_eq_true, Nat.ble_eq] at chk
  obtain ⟨⟨⟨hden, _⟩, _⟩, hall⟩ := chk
  obtain ⟨hcfg, hrun⟩ := ok.run
  have C := cfgOk_spec c.p c.den c.L c.tris hcfg
  obtain ⟨ee, hee, H1⟩ := run_sound B hcfg hrun T hadm hwc hmc hrm hcard
  have hchk := List.all_eq_true.1 hall ee hee
  have hchk' := hchk
  unfold checkEE at hchk'
  simp only [Bool.and_eq_true] at hchk'
  obtain ⟨⟨⟨⟨hcov, hnd⟩, _⟩, _⟩, _⟩ := hchk'
  have hnd := nodupB_sound _ hnd
  have key : ∀ i : ℕ, ∃ d : Data, i ∈ ee → d ∈ T ∧ Admissible P H (dec i) ∧
      Canon P H (dec i) ∧ SameType P d (dec i) ∧ L_ok c.L (dec i) ∧
      i = encode (dec i).c (dec i).c' (dec i).n (dec i).rho (dec i).rho' := by
    intro i
    by_cases hi : i ∈ ee
    · obtain ⟨d, hd, d0, A0, S0, K0, hfl, he⟩ := H1 i hi
      have hdec : dec i = d0 := by rw [he]; exact dec_encode_adm B A0 c.den hden hfl
      refine ⟨d, fun _ => ?_⟩
      rw [hdec]
      refine ⟨hd, A0, K0, S0, ?_, he⟩
      obtain ⟨t, ht, t1, t2, t3⟩ := C.all d0.c d0.c' d0.n A0.lt A0.hole'.1
        ((isHoleB_iff B _).2 A0.hole) ((isHoleB_iff B _).2 A0.hole') A0.npos hfl
      have := (C.tri t ht).2.2.2
      rw [t1, t2, t3] at this
      exact this
    · exact ⟨dec 0, fun c => absurd c hi⟩
  choose f hf using key
  have hinj : ∀ i ∈ ee, ∀ j ∈ ee, f i = f j → i = j := by
    intro i hi j hj e
    obtain ⟨_, Ai, Ki, Si, _, ei⟩ := hf i hi
    obtain ⟨_, Aj, Kj, Sj, _, ej⟩ := hf j hj
    have : dec i = dec j := canon_unique Ai Aj Ki Kj (Si.symm'.trans' (e ▸ Sj))
    rw [ei, ej, this]
  -- the cover test of a sublist gives a weak cover by the corresponding members
  have sub : ∀ l : List ℕ, (∀ i ∈ l, i ∈ ee) → coverB c.p c.h c.L l = true →
      ∀ U : Finset Data, (∀ i ∈ l, f i ∈ U) → WeakCover P H U := by
    intro l hl hc U hU x hx h1 u hu
    obtain ⟨i, hi, hcls, hmem⟩ := coverB_sound B C.Lpos C.even l
      (fun i hi => ⟨(hf i (hl i hi)).2.1, (hf i (hl i hi)).2.2.2.2.1⟩) hc x hx h1 u hu
    obtain ⟨hfT, Ai, _, Si, _, _⟩ := hf i (hl i hi)
    refine ⟨f i, hU i hi, (Si.cls x).2 hcls, ?_⟩
    have Af := hadm _ hfT
    rw [Si.L Af.lt Ai.lt Af.npos Ai.npos]
    exact hmem
  have himg : ee.toFinset.image f = T := by
    have hs : ee.toFinset.image f ⊆ T := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      exact (hf i (List.mem_toFinset.1 hi)).1
    by_contra hne
    exact (rangeMin_iff_ssubset.1 hrm) _ (Finset.ssubset_iff_subset_ne.2 ⟨hs, hne⟩)
      (sub ee (fun _ h => h) hcov _ (fun i hi =>
        Finset.mem_image_of_mem _ (List.mem_toFinset.2 hi)))
  refine ⟨ee, ⟨?_, ?_, ?_⟩, hchk, ?_⟩
  · rw [← himg, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd]
    intro i hi j hj e
    rw [List.coe_toFinset] at hi hj
    exact hinj i hi j hj e
  · intro d hd
    rw [← himg] at hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    rw [List.mem_toFinset] at hi
    exact ⟨i, hi, (hf i hi).2.2.2.1⟩
  · intro i hi
    exact ⟨(hf i hi).2.1, f i, (hf i hi).1, (hf i hi).2.2.2.1⟩
  · unfold minimalB
    rw [List.all_eq_true]
    intro i hi
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hc
    have hl : ∀ j ∈ ee.erase i, j ∈ ee := fun j hj => List.mem_of_mem_erase hj
    refine hrm (f i) (hf i hi).1 (sub _ hl hc _ (fun j hj => ?_))
    refine Finset.mem_erase.2 ⟨fun e => ?_, (hf j (hl j hj)).1⟩
    have := hinj j (hl j hj) i hi e
    rw [this] at hj
    exact hnd.not_mem_erase hj

/-! ### Configurations and their bit masks -/

/-- A configuration of the finite problem (`def:finite`): `P` within `0..8`, `H` within `1..7`,
and the covering condition of the segments. -/
structure Config (P H : Finset ℕ) : Prop where
  subP : P ⊆ Finset.range 9
  subH : H ⊆ Finset.Icc 1 7
  seg : ∀ c < 8, c ∈ P ∨ c + 1 ∈ P ∨ c ∈ H

/-- The bit mask of a set of numbers below `n`. -/
def bitsOf (n : ℕ) (S : Finset ℕ) : ℕ := Nat.ofBits fun i : Fin n => decide (i.1 ∈ S)

theorem testBit_bitsOf (n : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, x < n) (x : ℕ) :
    (bitsOf n S).testBit x = true ↔ x ∈ S := by
  unfold bitsOf
  rw [Nat.testBit_ofBits]
  split_ifs with h
  · simp
  · simp only [Bool.false_eq_true, false_iff]
    exact fun c => h (hS x c)

theorem bitsOf_lt (n : ℕ) (S : Finset ℕ) : bitsOf n S < 2 ^ n := Nat.ofBits_lt_two_pow _

theorem popc_eq (S : Finset ℕ) (m : ℕ) (hm : ∀ x, m.testBit x = true ↔ x ∈ S)
    (hS : ∀ x ∈ S, x < 9) : popc m = S.card := by
  have h1 : popc m = ((List.range 9).filter fun x => m.testBit x).length :=
    List.countP_eq_length_filter
  have h2 : ((List.range 9).filter fun x => m.testBit x).toFinset = S := by
    ext x
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, hm]
    exact ⟨fun h => h.2, fun h => ⟨hS x h, h⟩⟩
  rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), h2]

/-! ### The table -/

theorem allCf_mem (l : List Cf) (h : AllCf l) : ∀ c ∈ l, CfOk c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

theorem allChk_mem (SB SA : List Fm) (l : List Cf) (h : AllChk SB SA l) :
    ∀ c ∈ l, checkCf SB SA c = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact ih h.2 c hc

theorem allCf_append (a b : List Cf) (ha : AllCf a) (hb : AllCf b) : AllCf (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons c a ih => exact ⟨ha.1, ih ha.2⟩

theorem allChk_append (SB SA : List Fm) (a b : List Cf) (ha : AllChk SB SA a)
    (hb : AllChk SB SA b) : AllChk SB SA (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons c a ih => exact ⟨ha.1, ih ha.2⟩

/-- What the generated modules have to supply. -/
structure TableOk (SB SA : List Fm) (tab : List Cf) : Prop where
  runs : AllCf tab
  checks : AllChk SB SA tab
  keys : ∀ p < 512, ∀ j < 128, segB p (2 * j) = true → popc p + popc (2 * j) ≤ 7 →
    256 * p + 2 * j ∈ tab.map keyOf

theorem keys_of_chunk (keys : List ℕ) (a k : ℕ) (h : keysB keys a k = true) (p j : ℕ)
    (h1 : a ≤ p) (h2 : p < a + k) (hj : j < 128) (hs : segB p (2 * j) = true)
    (hp : popc p + popc (2 * j) ≤ 7) : 256 * p + 2 * j ∈ keys := by
  unfold keysB at h
  have h3 := (allB_iff _ _).1 h (p - a) (by omega)
  have h4 := (allB_iff _ _).1 h3 j hj
  have e : a + (p - a) = p := by omega
  have hp' : Nat.ble (popc p + popc (2 * j)) 7 = true := by rw [Nat.ble_eq]; exact hp
  rw [e, hs, Bool.true_and, if_pos hp'] at h4
  exact List.contains_iff_mem.1 h4

/-- The listed family `S` contains the cover `(P, H, T)`. -/
def InFam (S : List Fm) (P H : Finset ℕ) (T : Finset Data) : Prop :=
  ∃ f ∈ S, Bits P H f.p f.h ∧ Match P H T f.codes

/-- Every hole (including `0`) has a member with residue `0` there. -/
def HasCentres (P : Finset ℕ) (T : Finset Data) : Prop :=
  ∀ x, IsHole P x → ∃ d ∈ T, InCls P d x ∧ d.resid x = 0

theorem subsetN_mem (e s : List ℕ) (h : subsetN e s = true) : ∀ i ∈ e, i ∈ s := by
  have : listed [e] s = true := by
    show ite' (subsetN e s) true false = true
    rw [h]; rfl
  obtain ⟨e', he', H⟩ := listed_sound _ _ this
  rw [List.mem_singleton] at he'
  exact he' ▸ H

theorem inFam_of_memFm {S : List Fm} {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h)
    {T : Finset Data} {ee : List ℕ} (M : Match P H T ee) (hS : ∀ f ∈ S, f.codes.Nodup)
    (hnd : ee.Nodup) (hm : memFm S p h ee = true) : InFam S P H T := by
  unfold memFm at hm
  obtain ⟨f, hf, H1⟩ := List.any_eq_true.1 hm
  simp only [Bool.and_eq_true] at H1
  obtain ⟨⟨⟨e1, e2⟩, s1⟩, s2⟩ := H1
  have e1 := Nat.eq_of_beq_eq_true e1
  have e2 := Nat.eq_of_beq_eq_true e2
  have a := subsetN_mem _ _ s1
  have b := subsetN_mem _ _ s2
  have hiff : ∀ i, i ∈ f.codes ↔ i ∈ ee := fun i => ⟨a i, b i⟩
  have hlen : f.codes.length = ee.length :=
    ((List.perm_ext_iff_of_nodup (hS f hf) hnd).2 hiff).length_eq
  refine ⟨f, hf, e1 ▸ e2 ▸ B, ?_, fun d hd => ?_, fun i hi => M.of_code i ((hiff i).1 hi)⟩
  · rw [M.card, hlen]
  · obtain ⟨i, hi, s⟩ := M.of_mem d hd
    exact ⟨i, (hiff i).2 hi, s⟩

theorem centreB_of {P H : Finset ℕ} {p h : ℕ} (B : Bits P H p h) {T : Finset Data}
    {ee : List ℕ} (M : Match P H T ee) (hadm : ∀ d ∈ T, Admissible P H d)
    (hc : HasCentres P T) : centreB p ee = true := by
  unfold centreB
  rw [allB_iff]
  intro x _
  split_ifs with hx
  · have hx' := (isHoleB_iff B x).1 hx
    obtain ⟨d, hd, hcls, hr⟩ := hc x hx'
    obtain ⟨i, hi, S⟩ := M.of_mem d hd
    have A := (M.of_code i hi).1
    rw [List.any_eq_true]
    refine ⟨i, hi, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    have hcls' := (S.cls x).1 hcls
    refine ⟨(inClsB_iff B (dec i) x).2 hcls', ?_⟩
    have hr' : (dec i).resid x = ((0 : ℤ) : ℚ) := by
      rw [← SameType.resid S, hr, Int.cast_zero]
    exact (resid_eq (dec i) A.lt x hcls'.2 0 hr').1
  · rfl

/-- The empty type set: the only weak cover of size at most `8` without types. -/
theorem empty_types {P H : Finset ℕ} (cf : Config P H) (hwc : WeakCover P H ∅)
    (hsize : P.card + H.card ≤ 8) : P = Finset.Icc 1 8 ∧ H = ∅ := by
  have hP : Finset.Icc 1 8 ⊆ P := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    by_contra c
    have h0 : (0 : ℝ) ∈ R H x := by
      unfold R
      refine Set.mem_Icc.2 ⟨?_, by positivity⟩
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    obtain ⟨d, hd, _⟩ := hwc x ⟨hx.2, c⟩ hx.1 0 h0
    simp at hd
  have h8 : (Finset.Icc 1 8 : Finset ℕ).card = 8 := by simp
  have hPc := Finset.card_le_card hP
  have hP' : Finset.Icc 1 8 = P := Finset.eq_of_subset_of_card_le hP (by omega)
  exact ⟨hP'.symm, Finset.card_eq_zero.1 (by omega)⟩

/-- **Module 8, range-minimal covers.** -/
theorem lists_min {SB SA : List Fm} {tab : List Cf} (hT : TableOk SB SA tab)
    (nB : ∀ f ∈ SB, f.codes.Nodup) (nA : ∀ f ∈ SA, f.codes.Nodup)
    {P H : Finset ℕ} (cf : Config P H) (T : Finset Data) (hne : T.Nonempty)
    (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T) (hmc : MaskCond T)
    (hrm : RangeMin P H T) (hsize : P.card + H.card + T.card ≤ 8) :
    7 ≤ P.card + H.card + T.card ∧
    (P.card + H.card + T.card = 7 → InFam SB P H T) ∧
    (P.card + H.card + T.card = 8 → HasCentres P T → InFam SA P H T) := by
  have hP9 : ∀ x ∈ P, x < 9 := fun x hx => Finset.mem_range.1 (cf.subP hx)
  have hH8 : ∀ x ∈ H, x < 8 := fun x hx => by
    have := Finset.mem_Icc.1 (cf.subH hx); omega
  set p := bitsOf 9 P with hp
  set h := bitsOf 8 H with hh
  have B : Bits P H p h := ⟨testBit_bitsOf 9 P hP9, testBit_bitsOf 8 H hH8⟩
  have hpc : popc p = P.card := popc_eq P p B.p hP9
  have hhc : popc h = H.card := popc_eq H h B.h (fun x hx => by have := hH8 x hx; omega)
  have hplt : p < 512 := bitsOf_lt 9 P
  have hhlt : h < 256 := bitsOf_lt 8 H
  have heven : h % 2 = 0 := by
    have h0 : h.testBit 0 = false := by
      rw [Bool.eq_false_iff]
      intro c
      have := Finset.mem_Icc.1 (cf.subH ((B.h 0).1 c))
      omega
    rw [Nat.testBit_zero] at h0
    have := of_decide_eq_false h0
    omega
  obtain ⟨j, hj⟩ : ∃ j, h = 2 * j := ⟨h / 2, by omega⟩
  have hseg : segB p (2 * j) = true := by
    rw [← hj]
    unfold segB
    rw [allB_iff]
    intro c hc
    rw [Bool.or_eq_true, Bool.or_eq_true, B.p, B.p, B.h, or_assoc]
    exact cf.seg c hc
  have hTpos : 0 < T.card := hne.card_pos
  have hkey := hT.keys p hplt j (by omega) hseg (by rw [← hj, hpc, hhc]; omega)
  rw [← hj] at hkey
  obtain ⟨c, hc, hk⟩ := List.mem_map.1 hkey
  have ok := allCf_mem _ hT.runs c hc
  have chk := allChk_mem _ _ _ hT.checks c hc
  have chk' := chk
  unfold checkCf at chk'
  simp only [Bool.and_eq_true] at chk'
  obtain ⟨⟨⟨_, hch⟩, hcr⟩, _⟩ := chk'
  rw [Nat.blt_eq] at hch
  have hcr := Nat.eq_of_beq_eq_true hcr
  unfold keyOf at hk
  have ecp : c.p = p := by omega
  have ech : c.h = h := by omega
  have B' : Bits P H c.p c.h := by rw [ecp, ech]; exact B
  have hr : T.card ≤ c.r := by
    rw [ecp, ech, hpc, hhc] at hcr; omega
  obtain ⟨ee, M, hee, hmin⟩ := match_cfg ok chk B' T hadm hwc hmc hrm hr
  unfold checkEE at hee
  simp only [Bool.and_eq_true] at hee
  obtain ⟨⟨⟨⟨_, hnd⟩, h7⟩, hB⟩, hA⟩ := hee
  have hnd := nodupB_sound _ hnd
  have esize : popc c.p + popc c.h + ee.length = P.card + H.card + T.card := by
    rw [ecp, ech, hpc, hhc, M.card]
  rw [esize] at h7 hB hA
  rw [Nat.ble_eq] at h7
  refine ⟨h7, fun e7 => ?_, fun e8 hcen => ?_⟩
  · rw [e7] at hB
    exact inFam_of_memFm B' M nB hnd (by simpa using hB)
  · rw [e8, centreB_of B' M hadm hcen, hmin] at hA
    exact inFam_of_memFm B' M nA hnd (by simpa using hA)

/-- Every weak cover has a range-minimal weak cover inside it. -/
theorem exists_rangeMin {P H : Finset ℕ} (T : Finset Data) (hwc : WeakCover P H T) :
    ∃ U ⊆ T, WeakCover P H U ∧ RangeMin P H U := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases h : RangeMin P H T
    · exact ⟨T, subset_rfl, hwc, h⟩
    · unfold RangeMin at h
      push Not at h
      obtain ⟨d, hd, hc⟩ := h
      obtain ⟨U, hU, h1, h2⟩ := ih _ (Finset.erase_ssubset hd) hc
      exact ⟨U, hU.trans (Finset.erase_subset _ _), h1, h2⟩

/-- No weak cover with the mask condition and a nonempty type set has size at most `6`. -/
theorem no_six {SB SA : List Fm} {tab : List Cf} (hT : TableOk SB SA tab)
    (nB : ∀ f ∈ SB, f.codes.Nodup) (nA : ∀ f ∈ SA, f.codes.Nodup)
    {P H : Finset ℕ} (cf : Config P H) (T : Finset Data) (hne : T.Nonempty)
    (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T) (hmc : MaskCond T)
    (hsize : P.card + H.card + T.card ≤ 6) : False := by
  obtain ⟨U, hU, h1, h2⟩ := exists_rangeMin T hwc
  have hUc := Finset.card_le_card hU
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e] at h1
    have := (empty_types cf h1 (by omega)).1
    have h8 : (Finset.Icc 1 8 : Finset ℕ).card = 8 := by simp
    rw [← this] at h8
    omega
  obtain ⟨n, hn⟩ := hmc
  have := (lists_min hT nB nA cf U hUne (fun d hd => hadm d (hU hd)) h1
    ⟨n, hn.1, fun d hd => hn.2 d (hU hd)⟩ h2 (by omega)).1
  omega

end J8
