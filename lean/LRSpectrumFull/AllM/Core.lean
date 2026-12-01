/- **All-`m` certificate: leaf checker and its soundness.**
A leaf is a residue class `N ≡ nu (mod M)`, `N ≥ b`.  With `N = b + M u`, `u ≥ 0`, it lists at
most 35 speeds (quadratics in `u`) and a chain of open bad intervals covering the window of
`(N, m = N - 36)`.  All inequalities are checked by positivity of coefficients in `u`. -/
import LRSpectrumFull.J9.Family

namespace LRSpectrumFull.AllM

open LRSpectrumFull.J3 LRSpectrumFull.J9

/-- The conclusion for one `N` (35 speeds or fewer, `m = N - 36`). -/
def Good35 (N : ℕ) : Prop :=
  ∃ W : Finset ℕ, W.card ≤ 35 ∧ (∀ w ∈ W, N - 36 < w) ∧ Covers N (N - 36) W

/-- A speed `(c0 + c1 u + c2 u²) / D`. -/
structure Q where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  D : ℤ

def Q.num (q : Q) (u : ℤ) : ℤ := q.c0 + q.c1 * u + q.c2 * (u * u)

def Q.val (q : Q) (u : ℤ) : ℕ := (q.num u / q.D).toNat

/-- Leaf data.  `H`: omitted pivots.  `S`: extra speeds `(D, a, n, q, r)`, the speed being
`(N-a)(nN-q)/D + r`.  `C`: chain links `(speed index, z at u = 0, slope of z in u)`. -/
structure LeafD where
  nu : ℕ
  M : ℕ
  b : ℕ
  H : List ℕ
  S : List (ℤ × ℤ × ℤ × ℤ × ℤ)
  C : List (ℕ × ℤ × ℤ)

def quadOf (b M : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ → Q
  | (D, a, n, q, r) =>
    ⟨(b - a) * (n * b - q) + r * D, (b - a) * (n * M) + M * (n * b - q), M * (n * M), D⟩

def speeds (L : LeafD) : List Q :=
  ((List.range 36).filter (fun a => !L.H.contains a)).map
      (fun a => (⟨(L.b : ℤ) - (a : ℤ), (L.M : ℤ), 0, 1⟩ : Q))
    ++ L.S.map (quadOf (L.b : ℤ) (L.M : ℤ))

/-- Integrality, and `speed > m = N - 36`. -/
def spOK (b M : ℤ) (q : Q) : Bool :=
  decide (0 < q.D) && decide (q.num 0 % q.D = 0) && decide (q.num 1 % q.D = 0)
    && decide (q.num 2 % q.D = 0)
    && decide (0 < q.c0 - q.D * (b - 36)) && decide (0 ≤ q.c1 - q.D * M) && decide (0 ≤ q.c2)

def pos5 (e0 e1 e2 e3 e4 : ℤ) : Bool :=
  decide (0 < e0) && decide (0 ≤ e1) && decide (0 ≤ e2) && decide (0 ≤ e3) && decide (0 ≤ e4)

/-- `left < 1` for the first link: `P > D (z N - 1)`. -/
def firstOK (b M : ℤ) (q : Q) (z0 z1 : ℤ) : Bool :=
  pos5 (q.c0 - q.D * (z0 * b - 1)) (q.c1 - q.D * (z0 * M + z1 * b)) (q.c2 - q.D * (z1 * M)) 0 0

/-- Strict overlap: `D (z N + 1) P' > D' (z' N - 1) P`. -/
def joinOK (b M : ℤ) (q : Q) (z0 z1 : ℤ) (q' : Q) (y0 y1 : ℤ) : Bool :=
  let a0 := z0 * b + 1
  let a1 := z0 * M + z1 * b
  let a2 := z1 * M
  let d0 := y0 * b - 1
  let d1 := y0 * M + y1 * b
  let d2 := y1 * M
  pos5 (q.D * (a0 * q'.c0) - q'.D * (d0 * q.c0))
    (q.D * (a0 * q'.c1 + a1 * q'.c0) - q'.D * (d0 * q.c1 + d1 * q.c0))
    (q.D * (a0 * q'.c2 + a1 * q'.c1 + a2 * q'.c0)
      - q'.D * (d0 * q.c2 + d1 * q.c1 + d2 * q.c0))
    (q.D * (a1 * q'.c2 + a2 * q'.c1) - q'.D * (d1 * q.c2 + d2 * q.c1))
    (q.D * (a2 * q'.c2) - q'.D * (d2 * q.c2))

/-- Right end of the last link: `D (z N + 1)(N - 36) > (N - 1) P`. -/
def lastOK (b M : ℤ) (q : Q) (z0 z1 : ℤ) : Bool :=
  let a0 := z0 * b + 1
  let a1 := z0 * M + z1 * b
  let a2 := z1 * M
  pos5 (q.D * (a0 * (b - 36)) - (b - 1) * q.c0)
    (q.D * (a0 * M + a1 * (b - 36)) - ((b - 1) * q.c1 + M * q.c0))
    (q.D * (a1 * M + a2 * (b - 36)) - ((b - 1) * q.c2 + M * q.c1))
    (q.D * (a2 * M) - M * q.c2) 0

def goChain (b M : ℤ) (sp : List Q) (q : Q) (z0 z1 : ℤ) : List (ℕ × ℤ × ℤ) → Bool
  | [] => lastOK b M q z0 z1
  | (i, y0, y1) :: rest =>
    match sp[i]? with
    | none => false
    | some q' => joinOK b M q z0 z1 q' y0 y1 && goChain b M sp q' y0 y1 rest

def chainOK (b M : ℤ) (sp : List Q) : List (ℕ × ℤ × ℤ) → Bool
  | [] => false
  | (i, y0, y1) :: rest =>
    match sp[i]? with
    | none => false
    | some q => firstOK b M q y0 y1 && goChain b M sp q y0 y1 rest

def leafOK (L : LeafD) : Bool :=
  decide (L.b % L.M = L.nu) && decide (72 ≤ L.b) &&
    (let sp := speeds L
     decide (sp.length ≤ 35) && sp.all (spOK (L.b : ℤ) (L.M : ℤ))
       && chainOK (L.b : ℤ) (L.M : ℤ) sp L.C)

/-! ### Soundness -/

theorem pos5_sound {e0 e1 e2 e3 e4 : ℤ} (h : pos5 e0 e1 e2 e3 e4 = true) {u : ℤ} (hu : 0 ≤ u) :
    0 < e0 + e1 * u + e2 * u ^ 2 + e3 * u ^ 3 + e4 * u ^ 4 := by
  simp only [pos5, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have a1 := mul_nonneg h1 hu
  have a2 := mul_nonneg h2 (pow_nonneg hu 2)
  have a3 := mul_nonneg h3 (pow_nonneg hu 3)
  have a4 := mul_nonneg h4 (pow_nonneg hu 4)
  omega

theorem dvd_num (q : Q) (h0 : q.num 0 % q.D = 0) (h1 : q.num 1 % q.D = 0)
    (h2 : q.num 2 % q.D = 0) (u : ℤ) : q.D ∣ q.num u := by
  have d0 : q.D ∣ q.num 0 := Int.dvd_of_emod_eq_zero h0
  have d1 : q.D ∣ q.num 1 := Int.dvd_of_emod_eq_zero h1
  have d2 : q.D ∣ q.num 2 := Int.dvd_of_emod_eq_zero h2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u * (u - 1) = 2 * k := by
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self (u - 1)
    exact ⟨k, by rw [two_mul, ← hk]; ring⟩
  have e : q.num u = q.num 0 + u * (q.num 1 - q.num 0)
      + k * (q.num 2 - 2 * q.num 1 + q.num 0) := by
    have e' : q.num 2 - 2 * q.num 1 + q.num 0 = 2 * q.c2 := by unfold Q.num; ring
    rw [e']
    have : k * (2 * q.c2) = q.c2 * (u * (u - 1)) := by rw [hk]; ring
    rw [this]; unfold Q.num; ring
  rw [e]
  exact dvd_add (dvd_add d0 (dvd_mul_of_dvd_right (dvd_sub d1 d0) _))
    (dvd_mul_of_dvd_right (dvd_add (dvd_sub d2 (dvd_mul_of_dvd_right d1 _)) d0) _)

/-- Facts on a checked speed at `N = b + M u`. -/
theorem sp_sound {b M : ℤ} {q : Q} (h : spOK b M q = true) {u : ℤ} (hu : 0 ≤ u)
    (hm : 0 ≤ b + M * u - 36) :
    0 < q.D ∧ q.D * (q.val u : ℤ) = q.num u ∧ b + M * u - 36 < (q.val u : ℤ) := by
  simp only [spOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hD, h0⟩, h1⟩, h2⟩, g0⟩, g1⟩, g2⟩ := h
  have hgt : q.D * (b + M * u - 36) < q.num u := by
    have e : q.num u - q.D * (b + M * u - 36)
        = (q.c0 - q.D * (b - 36)) + (q.c1 - q.D * M) * u + q.c2 * (u * u) := by
      unfold Q.num; ring
    have a1 := mul_nonneg g1 hu
    have a2 := mul_nonneg g2 (mul_nonneg hu hu)
    omega
  obtain ⟨k, hk⟩ := dvd_num q h0 h1 h2 u
  have ek : q.num u / q.D = k := by
    rw [hk]; exact Int.mul_ediv_cancel_left _ (ne_of_gt hD)
  have hgt' : b + M * u - 36 < k := by
    rw [hk] at hgt; exact lt_of_mul_lt_mul_left hgt hD.le
  have ev : (q.val u : ℤ) = k := by
    unfold Q.val; rw [ek]; exact Int.toNat_of_nonneg (by omega)
  exact ⟨hD, by rw [ev, hk], by rw [ev]; exact hgt'⟩

/-- Bad interval with integer centre. -/
theorem bad_int {N : ℕ} (hN : 2 ≤ N) {W : Finset ℕ} {w : ℕ} (hw : w ∈ W) (z : ℤ) {t : ℝ}
    (h1 : (N : ℝ) * z - 1 < t * ((N : ℝ) * w)) (h2 : t * ((N : ℝ) * w) < (N : ℝ) * z + 1) :
    ∃ w ∈ W, nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨w, hw, nid_lt_near z (one_div_le_one_div_of_le two_pos hN2) ?_ ?_⟩
  · have e : (z : ℝ) - 1 / (N : ℝ) = ((N : ℝ) * z - 1) / N := by field_simp
    rw [e, div_lt_iff₀ hN0]; linarith
  · have e : (z : ℝ) + 1 / (N : ℝ) = ((N : ℝ) * z + 1) / N := by field_simp
    rw [e, lt_div_iff₀ hN0]; linarith

/-- Real value of a checked speed: `D w = P(u)`. -/
def IsVal (q : Q) (u : ℤ) (w : ℕ) : Prop :=
  0 < q.D ∧ q.D * (w : ℤ) = q.num u

theorem join_sound {b M : ℤ} {q q' : Q} {z0 z1 y0 y1 : ℤ} (h : joinOK b M q z0 z1 q' y0 y1 = true)
    {u : ℤ} (hu : 0 ≤ u) {w w' : ℕ} (hw : IsVal q u w) (hw' : IsVal q' u w') :
    ((b + M * u) * (y0 + y1 * u) - 1) * (w : ℤ)
      < ((b + M * u) * (z0 + z1 * u) + 1) * (w' : ℤ) := by
  have p := pos5_sound (show pos5 _ _ _ _ _ = true from h) hu
  have key : q.D * (((b + M * u) * (z0 + z1 * u) + 1) * q'.num u)
      - q'.D * (((b + M * u) * (y0 + y1 * u) - 1) * q.num u)
      = (q.D * q'.D) * (((b + M * u) * (z0 + z1 * u) + 1) * (w' : ℤ)
          - ((b + M * u) * (y0 + y1 * u) - 1) * (w : ℤ)) := by
    rw [← hw.2, ← hw'.2]; ring
  have p' : 0 < q.D * (((b + M * u) * (z0 + z1 * u) + 1) * q'.num u)
      - q'.D * (((b + M * u) * (y0 + y1 * u) - 1) * q.num u) := by
    refine lt_of_lt_of_eq p ?_
    unfold Q.num; ring
  rw [key] at p'
  have := pos_of_mul_pos_right p' (mul_pos hw.1 hw'.1).le
  omega

theorem first_sound {b M : ℤ} {q : Q} {z0 z1 : ℤ} (h : firstOK b M q z0 z1 = true)
    {u : ℤ} (hu : 0 ≤ u) {w : ℕ} (hw : IsVal q u w) :
    (b + M * u) * (z0 + z1 * u) - 1 < (w : ℤ) := by
  have p := pos5_sound (show pos5 _ _ _ _ _ = true from h) hu
  have p' : 0 < q.num u - q.D * ((b + M * u) * (z0 + z1 * u) - 1) := by
    refine lt_of_lt_of_eq p ?_
    unfold Q.num; ring
  rw [← hw.2, ← mul_sub] at p'
  have := pos_of_mul_pos_right p' hw.1.le
  omega

theorem last_sound {b M : ℤ} {q : Q} {z0 z1 : ℤ} (h : lastOK b M q z0 z1 = true)
    {u : ℤ} (hu : 0 ≤ u) {w : ℕ} (hw : IsVal q u w) :
    (b + M * u - 1) * (w : ℤ) < ((b + M * u) * (z0 + z1 * u) + 1) * (b + M * u - 36) := by
  have p := pos5_sound (show pos5 _ _ _ _ _ = true from h) hu
  have p' : 0 < q.D * (((b + M * u) * (z0 + z1 * u) + 1) * (b + M * u - 36))
      - (b + M * u - 1) * q.num u := by
    refine lt_of_lt_of_eq p ?_
    unfold Q.num; ring
  have e : q.D * (((b + M * u) * (z0 + z1 * u) + 1) * (b + M * u - 36))
      - (b + M * u - 1) * q.num u
      = q.D * (((b + M * u) * (z0 + z1 * u) + 1) * (b + M * u - 36)
          - (b + M * u - 1) * (w : ℤ)) := by
    rw [← hw.2]; ring
  rw [e] at p'
  have := pos_of_mul_pos_right p' hw.1.le
  omega

/-- The chain lemma. -/
theorem go_sound {N : ℕ} (hN : 72 ≤ N) {W : Finset ℕ} {b M u : ℤ} (hu : 0 ≤ u)
    (eN : (N : ℤ) = b + M * u) (sp : List Q)
    (hsp : ∀ q ∈ sp, IsVal q u (q.val u) ∧ q.val u ∈ W)
    {t : ℝ} (hwin : t * (((N : ℝ) - 36) * N) ≤ (N : ℝ) - 1) :
    ∀ (C : List (ℕ × ℤ × ℤ)) (q : Q) (z0 z1 : ℤ), q ∈ sp → goChain b M sp q z0 z1 C = true →
      (N : ℝ) * ((z0 + z1 * u : ℤ) : ℝ) - 1 < t * ((N : ℝ) * (q.val u : ℕ)) →
      ∃ w ∈ W, nearestIntDist ((w : ℝ) * t) < 1 / (N : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  intro C
  induction C with
  | nil =>
    intro q z0 z1 hq h h1
    by_cases c : t * ((N : ℝ) * (q.val u : ℕ)) < (N : ℝ) * ((z0 + z1 * u : ℤ) : ℝ) + 1
    · exact bad_int hN2 (hsp q hq).2 _ h1 c
    exfalso
    have c' := not_lt.1 c
    have l := last_sound (show lastOK b M q z0 z1 = true from h) hu (hsp q hq).1
    rw [← eN] at l
    have l' : ((N : ℝ) - 1) * (q.val u : ℕ)
        < ((N : ℝ) * ((z0 + z1 * u : ℤ) : ℝ) + 1) * ((N : ℝ) - 36) := by
      exact_mod_cast l
    have h36 : (0 : ℝ) ≤ (N : ℝ) - 36 := by
      have : (72 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have a := mul_le_mul_of_nonneg_right c' h36
    have bb := mul_le_mul_of_nonneg_right hwin (Nat.cast_nonneg (q.val u) : (0 : ℝ) ≤ _)
    have e : t * ((N : ℝ) * (q.val u : ℕ)) * ((N : ℝ) - 36)
        = t * (((N : ℝ) - 36) * N) * (q.val u : ℕ) := by ring
    rw [e] at a
    exact absurd (lt_of_le_of_lt (le_trans a bb) l') (lt_irrefl _)
  | cons x rest ih =>
    obtain ⟨i, y0, y1⟩ := x
    intro q z0 z1 hq h h1
    by_cases c : t * ((N : ℝ) * (q.val u : ℕ)) < (N : ℝ) * ((z0 + z1 * u : ℤ) : ℝ) + 1
    · exact bad_int hN2 (hsp q hq).2 _ h1 c
    have c' := not_lt.1 c
    simp only [goChain] at h
    split at h
    · exact absurd h Bool.false_ne_true
    rename_i q' hq'
    rw [Bool.and_eq_true] at h
    have hm' : q' ∈ sp := List.mem_of_getElem? hq'
    have j := join_sound h.1 hu (hsp q hq).1 (hsp q' hm').1
    rw [← eN] at j
    have j' : ((N : ℝ) * ((y0 + y1 * u : ℤ) : ℝ) - 1) * (q.val u : ℕ)
        < ((N : ℝ) * ((z0 + z1 * u : ℤ) : ℝ) + 1) * (q'.val u : ℕ) := by
      exact_mod_cast j
    have hpos : (0 : ℝ) < (q.val u : ℕ) := by
      rcases Nat.eq_zero_or_pos (q.val u) with h0 | h0
      · exfalso
        rw [h0, Nat.cast_zero, mul_zero, mul_zero] at c' h1
        have e1 : (N : ℤ) * (z0 + z1 * u) + 1 ≤ 0 := by exact_mod_cast c'
        have e2 : (N : ℤ) * (z0 + z1 * u) - 1 < 0 := by exact_mod_cast h1
        rw [h0, Nat.cast_zero, mul_zero] at j'
        have e3 : (0 : ℤ) < ((N : ℤ) * (z0 + z1 * u) + 1) * (q'.val u : ℤ) := by
          exact_mod_cast j'
        have := mul_nonpos_of_nonpos_of_nonneg e1 (Int.natCast_nonneg (q'.val u))
        omega
      · exact_mod_cast h0
    exact ih q' y0 y1 hm' h.2 (step hpos (Nat.cast_nonneg _) c' j')

theorem leaf_sound (L : LeafD) (h : leafOK L = true) :
    ∀ N : ℕ, N % L.M = L.nu → L.b ≤ N → Good35 N := by
  intro N hmod hb
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbm, h72⟩, ⟨hlen, hall⟩, hch⟩ := h
  have hmb : N % L.M = L.b % L.M := by rw [hmod, hbm]
  obtain ⟨v, hv⟩ : L.M ∣ N - L.b := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmb)
  have hNv : N = L.b + L.M * v := by omega
  have eN : (N : ℤ) = (L.b : ℤ) + (L.M : ℤ) * (v : ℤ) := by
    rw [hNv]; push_cast; ring
  have hu : (0 : ℤ) ≤ (v : ℤ) := Int.natCast_nonneg v
  have hN72 : 72 ≤ N := le_trans h72 hb
  set sp := speeds L with hspdef
  set W : Finset ℕ := (sp.map (fun q => q.val (v : ℤ))).toFinset with hW
  have hmemW : ∀ q ∈ sp, q.val (v : ℤ) ∈ W := fun q hq => by
    rw [hW, List.mem_toFinset]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  have hfacts : ∀ q ∈ sp, 0 < q.D ∧ q.D * (q.val (v:ℤ) : ℤ) = q.num v ∧
      (L.b : ℤ) + (L.M : ℤ) * (v : ℤ) - 36 < (q.val (v:ℤ) : ℤ) := fun q hq =>
    sp_sound (List.all_eq_true.1 hall q hq) hu (by omega)
  refine ⟨W, ?_, ?_, ?_⟩
  · refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map]; exact hlen
  · intro w hw
    rw [hW, List.mem_toFinset] at hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
    have := (hfacts q hq).2.2
    omega
  intro t hlo hhi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have em : ((N - 36 : ℕ) : ℝ) = (N : ℝ) - 36 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [em] at hhi
  have h36 : (0 : ℝ) < (N : ℝ) - 36 := by
    have : (72 : ℝ) ≤ N := by exact_mod_cast hN72
    linarith
  have htN : 1 ≤ t * (N : ℝ) := (div_le_iff₀ hN0).1 hlo
  have hwin : t * (((N : ℝ) - 36) * N) ≤ (N : ℝ) - 1 :=
    (le_div_iff₀ (mul_pos h36 hN0)).1 hhi
  have hsp : ∀ q ∈ sp, IsVal q v (q.val v) ∧ q.val (v:ℤ) ∈ W := fun q hq =>
    ⟨⟨(hfacts q hq).1, (hfacts q hq).2.1⟩, hmemW q hq⟩
  cases hC : L.C with
  | nil => rw [hC] at hch; exact absurd hch Bool.false_ne_true
  | cons x rest =>
    obtain ⟨i, y0, y1⟩ := x
    rw [hC] at hch
    simp only [chainOK] at hch
    split at hch
    · exact absurd hch Bool.false_ne_true
    rename_i q hq
    rw [Bool.and_eq_true] at hch
    have hm : q ∈ sp := List.mem_of_getElem? hq
    refine go_sound hN72 hu eN sp hsp hwin rest q y0 y1 hm hch.2 ?_
    have f := first_sound hch.1 hu (hsp q hm).1
    rw [← eN] at f
    have f' : (N : ℝ) * ((y0 + y1 * (v:ℤ) : ℤ) : ℝ) - 1 < (q.val (v:ℤ) : ℕ) := by
      exact_mod_cast f
    refine lt_of_lt_of_le f' ?_
    have := mul_le_mul_of_nonneg_right htN (Nat.cast_nonneg (q.val (v:ℤ)) : (0 : ℝ) ≤ _)
    rw [one_mul, mul_assoc] at this
    exact this

/-! ### The residue tree -/

/-- Header of a proved leaf: `(M, nu, b)`. -/
abbrev Hdr := ℕ × ℕ × ℕ

def Valid (h : Hdr) : Prop := ∀ N : ℕ, N % h.1 = h.2.1 → h.2.2 ≤ N → Good35 N

def LeafD.hdr (L : LeafD) : Hdr := (L.M, L.nu, L.b)

theorem valid_of_all (l : List LeafD) (h : l.all leafOK = true) :
    ∀ x ∈ l.map LeafD.hdr, Valid x := by
  intro x hx
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
  exact leaf_sound L (List.all_eq_true.1 h L hL)

inductive Tree where
  | empty : Tree
  | leaf : ℕ → Tree
  | thr : ℕ → ℕ → Tree → Tree
  | split : ℕ → List Tree → Tree

/-- Least `N ≥ 731` in the class `r mod M`. -/
def lo (r M : ℕ) : ℕ := 731 + (r + (M - 731 % M)) % M

/-- Does header `i` apply to the whole class `r mod M` from `from_` on? -/
def useOK (hs : List Hdr) (r M i from_ : ℕ) : Bool :=
  match hs[i]? with
  | none => false
  | some h => decide (M % h.1 = 0) && decide (r % h.1 = h.2.1) && decide (h.2.2 ≤ from_)

/-- `check hs t r M hi`: `t` covers all `N ≡ r (mod M)`, `731 ≤ N` (and `N < hi` if given). -/
def check (hs : List Hdr) : Tree → ℕ → ℕ → Option ℕ → Bool
  | .empty, r, M, hi => match hi with
    | none => false
    | some h => decide (h ≤ lo r M)
  | .leaf i, r, M, _ => useOK hs r M i (lo r M)
  | .thr T i sub, r, M, hi =>
    useOK hs r M i T && (match hi with | none => true | some h => decide (T ≤ h))
      && check hs sub r M (some T)
  | .split p ch, r, M, hi => decide (0 < p) && decide (ch.length = p) && goL ch 0 r M p hi
where goL : List Tree → ℕ → ℕ → ℕ → ℕ → Option ℕ → Bool
  | [], _, _, _, _, _ => true
  | t :: ts, j, r, M, p, hi => check hs t (r + j * M) (M * p) hi && goL ts (j + 1) r M p hi

def Below (hi : Option ℕ) (N : ℕ) : Prop :=
  match hi with
  | none => True
  | some h => N < h

theorem lo_le {r M N : ℕ} (hM : 0 < M) (h : N % M = r) (hN : 731 ≤ N) : lo r M ≤ N := by
  obtain ⟨e, rfl⟩ : ∃ e, N = 731 + e := ⟨N - 731, by omega⟩
  have hc : 731 % M < M := Nat.mod_lt _ hM
  have key : (r + (M - 731 % M)) % M = e % M := by
    rw [← h, Nat.mod_add_mod]
    have e1 : 731 + e + (M - 731 % M) = e + M * (731 / M + 1) := by
      have := Nat.mod_add_div 731 M
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e1, Nat.add_mul_mod_self_left]
  unfold lo; rw [key]
  have := Nat.mod_le e M
  omega

theorem use_sound {hs : List Hdr} (hv : ∀ x ∈ hs, Valid x) {r M i f : ℕ}
    (h : useOK hs r M i f = true) {N : ℕ} (hr : N % M = r) (hf : f ≤ N) : Good35 N := by
  unfold useOK at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine hv x (List.mem_of_getElem? hx) N ?_ (le_trans h.2 hf)
  have d : x.1 ∣ M := Nat.dvd_of_mod_eq_zero h.1.1
  rw [← h.1.2, ← hr, Nat.mod_mod_of_dvd _ d]

mutual
theorem check_sound (hs : List Hdr) (hv : ∀ x ∈ hs, Valid x) :
    ∀ (t : Tree) (r M : ℕ) (hi : Option ℕ), 0 < M → check hs t r M hi = true →
      ∀ N, 731 ≤ N → N % M = r → Below hi N → Good35 N
  | .empty, r, M, hi => by
    intro hM h N hN hr hb
    cases hi with
    | none => simp [check] at h
    | some x =>
      simp only [check, decide_eq_true_eq] at h
      have := lo_le hM hr hN
      simp only [Below] at hb
      omega
  | .leaf i, r, M, hi => by
    intro hM h N hN hr _
    simp only [check] at h
    exact use_sound hv h hr (lo_le hM hr hN)
  | .thr T i sub, r, M, hi => by
    intro hM h N hN hr _
    simp only [check, Bool.and_eq_true] at h
    by_cases c : T ≤ N
    · exact use_sound hv h.1.1 hr c
    · exact check_sound hs hv sub r M (some T) hM h.2 N hN hr (not_le.1 c)
  | .split p ch, r, M, hi => by
    intro hM h N hN hr hb
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hlen⟩, hg⟩ := h
    have hj : N / M % p < ch.length := by rw [hlen]; exact Nat.mod_lt _ hp
    have e : N % (M * p) = r + (0 + N / M % p) * M := by
      rw [Nat.mod_mul, hr, Nat.zero_add, Nat.mul_comm M]
    exact goL_sound hs hv ch 0 r M p hi (Nat.mul_pos hM hp) hg (N / M % p) hj N hN e hb
theorem goL_sound (hs : List Hdr) (hv : ∀ x ∈ hs, Valid x) :
    ∀ (ts : List Tree) (j r M p : ℕ) (hi : Option ℕ), 0 < M * p →
      check.goL hs ts j r M p hi = true →
      ∀ k, k < ts.length → ∀ N, 731 ≤ N → N % (M * p) = r + (j + k) * M → Below hi N → Good35 N
  | [], j, r, M, p, hi => by
    intro _ _ k hk
    exact absurd hk (Nat.not_lt_zero _)
  | t :: ts, j, r, M, p, hi => by
    intro hM h k hk N hN hr hb
    simp only [check.goL, Bool.and_eq_true] at h
    cases k with
    | zero => exact check_sound hs hv t _ _ hi hM h.1 N hN (by simpa using hr) hb
    | succ k =>
      refine goL_sound hs hv ts (j + 1) r M p hi hM h.2 k (Nat.lt_of_succ_lt_succ hk) N hN ?_ hb
      rw [hr]; congr 2; omega
end

theorem tree_sound (hs : List Hdr) (hv : ∀ x ∈ hs, Valid x) (t : Tree)
    (h : check hs t 0 1 none = true) : ∀ N, 731 ≤ N → Good35 N := fun N hN =>
  check_sound hs hv t 0 1 none Nat.one_pos h N hN (Nat.mod_one N) trivial

end LRSpectrumFull.AllM
