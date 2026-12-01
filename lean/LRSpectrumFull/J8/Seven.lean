/- J(8), module 10: Lemma `lem:seven` (J8.tex).  For the three families of `SB` with one further
speed `v` there is a good time for all large `N` of the class.

Steps 1 and 2 of the paper (the fixed speeds `U` are good at `t0`, `t8`, `t*` and on
`J = [g1, g2]`) are checked here by the certificate checker of module 9 with modulus `12`:
the floor polynomials are the data below, and at `g1`, `g2` they are the SAME lists, so goodness
on all of `J` follows by linearity.  Step 3 (the extra speed) is by hand. -/
import LRSpectrumFull.J8.Reduce
import LRSpectrumFull.J8.CertSound

set_option autoImplicit false

namespace J8

open Filter LRSpectrumFull J8.C

namespace Seven

/-- A fractional part in `[1/N, 1 - 1/N]` means good. -/
theorem not_bad_of (N w : ℕ) (t : ℝ) (z : ℤ) (h1 : 1 / (N : ℝ) ≤ (w : ℝ) * t - z)
    (h2 : (w : ℝ) * t - z ≤ 1 - 1 / (N : ℝ)) : ¬ Bad N w t := by
  intro bad
  obtain ⟨z', hz⟩ := (bad_iff _ _ _).1 bad
  rw [abs_lt] at hz
  have a : (z : ℝ) < z' := by linarith [hz.1, hz.2]
  have b : (z' : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast; linarith [hz.1, hz.2]
  have a' : z < z' := by exact_mod_cast a
  have b' : z' < z + 1 := by exact_mod_cast b
  omega

/-- The paper's Step 3, abstractly. -/
theorem core (N : ℕ) (hN : 27 ≤ N) (hodd : N % 2 = 1) (U : List ℤ) (ts g1 g2 : ℝ)
    (w0 : 1 / (N : ℝ) ∈ window N) (w8 : 1 / (((N - 8 : ℕ)) : ℝ) ∈ window N)
    (ws : ts ∈ window N) (wJ : Set.Icc g1 g2 ⊆ window N) (lt : g1 < g2)
    (G0 : ∀ w : ℕ, (w : ℤ) ∈ U → ¬ Bad N w (1 / (N : ℝ)))
    (G8 : ∀ w : ℕ, (w : ℤ) ∈ U → ¬ Bad N w (1 / (((N - 8 : ℕ)) : ℝ)))
    (Gs : ∀ w : ℕ, (w : ℤ) ∈ U → ¬ Bad N w ts)
    (GJ : ∀ w : ℕ, (w : ℤ) ∈ U → ∀ t ∈ Set.Icc g1 g2, ¬ Bad N w t)
    (last : ∀ i : ℕ, 1 ≤ i → g2 - g1 < 2 / ((N : ℝ) * ((N * (N - 8) * i : ℕ) : ℝ)) →
      ¬ Bad N (N * (N - 8) * i) ts)
    (v : ℕ) (v0 : 0 < v) (W : Finset ℕ) (hW : ∀ w ∈ W, w = v ∨ (w : ℤ) ∈ U) :
    ¬ Covers N W := by
  intro cov
  have forced : ∀ t ∈ window N, (∀ w : ℕ, (w : ℤ) ∈ U → ¬ Bad N w t) → Bad N v t := by
    intro t ht good
    obtain ⟨w, hw, bad⟩ := cov t ht
    rcases hW w hw with rfl | h
    · exact bad
    · exact absurd bad (good w h)
  have d0 : N ∣ v :=
    (bad_point N N v (by omega) le_rfl).1 (forced _ w0 G0)
  have d8 : N - 8 ∣ v :=
    (bad_point N (N - 8) v (by omega) (by omega)).1 (forced _ w8 G8)
  have cop : Nat.Coprime N (N - 8) := by
    have c8 : Nat.Coprime N 8 := by
      have c2 : Nat.Coprime N 2 := by
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
      exact c2.pow_right 3
    exact (Nat.coprime_self_sub_right (by omega : 8 ≤ N)).2 c8
  obtain ⟨i, hi⟩ := cop.mul_dvd_of_dvd_of_dvd d0 d8
  have i1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with z | p
    · rw [z, mul_zero] at hi; omega
    · exact p
  have len : g2 - g1 < 2 / ((N : ℝ) * v) := by
    refine bad_interval N v (by omega) (by omega) g1 (g2 - g1) (by linarith) (fun t ht => ?_)
    have ht' : t ∈ Set.Icc g1 g2 := ⟨ht.1, by linarith [ht.2]⟩
    exact forced t (wJ ht') (fun w hw => GJ w hw t ht')
  rw [hi] at len
  have bad := forced ts ws Gs
  rw [hi] at bad
  exact last i i1 len bad

/-- What one certificate gives, with its explicit time and floors. -/
theorem cert_point (M : ℤ) (F : Sp) (C : Ct) (h : checkCert M F C = true)
    (y : ℤ) (hy : C.y1 ≤ y) (N : ℕ) (eN : Int.ofNat C.r + M * y = (N : ℤ)) :
    27 ≤ N → 0 < ev C.td y ∧ ((ev C.tn y : ℝ) / ev C.td y) ∈ window N ∧
      ∀ wp ∈ speeds M (Int.ofNat C.r) C.y1 F, ∀ q : Poly,
        speedOk (nPoly M (Int.ofNat C.r) C.y1) (shift C.y1 C.tn) (shift C.y1 C.td) q wp = true →
        1 / (N : ℝ) ≤ (ev wp (y - C.y1) : ℝ) * ((ev C.tn y : ℝ) / ev C.td y)
            - (ev q (y - C.y1) : ℝ) ∧
          (ev wp (y - C.y1) : ℝ) * ((ev C.tn y : ℝ) / ev C.td y) - (ev q (y - C.y1) : ℝ)
            ≤ 1 - 1 / (N : ℝ) := by
  intro hN
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ y = C.y1 + z := ⟨y - C.y1, by omega, by omega⟩
  have ez : C.y1 + z - C.y1 = z := by omega
  rw [ez]
  unfold checkCert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htd⟩, hlo⟩, hhi⟩, _⟩, _⟩ := h
  have etd := ev_nonneg _ z hz htd
  have elo := ev_nonneg _ z hz hlo
  have ehi := ev_nonneg _ z hz hhi
  simp only [ev_isub, ev_imul, ev_shift, ev_nPoly, ev_cons, ev_nil, mul_zero, add_zero, eN]
    at etd elo ehi
  have tdpos : 0 < ev C.td (C.y1 + z) := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have htd' : (0 : ℝ) < (ev C.td (C.y1 + z) : ℝ) := by exact_mod_cast tdpos
  have h9 : (0 : ℝ) < (N : ℝ) - 9 := by
    have : (27 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨tdpos, ⟨?_, ?_⟩, ?_⟩
  · rw [div_le_div_iff₀ hN' htd']
    have a : ev C.td (C.y1 + z) ≤ (N : ℤ) * ev C.tn (C.y1 + z) := by omega
    have b : (ev C.td (C.y1 + z) : ℝ) ≤ (N : ℝ) * ev C.tn (C.y1 + z) := by exact_mod_cast a
    linarith
  · rw [div_le_div_iff₀ htd' (mul_pos h9 hN')]
    have a : ((N : ℤ) - 9) * N * ev C.tn (C.y1 + z) ≤ ((N : ℤ) - 1) * ev C.td (C.y1 + z) := by
      omega
    have b : ((N : ℝ) - 9) * N * ev C.tn (C.y1 + z) ≤ ((N : ℝ) - 1) * ev C.td (C.y1 + z) := by
      exact_mod_cast a
    linarith
  · intro wp _ q hq
    unfold speedOk at hq
    have hq' := J8.C.ite'_true hq
    have a := ev_nonneg _ z hz hq'.1
    have b := ev_nonneg _ z hz hq'.2
    simp only [ev_isub, ev_imul, ev_shift, ev_nPoly, eN] at a b
    set tn := ev C.tn (C.y1 + z)
    set td := ev C.td (C.y1 + z)
    set w := ev wp z
    set Z := ev q z
    have a' : (0 : ℝ) ≤ (N : ℝ) * ((w : ℝ) * tn - Z * td) - td := by exact_mod_cast a
    have b' : (0 : ℝ) ≤ (N : ℝ) * ((td : ℝ) - ((w : ℝ) * tn - Z * td)) - td := by
      exact_mod_cast b
    have e : (w : ℝ) * ((tn : ℝ) / td) - Z = ((w : ℝ) * tn - Z * td) / td := by
      field_simp
    have f : (1 : ℝ) - 1 / N = ((N : ℝ) - 1) / N := by field_simp
    rw [e, f]
    constructor
    · rw [div_le_div_iff₀ hN' htd']; nlinarith
    · rw [div_le_div_iff₀ htd' hN']; nlinarith

/-- The speeds `F` are good at the time of a certificate. -/
theorem good_at (M : ℤ) (F : Sp) (C : Ct) (h : checkCert M F C = true)
    (y : ℤ) (hy : C.y1 ≤ y) (N : ℕ) (eN : Int.ofNat C.r + M * y = (N : ℤ)) (hN : 27 ≤ N)
    (t : ℝ) (et : (ev C.tn y : ℝ) / ev C.td y = t) :
    t ∈ window N ∧ ∀ w : ℕ, (w : ℤ) ∈ speedVals F N → ¬ Bad N w t := by
  subst et
  obtain ⟨_, win, pt⟩ := cert_point M F C h y hy N eN hN
  refine ⟨win, fun w hw => ?_⟩
  have h' := h
  unfold checkCert at h'
  simp only [Bool.and_eq_true] at h'
  have hj := h'.1.1.1.1.1.1.1
  have hsp := h'.2
  have vals := speeds_vals M (Int.ofNat C.r) C.y1 F (y - C.y1) hj
  have e' : Int.ofNat C.r + M * (C.y1 + (y - C.y1)) = (N : ℤ) := by
    rw [show C.y1 + (y - C.y1) = y by omega]; exact eN
  rw [e'] at vals; rw [← vals] at hw
  obtain ⟨wp, hwp, e⟩ := List.mem_map.1 hw
  obtain ⟨q, hq⟩ := allSpeeds_mem _ _ _ _ _ hsp wp hwp
  have g := pt wp hwp q hq
  rw [e] at g
  rw [Int.cast_natCast] at g
  exact not_bad_of N w _ _ g.1 g.2

lemma allSpeeds_two (NP an ad bn bd : Poly) (ws zs : List Poly)
    (h : allSpeeds NP an ad ws zs = true) (k : allSpeeds NP bn bd ws zs = true) :
    ∀ w ∈ ws, ∃ q : Poly, speedOk NP an ad q w = true ∧ speedOk NP bn bd q w = true := by
  induction ws generalizing zs with
  | nil => simp
  | cons a ws ih =>
    cases zs with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons q zs =>
      have h' := J8.C.ite'_true (show ite' (speedOk NP an ad q a) (allSpeeds NP an ad ws zs) false
        = true from h)
      have k' := J8.C.ite'_true (show ite' (speedOk NP bn bd q a) (allSpeeds NP bn bd ws zs) false
        = true from k)
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨q, h'.1, k'.1⟩
      · exact ih zs h'.2 k'.2 w hw

/-- Two certificates with the same floors: good on the whole segment between their times. -/
theorem good_on (M : ℤ) (F : Sp) (r : ℕ) (Y : ℤ) (an ad bn bd : Poly) (z : List Poly)
    (h : checkCert M F ⟨r, Y, an, ad, z⟩ = true) (k : checkCert M F ⟨r, Y, bn, bd, z⟩ = true)
    (y : ℤ) (hy : Y ≤ y) (N : ℕ) (eN : Int.ofNat r + M * y = (N : ℤ)) (hN : 27 ≤ N)
    (g1 g2 : ℝ) (e1 : (ev an y : ℝ) / ev ad y = g1) (e2 : (ev bn y : ℝ) / ev bd y = g2) :
    Set.Icc g1 g2 ⊆ window N ∧
      ∀ w : ℕ, (w : ℤ) ∈ speedVals F N → ∀ t ∈ Set.Icc g1 g2, ¬ Bad N w t := by
  obtain ⟨_, wa, pa⟩ := cert_point M F _ h y hy N eN hN
  obtain ⟨_, wb, pb⟩ := cert_point M F _ k y hy N eN hN
  change (ev an y : ℝ) / ev ad y ∈ window N at wa
  change (ev bn y : ℝ) / ev bd y ∈ window N at wb
  rw [e1] at wa
  rw [e2] at wb
  refine ⟨fun t ht => ⟨wa.1.trans ht.1, ht.2.trans wb.2⟩, fun w hw t ht => ?_⟩
  have h' := h
  have k' := k
  unfold checkCert at h' k'
  simp only [Bool.and_eq_true] at h' k'
  have hj := h'.1.1.1.1.1.1.1
  have hsp := h'.2
  have ksp := k'.2
  have vals := speeds_vals M (Int.ofNat r) Y F (y - Y) hj
  have e' : Int.ofNat r + M * (Y + (y - Y)) = (N : ℤ) := by
    rw [show Y + (y - Y) = y by omega]; exact eN
  rw [e'] at vals; rw [← vals] at hw
  obtain ⟨wp, hwp, e⟩ := List.mem_map.1 hw
  obtain ⟨q, q1, q2⟩ := allSpeeds_two _ _ _ _ _ _ _ hsp ksp wp hwp
  have a := pa wp hwp q q1
  have b := pb wp hwp q q2
  dsimp only at a b
  rw [e, e1, Int.cast_natCast] at a
  rw [e, e2, Int.cast_natCast] at b
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have l : (w : ℝ) * g1 ≤ w * t := mul_le_mul_of_nonneg_left ht.1 w0
  have u : (w : ℝ) * t ≤ w * g2 := mul_le_mul_of_nonneg_left ht.2 w0
  exact not_bad_of N w t (ev q (y - Y)) (by linarith [a.1]) (by linarith [b.2])

/-! ### The two sets `U`, the times and the floors -/

/-- `N - 1, N - 3, N - 5, N - 6, N - 7, A, C1, B`. -/
def U1 : Sp := spOf ⟨234, 0, [8793945538946, 8798239457632, 8802535473540]⟩
/-- `N - 1, N - 3, N - 5, N - 6, N - 7, D, E`. -/
def U2 : Sp := spOf ⟨234, 0, [8793945538948, 8802535473538]⟩

/-- `N = r + 12 y`, and `N - a`, as polynomials in `y`. -/
def nm (r a : ℤ) : Poly := [r - a, 12]

noncomputable def prod3 (a b c : Poly) : Poly := imul a (imul b c)

noncomputable def star1n : Poly := nm 1 1
noncomputable def star1d : Poly := imul (nm 1 0) (nm 1 9)
noncomputable def g11n : Poly := iadd (isub (imul (nm 1 0) (nm 1 0)) (nm 1 0)) [6]
noncomputable def g11d : Poly := prod3 (nm 1 0) (nm 1 2) (nm 1 7)
noncomputable def g12n : Poly := isub (isub (imul (nm 1 0) (nm 1 0)) (ismul 5 (nm 1 0))) [4]
noncomputable def g12d : Poly := prod3 (nm 1 0) (nm 1 4) (nm 1 9)

noncomputable def star2n : Poly := nm 3 (-1)
noncomputable def star2d : Poly := imul (nm 3 0) (nm 3 7)
noncomputable def g21n : Poly := iadd (isub (imul (nm 3 0) (nm 3 0)) (ismul 3 (nm 3 0))) [4]
noncomputable def g21d : Poly := prod3 (nm 3 0) (nm 3 4) (nm 3 7)
noncomputable def g22n : Poly := isub (isub (imul (nm 3 0) (nm 3 0)) (ismul 3 (nm 3 0))) [6]
noncomputable def g22d : Poly := prod3 (nm 3 0) (nm 3 2) (nm 3 9)

def piv0 : List Poly := [[0], [0], [0], [0], [0]]
def piv1 : List Poly := [[1], [1], [1], [1], [1]]

noncomputable def a0 : Ct := ⟨1, 10, [1], nm 1 0, piv0 ++ [[-2, 2], [-1, 2], [-3, 3]]⟩
noncomputable def a8 : Ct := ⟨1, 10, [1], nm 1 8, piv1 ++ [[0, 2], [0, 2], [-2, 3]]⟩
noncomputable def as' : Ct := ⟨1, 10, star1n, star1d, piv1 ++ [[0, 2], [0, 2], [-1, 3]]⟩
def aJ : List Poly := piv1 ++ [[0, 2], [0, 2], [-2, 3]]
noncomputable def b0 : Ct := ⟨3, 10, [1], nm 3 0, piv0 ++ [[-2, 3], [-2, 2]]⟩
noncomputable def b8 : Ct := ⟨3, 10, [1], nm 3 8, piv1 ++ [[0, 3], [-1, 2]]⟩
noncomputable def bs' : Ct := ⟨3, 10, star2n, star2d, piv1 ++ [[-1, 3], [-1, 2]]⟩
def bJ : List Poly := piv1 ++ [[0, 3], [-1, 2]]

theorem ok_a0 : checkCert 12 U1 a0 = true := by decide +kernel
theorem ok_a8 : checkCert 12 U1 a8 = true := by decide +kernel
theorem ok_as : checkCert 12 U1 as' = true := by decide +kernel
theorem ok_a1 : checkCert 12 U1 ⟨1, 10, g11n, g11d, aJ⟩ = true := by decide +kernel
theorem ok_a2 : checkCert 12 U1 ⟨1, 10, g12n, g12d, aJ⟩ = true := by decide +kernel
theorem ok_b0 : checkCert 12 U2 b0 = true := by decide +kernel
theorem ok_b8 : checkCert 12 U2 b8 = true := by decide +kernel
theorem ok_bs : checkCert 12 U2 bs' = true := by decide +kernel
theorem ok_b1 : checkCert 12 U2 ⟨3, 10, g21n, g21d, bJ⟩ = true := by decide +kernel
theorem ok_b2 : checkCert 12 U2 ⟨3, 10, g22n, g22d, bJ⟩ = true := by decide +kernel

lemma ev_nm (r a y : ℤ) : ev (nm r a) y = r - a + 12 * y := by
  simp only [nm, ev_cons, ev_nil]; ring

/-- Lemma `lem:seven` (1). -/
theorem seven_one (N : ℕ) (hN : 127 ≤ N) (cls : N % 12 = 1) (v : ℕ) (v0 : 0 < v)
    (W : Finset ℕ) (hW : ∀ w ∈ W, w = v ∨ (w : ℤ) ∈ speedVals U1 N) : ¬ Covers N W := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, N = 1 + 12 * y := ⟨N / 12, by omega⟩
  have y10 : (10 : ℤ) ≤ (y : ℤ) := by omega
  have eN : Int.ofNat 1 + 12 * (y : ℤ) = (N : ℤ) := by
    change (1 : ℤ) + 12 * (y : ℤ) = (N : ℤ); omega
  have h27 : 27 ≤ N := by omega
  have x : (N : ℝ) = 1 + 12 * ((y : ℤ) : ℝ) := by
    rw [hy]; push_cast; ring
  have big : (127 : ℝ) ≤ N := by exact_mod_cast hN
  have c8 : (((N - 8 : ℕ)) : ℝ) = (N : ℝ) - 8 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have n0 : (N : ℝ) ≠ 0 := by linarith
  have n2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have n4 : (N : ℝ) - 4 ≠ 0 := by linarith
  have n7 : (N : ℝ) - 7 ≠ 0 := by linarith
  have n9 : (N : ℝ) - 9 ≠ 0 := by linarith
  have p0 : (0 : ℝ) < N := by linarith
  have p2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have p4 : (0 : ℝ) < (N : ℝ) - 4 := by linarith
  have p7 : (0 : ℝ) < (N : ℝ) - 7 := by linarith
  have p8 : (0 : ℝ) < (N : ℝ) - 8 := by linarith
  have p9 : (0 : ℝ) < (N : ℝ) - 9 := by linarith
  -- the five times
  have t0 := good_at 12 U1 a0 ok_a0 y y10 N eN h27 (1 / (N : ℝ)) (by
    show ((ev [1] y : ℤ) : ℝ) / (ev (nm 1 0) y : ℤ) = _
    simp only [ev_nm, ev_cons, ev_nil]; rw [x]; push_cast; ring)
  have t8 := good_at 12 U1 a8 ok_a8 y y10 N eN h27 (1 / (((N - 8 : ℕ)) : ℝ)) (by
    show ((ev [1] y : ℤ) : ℝ) / (ev (nm 1 8) y : ℤ) = _
    simp only [ev_nm, ev_cons, ev_nil]; rw [c8, x]; push_cast; ring)
  have ts := good_at 12 U1 as' ok_as y y10 N eN h27
    (((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 9))) (by
    show ((ev star1n y : ℤ) : ℝ) / (ev star1d y : ℤ) = _
    simp only [star1n, star1d, ev_imul, ev_nm]; rw [x]; push_cast; ring)
  have tJ := good_on 12 U1 1 10 g11n g11d g12n g12d aJ ok_a1 ok_a2 y y10 N eN h27
    (((N : ℝ) ^ 2 - N + 6) / ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 7)))
    (((N : ℝ) ^ 2 - 5 * N - 4) / ((N : ℝ) * ((N : ℝ) - 4) * ((N : ℝ) - 9)))
    (by
      simp only [g11n, g11d, prod3, ev_iadd, ev_isub, ev_imul, ev_nm, ev_cons, ev_nil]
      rw [x]; push_cast; ring)
    (by
      simp only [g12n, g12d, prod3, ev_iadd, ev_isub, ev_ismul, ev_imul, ev_nm, ev_cons, ev_nil]
      rw [x]; push_cast; ring)
  have len : ((N : ℝ) ^ 2 - 5 * N - 4) / ((N : ℝ) * ((N : ℝ) - 4) * ((N : ℝ) - 9))
      - ((N : ℝ) ^ 2 - N + 6) / ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 7))
      = (80 * (N : ℝ) - 272) /
        ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7) * ((N : ℝ) - 9)) := by
    field_simp
    ring
  have lenpos : (0 : ℝ) < (80 * (N : ℝ) - 272) /
      ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7) * ((N : ℝ) - 9)) :=
    div_pos (by linarith) (mul_pos (mul_pos (mul_pos (mul_pos p0 p2) p4) p7) p9)
  refine core N h27 (by omega) (speedVals U1 N) _ _ _ t0.1 t8.1 ts.1 tJ.1
    (by linarith) t0.2 t8.2 ts.2 tJ.2 ?_ v v0 W hW
  intro i i1 short
  have vc : (((N * (N - 8) * i : ℕ)) : ℝ) = (N : ℝ) * ((N : ℝ) - 8) * i := by
    rw [Nat.cast_mul, Nat.cast_mul, c8]
  have ip : (1 : ℝ) ≤ i := by exact_mod_cast i1
  -- the size of `i`
  have small : 8 * i + 9 < N := by
    by_contra c
    have c' : (N : ℝ) ≤ 8 * (i : ℝ) + 9 := by exact_mod_cast (not_lt.1 c)
    rw [len, vc, div_lt_div_iff₀ (mul_pos (mul_pos (mul_pos (mul_pos p0 p2) p4) p7) p9)
      (mul_pos p0 (mul_pos (mul_pos p0 p8) (by linarith)))] at short
    have cubic : 16 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7))
        ≤ (80 * (N : ℝ) - 272) * ((N : ℝ) * ((N : ℝ) - 8)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 big) (sq_nonneg ((N : ℝ))),
        mul_nonneg (sub_nonneg.2 big) p0.le, sub_nonneg.2 big]
    have s1 : 2 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7)) * ((N : ℝ) - 9)
        ≤ (80 * (N : ℝ) - 272) * ((N : ℝ) * ((N : ℝ) - 8)) * i := by
      have a : (N : ℝ) - 9 ≤ 8 * i := by linarith
      have P : (0 : ℝ) ≤ 2 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7)) :=
        mul_nonneg (by norm_num) (mul_pos (mul_pos p2 p4) p7).le
      calc _ ≤ 2 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7)) * (8 * i) :=
            mul_le_mul_of_nonneg_left a P
        _ = 16 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7)) * i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right cubic (by linarith)
    have s2 := mul_le_mul_of_nonneg_left s1 (mul_nonneg p0.le p0.le)
    nlinarith [s2, short]
  have smallR : 8 * (i : ℝ) + 10 ≤ N := by exact_mod_cast (show 8 * i + 10 ≤ N by omega)
  have val : (((N * (N - 8) * i : ℕ)) : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 9)))
      - (((i * N : ℕ) : ℤ) : ℝ) = 8 * i / ((N : ℝ) - 9) := by
    rw [vc]; push_cast; field_simp; ring
  refine not_bad_of N _ _ ((i * N : ℕ) : ℤ) ?_ ?_
  · rw [val, div_le_div_iff₀ p0 p9]
    nlinarith [mul_le_mul_of_nonneg_right ip p0.le]
  · rw [val, show (1 : ℝ) - 1 / N = ((N : ℝ) - 1) / N by field_simp,
      div_le_div_iff₀ p9 p0]
    nlinarith [mul_le_mul_of_nonneg_right smallR p0.le]

/-- Lemma `lem:seven` (2). -/
theorem seven_two (N : ℕ) (hN : 127 ≤ N) (cls : N % 12 = 3) (v : ℕ) (v0 : 0 < v)
    (W : Finset ℕ) (hW : ∀ w ∈ W, w = v ∨ (w : ℤ) ∈ speedVals U2 N) : ¬ Covers N W := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, N = 3 + 12 * y := ⟨N / 12, by omega⟩
  have y10 : (10 : ℤ) ≤ (y : ℤ) := by omega
  have eN : Int.ofNat 3 + 12 * (y : ℤ) = (N : ℤ) := by
    change (3 : ℤ) + 12 * (y : ℤ) = (N : ℤ); omega
  have h27 : 27 ≤ N := by omega
  have x : (N : ℝ) = 3 + 12 * ((y : ℤ) : ℝ) := by
    rw [hy]; push_cast; ring
  have big : (127 : ℝ) ≤ N := by exact_mod_cast hN
  have c8 : (((N - 8 : ℕ)) : ℝ) = (N : ℝ) - 8 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have n0 : (N : ℝ) ≠ 0 := by linarith
  have n2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have n4 : (N : ℝ) - 4 ≠ 0 := by linarith
  have n7 : (N : ℝ) - 7 ≠ 0 := by linarith
  have n9 : (N : ℝ) - 9 ≠ 0 := by linarith
  have p0 : (0 : ℝ) < N := by linarith
  have p2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have p4 : (0 : ℝ) < (N : ℝ) - 4 := by linarith
  have p7 : (0 : ℝ) < (N : ℝ) - 7 := by linarith
  have p8 : (0 : ℝ) < (N : ℝ) - 8 := by linarith
  have p9 : (0 : ℝ) < (N : ℝ) - 9 := by linarith
  have t0 := good_at 12 U2 b0 ok_b0 y y10 N eN h27 (1 / (N : ℝ)) (by
    show ((ev [1] y : ℤ) : ℝ) / (ev (nm 3 0) y : ℤ) = _
    simp only [ev_nm, ev_cons, ev_nil]; rw [x]; push_cast; ring)
  have t8 := good_at 12 U2 b8 ok_b8 y y10 N eN h27 (1 / (((N - 8 : ℕ)) : ℝ)) (by
    show ((ev [1] y : ℤ) : ℝ) / (ev (nm 3 8) y : ℤ) = _
    simp only [ev_nm, ev_cons, ev_nil]; rw [c8, x]; push_cast; ring)
  have ts := good_at 12 U2 bs' ok_bs y y10 N eN h27
    (((N : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 7))) (by
    show ((ev star2n y : ℤ) : ℝ) / (ev star2d y : ℤ) = _
    simp only [star2n, star2d, ev_imul, ev_nm]; rw [x]; push_cast; ring)
  have tJ := good_on 12 U2 3 10 g21n g21d g22n g22d bJ ok_b1 ok_b2 y y10 N eN h27
    (((N : ℝ) ^ 2 - 3 * N + 4) / ((N : ℝ) * ((N : ℝ) - 4) * ((N : ℝ) - 7)))
    (((N : ℝ) ^ 2 - 3 * N - 6) / ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 9)))
    (by
      simp only [g21n, g21d, prod3, ev_iadd, ev_isub, ev_ismul, ev_imul, ev_nm, ev_cons, ev_nil]
      rw [x]; push_cast; ring)
    (by
      simp only [g22n, g22d, prod3, ev_iadd, ev_isub, ev_ismul, ev_imul, ev_nm, ev_cons, ev_nil]
      rw [x]; push_cast; ring)
  have len : ((N : ℝ) ^ 2 - 3 * N - 6) / ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 9))
      - ((N : ℝ) ^ 2 - 3 * N + 4) / ((N : ℝ) * ((N : ℝ) - 4) * ((N : ℝ) - 7))
      = (80 * (N : ℝ) - 240) /
        ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7) * ((N : ℝ) - 9)) := by
    field_simp
    ring
  have lenpos : (0 : ℝ) < (80 * (N : ℝ) - 240) /
      ((N : ℝ) * ((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 7) * ((N : ℝ) - 9)) :=
    div_pos (by linarith) (mul_pos (mul_pos (mul_pos (mul_pos p0 p2) p4) p7) p9)
  refine core N h27 (by omega) (speedVals U2 N) _ _ _ t0.1 t8.1 ts.1 tJ.1
    (by linarith) t0.2 t8.2 ts.2 tJ.2 ?_ v v0 W hW
  intro i i1 short
  have vc : (((N * (N - 8) * i : ℕ)) : ℝ) = (N : ℝ) * ((N : ℝ) - 8) * i := by
    rw [Nat.cast_mul, Nat.cast_mul, c8]
  have ip : (1 : ℝ) ≤ i := by exact_mod_cast i1
  have small : 8 * i + 7 < N := by
    by_contra c
    have c' : (N : ℝ) ≤ 8 * (i : ℝ) + 7 := by exact_mod_cast (not_lt.1 c)
    rw [len, vc, div_lt_div_iff₀ (mul_pos (mul_pos (mul_pos (mul_pos p0 p2) p4) p7) p9)
      (mul_pos p0 (mul_pos (mul_pos p0 p8) (by linarith)))] at short
    have cubic : 16 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 9))
        ≤ (80 * (N : ℝ) - 240) * ((N : ℝ) * ((N : ℝ) - 8)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 big) (sq_nonneg ((N : ℝ))),
        mul_nonneg (sub_nonneg.2 big) p0.le, sub_nonneg.2 big]
    have s1 : 2 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 9)) * ((N : ℝ) - 7)
        ≤ (80 * (N : ℝ) - 240) * ((N : ℝ) * ((N : ℝ) - 8)) * i := by
      have a : (N : ℝ) - 7 ≤ 8 * i := by linarith
      have P : (0 : ℝ) ≤ 2 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 9)) :=
        mul_nonneg (by norm_num) (mul_pos (mul_pos p2 p4) p9).le
      calc _ ≤ 2 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 9)) * (8 * i) :=
            mul_le_mul_of_nonneg_left a P
        _ = 16 * (((N : ℝ) - 2) * ((N : ℝ) - 4) * ((N : ℝ) - 9)) * i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right cubic (by linarith)
    have s2 := mul_le_mul_of_nonneg_left s1 (mul_nonneg p0.le p0.le)
    nlinarith [s2, short]
  have smallR : 8 * (i : ℝ) + 8 ≤ N := by exact_mod_cast (show 8 * i + 8 ≤ N by omega)
  have iN : 1 ≤ i * N := Nat.mul_pos (by omega) (by omega)
  have val : (((N * (N - 8) * i : ℕ)) : ℝ) * (((N : ℝ) + 1) / ((N : ℝ) * ((N : ℝ) - 7)))
      - ((((i * N : ℕ) : ℤ) - 1 : ℤ) : ℝ) = 1 - 8 * i / ((N : ℝ) - 7) := by
    rw [vc]; push_cast; field_simp; ring
  have p7' : (0 : ℝ) < (N : ℝ) - 7 := p7
  refine not_bad_of N _ _ (((i * N : ℕ) : ℤ) - 1) ?_ ?_
  · have a : 8 * (i : ℝ) / ((N : ℝ) - 7) ≤ ((N : ℝ) - 1) / N := by
      rw [div_le_div_iff₀ p7' p0]
      nlinarith [mul_le_mul_of_nonneg_right smallR p0.le]
    have f : ((N : ℝ) - 1) / N = 1 - 1 / N := by field_simp
    rw [val]; linarith
  · have a : 1 / (N : ℝ) ≤ 8 * (i : ℝ) / ((N : ℝ) - 7) := by
      rw [div_le_div_iff₀ p0 p7']
      nlinarith [mul_le_mul_of_nonneg_right ip p0.le]
    rw [val]; linarith

lemma class_one {c1 c2 : ℕ} (h1 : c1 = 8793945538946) (h2 : c2 = 8802535473540) (N : ℕ)
    (a : (dec c1).jInt N) (b : (dec c2).jInt N) : N % 12 = 1 := by
  subst h1 h2
  have e1 : dec 8793945538946 = ⟨2, 8, 1, 0, -1⟩ := by decide
  have e2 : dec 8802535473540 = ⟨4, 8, 1, 0, 1⟩ := by decide
  rw [e1] at a; rw [e2] at b
  unfold Data.jInt Data.D at a b
  dsimp only at a b
  omega

lemma class_two {c1 c2 : ℕ} (h1 : c1 = 8793945538948) (h2 : c2 = 8802535473538) (N : ℕ)
    (a : (dec c1).jInt N) (b : (dec c2).jInt N) : N % 12 = 3 := by
  subst h1 h2
  have e1 : dec 8793945538948 = ⟨4, 8, 1, 0, -1⟩ := by decide
  have e2 : dec 8802535473538 = ⟨2, 8, 1, 0, 1⟩ := by decide
  rw [e1] at a; rw [e2] at b
  unfold Data.jInt Data.D at a b
  dsimp only at a b
  omega

/-- The speeds of a family whose pivots and codes lie among those of `⟨q, 0, cs⟩`. -/
theorem fam_sub (f : Fm) (q : ℕ) (cs : List ℕ) (hp : f.p < 512) (hq : q < 512) (h0 : f.h = 0)
    (piv : ∀ a < 9, f.p.testBit a = true → q.testBit a = true) (sub : ∀ i ∈ f.codes, i ∈ cs)
    (shp : ∀ i ∈ cs, dC i < dC' i ∧ dC' i ≤ 8) (N : ℕ) (hN : 127 ≤ N) (cls : InClass f N)
    (w : ℕ) (hw : FamSpeed f N w) : (w : ℤ) ∈ speedVals (spOf ⟨q, 0, cs⟩) N := by
  unfold speedVals
  rcases hw with ⟨a, ha, e⟩ | ⟨a, ha, _⟩ | ⟨i, hi, e⟩
  · have a9 : a < 9 := by
      by_contra c
      have : f.p < 2 ^ a :=
        lt_of_lt_of_le hp (Nat.pow_le_pow_right (n := 2) (i := 9) (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow this] at ha
      exact Bool.noConfusion ha
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ?_))
    refine ⟨Int.ofNat a, List.mem_map.2 ⟨a, List.mem_filter.2
      ⟨List.mem_range.2 a9, piv a a9 ha⟩, rfl⟩, ?_⟩
    change (N : ℤ) - (a : ℤ) = (w : ℤ)
    omega
  · rw [h0, Nat.zero_testBit] at ha
    exact Bool.noConfusion ha
  · have sh := shp i (sub i hi)
    refine List.mem_append_right _ (List.mem_map.2 ?_)
    refine ⟨cdOf i, List.mem_map_of_mem (sub i hi), ?_⟩
    have jv := cls i hi
    have Dne : (((dC' i - dC i : ℕ)) : ℤ) ≠ 0 := by omega
    have e1 : (cdOf i).c' - (cdOf i).c = (((dC' i - dC i : ℕ)) : ℤ) := by
      show ((dC' i : ℕ) : ℤ) - ((dC i : ℕ) : ℤ) = _
      omega
    have jv' : (((dC' i - dC i : ℕ)) : ℤ) ∣
        (cdOf i).n * ((N : ℤ) - (cdOf i).c') + (cdOf i).rho - (cdOf i).rho' := jv
    obtain ⟨k, hk⟩ := jv'
    have bv : bigVal (cdOf i) N = k * ((N : ℤ) - (cdOf i).c) - (cdOf i).rho := by
      unfold bigVal
      rw [e1, hk, Int.mul_ediv_cancel_left _ Dne]
    have hD : (((dec i).D : ℕ) : ℚ) ≠ 0 := by
      have : (dec i).D ≠ 0 := by
        show dC' i - dC i ≠ 0
        omega
      exact_mod_cast this
    have j' : (dec i).j N = (k : ℚ) := by
      unfold Data.j
      rw [div_eq_iff hD]
      have c := congrArg (fun z : ℤ => (z : ℚ)) hk
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast] at c
      have c' : ((dec i).n : ℚ) * ((N : ℚ) - ((dec i).c' : ℚ)) + ((dec i).rho : ℚ)
          - ((dec i).rho' : ℚ) = (((dec i).D : ℕ) : ℚ) * (k : ℚ) := by
        have f1 : (((cdOf i).n : ℤ) : ℚ) = ((dec i).n : ℚ) := by
          show (((dN i : ℕ) : ℤ) : ℚ) = ((dN i : ℕ) : ℚ)
          push_cast; rfl
        have f2 : (((cdOf i).c' : ℤ) : ℚ) = ((dec i).c' : ℚ) := by
          show (((dC' i : ℕ) : ℤ) : ℚ) = ((dC' i : ℕ) : ℚ)
          push_cast; rfl
        rw [f1, f2] at c
        exact c
      rw [c', mul_comm]
    have Qv : (dec i).Q N = ((bigVal (cdOf i) N : ℤ) : ℚ) := by
      have f5 : (((cdOf i).c : ℤ) : ℚ) = ((dec i).c : ℚ) := by
        show (((dC i : ℕ) : ℤ) : ℚ) = ((dC i : ℕ) : ℚ)
        push_cast; rfl
      have f3 : (((cdOf i).rho : ℤ) : ℚ) = ((dec i).rho : ℚ) := rfl
      rw [bv]
      unfold Data.Q
      rw [j']
      push_cast [f5, f3]
      rfl
    rw [← e] at Qv
    exact_mod_cast Qv.symm

end Seven

open Seven

/-- **Module 10** (Lemma `lem:seven`). -/
theorem sevenSB : SevenSB := by
  intro f hf
  filter_upwards [eventually_ge_atTop 127] with N hN cls v v0 W hW
  simp only [SB, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · have c1 : N % 12 = 1 := class_one rfl rfl N
      (cls _ List.mem_cons_self) (cls _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))
    refine seven_one N hN c1 v v0 W (fun w hw => ?_)
    rcases hW w hw with h | h
    · exact Or.inl h
    · refine Or.inr (fam_sub _ 234 _ (by norm_num) (by norm_num) rfl ?_ ?_ ?_ N hN cls w h)
      · decide
      · decide
      · decide
  · have c3 : N % 12 = 3 := class_two rfl rfl N
      (cls _ List.mem_cons_self) (cls _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine seven_two N hN c3 v v0 W (fun w hw => ?_)
    rcases hW w hw with h | h
    · exact Or.inl h
    · refine Or.inr (fam_sub _ 234 _ (by norm_num) (by norm_num) rfl ?_ ?_ ?_ N hN cls w h)
      · decide
      · decide
      · decide
  · have c1 : N % 12 = 1 := class_one rfl rfl N
      (cls _ List.mem_cons_self) (cls _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine seven_one N hN c1 v v0 W (fun w hw => ?_)
    rcases hW w hw with h | h
    · exact Or.inl h
    · refine Or.inr (fam_sub _ 234 _ (by norm_num) (by norm_num) rfl ?_ ?_ ?_ N hN cls w h)
      · decide
      · decide
      · decide

end J8
