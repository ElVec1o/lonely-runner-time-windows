/- Soundness of `J8.C.checkCert` against the real window statement. -/
import LRSpectrumFull.J8.Cert
import LRSpectrumFull.NearestInteger
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace J8.C
open LRSpectrumFull J8

def ev (p : Poly) (z : Int) : Int := p.foldr (fun a acc => a + z * acc) 0

@[simp] lemma ev_nil (z : Int) : ev [] z = 0 := rfl
@[simp] lemma ev_cons (a : Int) (p : Poly) (z : Int) : ev (a :: p) z = a + z * ev p z := rfl

lemma ev_iadd (p q : Poly) (z : Int) : ev (iadd p q) z = ev p z + ev q z := by
  induction p generalizing q with
  | nil => show ev q z = 0 + ev q z; ring
  | cons a p ih =>
    cases q with
    | nil =>
      show ev (a :: iadd p []) z = _
      rw [ev_cons, ih, ev_cons, ev_nil]; ring
    | cons b q =>
      show ev (Int.add a b :: iadd p q) z = _
      rw [ev_cons, ih, ev_cons, ev_cons]
      show a + b + _ = _; ring

lemma ev_ismul (c : Int) (p : Poly) (z : Int) : ev (ismul c p) z = c * ev p z := by
  induction p with
  | nil => show (0 : Int) = c * 0; ring
  | cons a p ih =>
    show ev (Int.mul c a :: ismul c p) z = _
    rw [ev_cons, ih, ev_cons]; show c * a + _ = _; ring

lemma ev_isub (p q : Poly) (z : Int) : ev (isub p q) z = ev p z - ev q z := by
  unfold isub; rw [ev_iadd, ev_ismul]; ring

lemma ev_imul (p q : Poly) (z : Int) : ev (imul p q) z = ev p z * ev q z := by
  induction p with
  | nil => show (0 : Int) = 0 * ev q z; ring
  | cons a p ih =>
    show ev (iadd (ismul a q) (0 :: imul p q)) z = _
    rw [ev_iadd, ev_ismul, ev_cons, ih, ev_cons]; ring

lemma ev_shiftG (y1 : Int) (p : Poly) (z : Int) : ev (shiftG y1 p) z = ev p (y1 + z) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    show ev (iadd [a] (imul [y1, 1] (shiftG y1 p))) z = _
    rw [ev_iadd, ev_imul, ih]
    simp only [ev_cons, ev_nil]; ring

lemma ev_shift (y1 : Int) (p : Poly) (z : Int) : ev (shift y1 p) z = ev p (y1 + z) := by
  unfold shift
  by_cases h : y1 = 0
  · rw [decide_eq_true h]
    show ev p z = _
    rw [h, zero_add]
  · rw [decide_eq_false h]
    exact ev_shiftG y1 p z

lemma ite'_true {b : Bool} {x : Bool} (h : ite' b x false = true) : b = true ∧ x = true := by
  cases b
  · exact absurd (show false = true from h) (by decide)
  · exact ⟨rfl, h⟩

lemma ev_nonneg (p : Poly) (z : Int) (hz : 0 ≤ z) (h : nonneg p = true) : 0 ≤ ev p z := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have h' := ite'_true h
    have ha : 0 ≤ a := by
      cases a with
      | ofNat k => exact Int.natCast_nonneg k
      | negSucc k => exact absurd (show false = true from h'.1) (by decide)
    rw [ev_cons]
    exact add_nonneg ha (mul_nonneg hz (ih h'.2))

/-- Value of a big speed at `N`. -/
def bigVal (d : CD) (N : Int) : Int :=
  (d.n * (N - d.c') + d.rho - d.rho') / (d.c' - d.c) * (N - d.c) - d.rho

/-- The speeds of a family at `N`. -/
def speedVals (F : Sp) (N : Int) : List Int :=
  F.piv.map (fun a => N - a) ++ F.half.map (fun a => 2 * N - (2 * a + 1)) ++
    F.big.map (fun d => bigVal d N)

lemma ev_nPoly (M r y1 z : Int) : ev (nPoly M r y1) z = r + M * (y1 + z) := by
  simp only [nPoly, ev_cons, ev_nil]; ring

lemma ev_wBig (M r y1 : Int) (d : CD) (z : Int) (h : jOk M r y1 d = true) :
    ev (wBig M r y1 (nPoly M r y1) d) z = bigVal d (r + M * (y1 + z)) := by
  simp only [jOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hD, h0⟩, h1⟩ := h
  unfold wBig bigVal
  rw [ev_isub, ev_imul, ev_isub, ev_nPoly]
  simp only [ev_cons, ev_nil, mul_zero, add_zero]
  have key : (d.c' - d.c) * ev (jPoly M r y1 d) z
      = d.n * (r + M * (y1 + z) - d.c') + d.rho - d.rho' := by
    simp only [jPoly, ev_cons, ev_nil, mul_zero, add_zero]
    linear_combination h0 + z * h1
  rw [← key, Int.mul_ediv_cancel_left _ hD]

lemma allJ_mem (M r y1 : Int) (l : List CD) (h : allJ M r y1 l = true) :
    ∀ d ∈ l, jOk M r y1 d = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := ite'_true h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h'.1
    · exact ih h'.2 d hd

lemma speeds_vals (M r y1 : Int) (F : Sp) (z : Int) (h : allJ M r y1 F.big = true) :
    (speeds M r y1 F).map (fun p => ev p z) = speedVals F (r + M * (y1 + z)) := by
  unfold speeds speedVals
  simp only [List.map_append, List.map_map]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · apply List.map_congr_left; intro a _
    simp [Function.comp, wPiv, ev_isub, ev_nPoly]
  · apply List.map_congr_left; intro a _
    simp [Function.comp, wHalf, ev_isub, ev_ismul, ev_nPoly]
  · apply List.map_congr_left; intro d hd
    exact ev_wBig M r y1 d z (allJ_mem M r y1 _ h d hd)

lemma allSpeeds_mem (NP tn td : Poly) (ws zs : List Poly)
    (h : allSpeeds NP tn td ws zs = true) :
    ∀ w ∈ ws, ∃ q : Poly, speedOk NP tn td q w = true := by
  induction ws generalizing zs with
  | nil => simp
  | cons a ws ih =>
    cases zs with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons q zs =>
      have h' := ite'_true (show ite' (speedOk NP tn td q a) (allSpeeds NP tn td ws zs) false = true from h)
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨q, h'.1⟩
      · exact ih zs h'.2 w hw

/-- From the two integer inequalities to the real goodness statement. -/
lemma good_of_int (N tn td w Z : Int) (hN : 0 < N) (htd : 0 < td)
    (h1 : 0 ≤ N * (w * tn - Z * td) - td) (h2 : 0 ≤ N * (td - (w * tn - Z * td)) - td) :
    1 / (N : ℝ) ≤ nearestIntDist ((w : ℝ) * ((tn : ℝ) / td)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have htd' : (0 : ℝ) < td := by exact_mod_cast htd
  have h1' : (0 : ℝ) ≤ N * (w * tn - Z * td) - td := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ N * (td - (w * tn - Z * td)) - td := by exact_mod_cast h2
  set x : ℝ := (w : ℝ) * ((tn : ℝ) / td) with hx
  have hxz : x - Z = ((w : ℝ) * tn - Z * td) / td := by rw [hx]; field_simp
  have lo : 1 / (N : ℝ) ≤ x - Z := by
    rw [hxz, div_le_div_iff₀ hN' htd']; nlinarith
  have hi : x - Z ≤ 1 - 1 / (N : ℝ) := by
    have e : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / N := by field_simp
    rw [hxz, e, div_le_div_iff₀ htd' hN']; nlinarith
  have pos : 0 < 1 / (N : ℝ) := by positivity
  have hf : Int.fract x = x - Z := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, Z, by ring⟩
  unfold nearestIntDist
  rw [hf]
  exact le_min lo (by linarith)

/-- **Certificate soundness** (the real statement of the certificate theorem for one line). -/
theorem checkCert_sound (M : Int) (F : Sp) (C : Ct) (h : checkCert M F C = true)
    (y : Int) (hy : C.y1 ≤ y) :
    let N : Int := Int.ofNat C.r + M * y
    10 ≤ N ∧ ∃ t : ℝ, 1 / (N : ℝ) ≤ t ∧ t ≤ ((N : ℝ) - 1) / (((N : ℝ) - 9) * N) ∧
      ∀ w ∈ speedVals F N, 1 / (N : ℝ) ≤ nearestIntDist ((w : ℝ) * t) := by
  intro N
  obtain ⟨z, hz, rfl⟩ : ∃ z : Int, 0 ≤ z ∧ y = C.y1 + z := ⟨y - C.y1, by omega, by omega⟩
  unfold checkCert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hj, _⟩, _⟩, htd⟩, hlo⟩, hhi⟩, h10⟩, hsp⟩ := h
  have etd := ev_nonneg _ z hz htd
  have elo := ev_nonneg _ z hz hlo
  have ehi := ev_nonneg _ z hz hhi
  have e10 := ev_nonneg _ z hz h10
  simp only [ev_isub, ev_imul, ev_shift, ev_nPoly, ev_cons, ev_nil, mul_zero, add_zero]
    at etd elo ehi e10
  set tn := ev C.tn (C.y1 + z) with htn
  set td := ev C.td (C.y1 + z) with htdd
  have hN10 : 10 ≤ N := by simp only [N]; omega
  have htdpos : 0 < td := by omega
  refine ⟨hN10, (tn : ℝ) / td, ?_, ?_, ?_⟩
  · have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have htd' : (0 : ℝ) < td := by exact_mod_cast htdpos
    rw [div_le_div_iff₀ hN' htd']
    have : td ≤ N * tn := by simp only [N]; omega
    have : (td : ℝ) ≤ N * tn := by exact_mod_cast this
    linarith
  · have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h9 : (0 : ℝ) < (N : ℝ) - 9 := by
      have : (10 : ℝ) ≤ N := by exact_mod_cast hN10
      linarith
    have htd' : (0 : ℝ) < td := by exact_mod_cast htdpos
    rw [div_le_div_iff₀ htd' (mul_pos h9 hN')]
    have : (N - 9) * N * tn ≤ (N - 1) * td := by simp only [N]; omega
    have : ((N : ℝ) - 9) * N * tn ≤ ((N : ℝ) - 1) * td := by exact_mod_cast this
    linarith
  · intro w hw
    have hm := speeds_vals M (Int.ofNat C.r) C.y1 F z hj
    change w ∈ speedVals F (Int.ofNat C.r + M * (C.y1 + z)) at hw
    rw [← hm, List.mem_map] at hw
    obtain ⟨wp, hwp, rfl⟩ := hw
    obtain ⟨q, hq⟩ := allSpeeds_mem _ _ _ _ _ hsp wp hwp
    unfold speedOk at hq
    have hq' := ite'_true hq
    have a := ev_nonneg _ z hz hq'.1
    have b := ev_nonneg _ z hz hq'.2
    simp only [ev_isub, ev_imul, ev_shift, ev_nPoly] at a b
    exact good_of_int N tn td (ev wp z) (ev q z) (by omega) htdpos a b

end J8.C
