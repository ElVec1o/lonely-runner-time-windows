/- J(8), module 9: from the certificates to `CertSA`. -/
import LRSpectrumFull.J8.Reduce
import LRSpectrumFull.J8.CertSound

set_option autoImplicit false

namespace J8

open Filter LRSpectrumFull J8.C

theorem allCert_mem {S : List Fm} (h : AllCert S) : ∀ f ∈ S, FamCert f := by
  induction S with
  | nil => simp
  | cons a l ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.1
    · exact ih h.2 f hf

theorem allCert_append {S U : List Fm} (h : AllCert S) (k : AllCert U) : AllCert (S ++ U) := by
  induction S with
  | nil => exact k
  | cons a l ih => exact ⟨h.1, ih h.2⟩

theorem allCert_flatten (L : List (List Fm)) (h : ∀ S ∈ L, AllCert S) : AllCert L.flatten := by
  induction L with
  | nil => exact trivial
  | cons a l ih =>
    exact allCert_append (h a List.mem_cons_self) (ih fun S hS => h S (List.mem_cons_of_mem _ hS))

theorem bit_lt {p a : ℕ} (hp : p < 512) (ha : p.testBit a = true) : a < 9 := by
  by_contra c
  have : p < 2 ^ a :=
    lt_of_lt_of_le hp (Nat.pow_le_pow_right (n := 2) (i := 9) (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow this] at ha
  exact Bool.noConfusion ha

theorem mem_bitsL {p a : ℕ} (hp : p < 512) (ha : p.testBit a = true) :
    Int.ofNat a ∈ bitsL p :=
  List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_range.2 (bit_lt hp ha), ha⟩, rfl⟩

theorem maskB_of (l : List CD)
    (r : ℤ) (k : ∀ d ∈ l, (d.n * (r - d.c') + d.rho - d.rho') % (d.c' - d.c) = 0) :
    J8.C.maskB l r = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ite' (decide ((a.n * (r - a.c') + a.rho - a.rho') % (a.c' - a.c) = 0))
      (J8.C.maskB l r) false = true
    rw [decide_eq_true (k a List.mem_cons_self)]
    exact ih fun d hd => k d (List.mem_cons_of_mem _ hd)

/-- The shape condition, for one code. -/
theorem shape_code {f : Fm} (h : shapeB f = true) :
    f.p < 512 ∧ f.h < 512 ∧ ∀ i ∈ f.codes, dC i < dC' i ∧ dC' i ≤ 8 := by
  unfold shapeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, fun i hi => ?_⟩
  have := h.2 i hi
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩

theorem D_dvd_2520 (D : ℕ) (h0 : 0 < D) (h : D ≤ 8) : D ∣ 2520 := by
  interval_cases D <;> norm_num

/-- For a code of admissible shape: integral index at `N` gives the mask at `N % 2520`, and the
value of the type at `N` is `bigVal`. -/
theorem code_facts (i N : ℕ) (lt : dC i < dC' i) (le : dC' i ≤ 8) (hj : (dec i).jInt N) :
    (((cdOf i).n * (((N % 2520 : ℕ) : ℤ) - (cdOf i).c') + (cdOf i).rho - (cdOf i).rho')
        % ((cdOf i).c' - (cdOf i).c) = 0) ∧
      (dec i).Q N = ((bigVal (cdOf i) N : ℤ) : ℚ) := by
  have e : (cdOf i).c' - (cdOf i).c = ((dC' i - dC i : ℕ) : ℤ) := by
    show ((dC' i : ℕ) : ℤ) - ((dC i : ℕ) : ℤ) = _
    omega
  have hj' : ((dC' i - dC i : ℕ) : ℤ) ∣
      (cdOf i).n * ((N : ℤ) - (cdOf i).c') + (cdOf i).rho - (cdOf i).rho' := hj
  have h2520 : ((dC' i - dC i : ℕ) : ℤ) ∣ (2520 : ℤ) := by
    exact_mod_cast D_dvd_2520 (dC' i - dC i) (by omega) (by omega)
  constructor
  · rw [e]
    apply Int.emod_eq_zero_of_dvd
    have split : (N : ℤ) = ((N % 2520 : ℕ) : ℤ) + 2520 * ((N / 2520 : ℕ) : ℤ) := by
      omega
    have : (cdOf i).n * (((N % 2520 : ℕ) : ℤ) - (cdOf i).c') + (cdOf i).rho - (cdOf i).rho'
        = ((cdOf i).n * ((N : ℤ) - (cdOf i).c') + (cdOf i).rho - (cdOf i).rho')
          - 2520 * ((cdOf i).n * ((N / 2520 : ℕ) : ℤ)) := by
      rw [split]; push_cast; ring
    rw [this]
    exact dvd_sub hj' (dvd_mul_of_dvd_left h2520 _)
  · obtain ⟨k, hk⟩ := hj'
    have Dne : ((dC' i - dC i : ℕ) : ℤ) ≠ 0 := by omega
    have bv : bigVal (cdOf i) N = k * ((N : ℤ) - (cdOf i).c) - (cdOf i).rho := by
      unfold bigVal
      rw [e, hk, Int.mul_ediv_cancel_left _ Dne]
    have hD : (((dec i).D : ℕ) : ℚ) ≠ 0 := by
      have : (dec i).D ≠ 0 := by
        show dC' i - dC i ≠ 0
        omega
      exact_mod_cast this
    have jv : (dec i).j N = (k : ℚ) := by
      unfold Data.j
      rw [div_eq_iff hD]
      have c := congrArg (fun z : ℤ => (z : ℚ)) hk
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast] at c
      have e1 : (((cdOf i).n : ℤ) : ℚ) = ((dec i).n : ℚ) := by
        show (((dN i : ℕ) : ℤ) : ℚ) = ((dN i : ℕ) : ℚ)
        push_cast; rfl
      have e2 : (((cdOf i).c' : ℤ) : ℚ) = ((dec i).c' : ℚ) := by
        show (((dC' i : ℕ) : ℤ) : ℚ) = ((dC' i : ℕ) : ℚ)
        push_cast; rfl
      rw [e1, e2] at c
      have e3 : (((cdOf i).rho : ℤ) : ℚ) = ((dec i).rho : ℚ) := rfl
      have e4 : (((cdOf i).rho' : ℤ) : ℚ) = ((dec i).rho' : ℚ) := rfl
      rw [e3, e4] at c
      rw [c, mul_comm]
      rfl
    rw [bv]
    unfold Data.Q
    rw [jv]
    have e5 : (((cdOf i).c : ℤ) : ℚ) = ((dec i).c : ℚ) := by
      show (((dC i : ℕ) : ℤ) : ℚ) = ((dC i : ℕ) : ℚ)
      push_cast; rfl
    have e3 : (((cdOf i).rho : ℤ) : ℚ) = ((dec i).rho : ℚ) := rfl
    push_cast [e5, e3]
    rfl

/-- A certified family has no cover for large `N` of its class. -/
theorem famCert_good {f : Fm} (h : FamCert f) :
    ∀ᶠ N : ℕ in atTop, InClass f N →
      ∀ W : Finset ℕ, (∀ w ∈ W, FamSpeed f N w) → ¬ Covers N W := by
  filter_upwards [eventually_ge_atTop 2520] with N hN cls W hW cov
  obtain ⟨hp, hh, hc⟩ := shape_code h.1
  have mask : J8.C.maskB (spOf f).big (Int.ofNat (N % 2520)) = true := by
    refine maskB_of _ _ (fun d hd => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show d ∈ f.codes.map cdOf from hd)
    exact (code_facts i N (hc i hi).1 (hc i hi).2 (cls i hi)).1
  obtain ⟨c, cr, cy, chk⟩ := h.2 (N % 2520) (Nat.zero_le _) (Nat.mod_lt _ (by norm_num)) mask
  have hy : c.y1 ≤ ((N / 2520 : ℕ) : ℤ) := by omega
  have eN : Int.ofNat c.r + 2520 * ((N / 2520 : ℕ) : ℤ) = (N : ℤ) := by
    change (c.r : ℤ) + 2520 * ((N / 2520 : ℕ) : ℤ) = (N : ℤ)
    omega
  have snd := checkCert_sound 2520 (spOf f) c chk _ hy
  simp only [eN] at snd
  obtain ⟨_, t, t1, t2, good⟩ := snd
  simp only [Int.cast_natCast] at t1 t2 good
  obtain ⟨w, hw, bad⟩ := cov t ⟨t1, t2⟩
  have mem : (w : ℤ) ∈ speedVals (spOf f) N := by
    unfold speedVals
    rcases hW w hw with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨i, hi, e⟩
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ?_))
      refine ⟨Int.ofNat a, mem_bitsL hp ha, ?_⟩
      have := bit_lt hp ha
      change (N : ℤ) - (a : ℤ) = (w : ℤ)
      omega
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ?_))
      refine ⟨Int.ofNat a, mem_bitsL hh ha, ?_⟩
      have := bit_lt hh ha
      change 2 * (N : ℤ) - (2 * (a : ℤ) + 1) = (w : ℤ)
      omega
    · refine List.mem_append_right _ (List.mem_map.2 ?_)
      refine ⟨cdOf i, List.mem_map_of_mem hi, ?_⟩
      have q := (code_facts i N (hc i hi).1 (hc i hi).2 (cls i hi)).2
      rw [← e] at q
      exact_mod_cast q.symm
  have g := good _ mem
  rw [Int.cast_natCast] at g
  exact absurd bad (not_lt.2 g)

/-- **Module 9, generic form.** -/
theorem certSA_of (h : AllCert SA) : CertSA := fun f hf => famCert_good (allCert_mem h f hf)

end J8
