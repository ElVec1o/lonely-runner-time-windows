import LRSpectrumFull.J8.Run.TabKeys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8
theorem keys_of_chunkM (keys : List ℕ) (a k : ℕ) (h : keysM keys a k = true) (p j : ℕ)
    (h1 : a ≤ p) (h2 : p < a + k) (hj : j < 128) (hs : segB p (2 * j) = true)
    (hp : popc p + popc (2 * j) ≤ 7) : 256 * p + 2 * j ∈ keys := by
  unfold keysM at h
  have h3 := (allB_iff _ _).1 h (p - a) (by omega)
  have h4 := (allB_iff _ _).1 h3 j hj
  have e : a + (p - a) = p := by omega
  have hp' : Nat.ble (popc p + popc (2 * j)) 7 = true := by rw [Nat.ble_eq]; exact hp
  rw [e, hs, Bool.true_and, if_pos hp'] at h4
  have : subsetN [256 * p + 2 * j] keys = true := by
    show ite' (memN (256 * p + 2 * j) keys) true false = true
    rw [h4]; rfl
  exact subsetN_mem _ _ this _ (List.mem_singleton.2 rfl)

theorem tableOk : TableOk SB SA tab := by
  refine ⟨tab_runs, tab_checks, fun p hp j hj hs hpc => ?_⟩
  have key : ∀ i < 32, keysM tabKeys (16 * i) 16 = true := by
    intro i hi
    interval_cases i
    · exact keys0
    · exact keys1
    · exact keys2
    · exact keys3
    · exact keys4
    · exact keys5
    · exact keys6
    · exact keys7
    · exact keys8
    · exact keys9
    · exact keys10
    · exact keys11
    · exact keys12
    · exact keys13
    · exact keys14
    · exact keys15
    · exact keys16
    · exact keys17
    · exact keys18
    · exact keys19
    · exact keys20
    · exact keys21
    · exact keys22
    · exact keys23
    · exact keys24
    · exact keys25
    · exact keys26
    · exact keys27
    · exact keys28
    · exact keys29
    · exact keys30
    · exact keys31
  rw [tab_keys]
  exact keys_of_chunkM _ (16 * (p / 16)) 16 (key (p / 16) (by omega)) p j (by omega) (by omega) hj hs hpc

theorem SB_nodup : ∀ f ∈ SB, f.codes.Nodup := by
  have : SB.all (fun f => nodupB f.codes) = true := by decide +kernel
  exact fun f hf => nodupB_sound _ (List.all_eq_true.1 this f hf)
theorem SA_nodup : ∀ f ∈ SA, f.codes.Nodup := by
  have : SA.all (fun f => nodupB f.codes) = true := by decide +kernel
  exact fun f hf => nodupB_sound _ (List.all_eq_true.1 this f hf)
theorem SB_length : SB.length = 3 := by decide +kernel
theorem SA_length : SA.length = 455 := by decide +kernel

/-- **Module 8.**  Every range-minimal weak cover of a configuration with nonempty type set, the
mask condition and size at most `8` has size `7` or `8`; if its size is `7` it is one of the
families `SB`, and if its size is `8` and every hole has a centre it is one of the families `SA`. -/
theorem J8_lists {P H : Finset ℕ} (cf : Config P H) (T : Finset Data) (hne : T.Nonempty)
    (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T) (hmc : MaskCond T)
    (hrm : RangeMin P H T) (hsize : P.card + H.card + T.card ≤ 8) :
    7 ≤ P.card + H.card + T.card ∧
    (P.card + H.card + T.card = 7 → InFam SB P H T) ∧
    (P.card + H.card + T.card = 8 → HasCentres P T → InFam SA P H T) :=
  lists_min tableOk SB_nodup SA_nodup cf T hne hadm hwc hmc hrm hsize

/-- No weak cover (range-minimal or not) with the mask condition and nonempty type set has size
at most `6`. -/
theorem J8_no_six {P H : Finset ℕ} (cf : Config P H) (T : Finset Data) (hne : T.Nonempty)
    (hadm : ∀ d ∈ T, Admissible P H d) (hwc : WeakCover P H T) (hmc : MaskCond T)
    (hsize : P.card + H.card + T.card ≤ 6) : False :=
  no_six tableOk SB_nodup SA_nodup cf T hne hadm hwc hmc hsize

#print axioms J8_lists
#print axioms J8_no_six
#print axioms empty_types
#print axioms exists_rangeMin
end J8
