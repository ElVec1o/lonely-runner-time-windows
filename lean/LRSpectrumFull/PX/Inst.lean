/- The instance `J(35,233)` and the remarks on the conjecture for the nine-speed sets. -/
import LRSpectrumFull.J9.AllK
import LRSpectrumFull.ThmKLog.Basic

namespace LRSpectrumFull.PX

open LRSpectrumFull.J9 LRSpectrumFull.J3

/-! ### `J(35,233)` -/

theorem covers259 : Covers 269 259 W9set := by
  intro t h1 h2
  have e : (((269 : ℕ) : ℝ) - 1) / (((259 : ℕ) : ℝ) * ((269 : ℕ) : ℝ)) = 268 / (259 * 269) := by
    norm_num
  rw [e] at h2
  obtain ⟨i, hi⟩ := cover259 (t := t) (by simpa using h1) h2
  exact ⟨W9 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simpa using hi⟩

theorem cover269_pad : ∀ j : ℕ, j ≤ 26 →
    (W9set ∪ Finset.Ioc (259 - j) 259).card = 9 + j ∧
    (∀ w ∈ W9set ∪ Finset.Ioc (259 - j) 259, 259 - j < w) ∧
    Covers 269 (259 - j) (W9set ∪ Finset.Ioc (259 - j) 259) := by
  intro j
  induction j with
  | zero =>
    intro _
    have e : W9set ∪ Finset.Ioc (259 - 0) 259 = W9set := by simp
    rw [e]
    refine ⟨?_, ?_, covers259⟩
    · exact W9set_card
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hw
      exact W9_gt i
  | succ j ih =>
    intro hj
    obtain ⟨hc, hg, hcov⟩ := ih (by omega)
    have eN : (259 - j) + (9 + j) + 1 = 269 := by omega
    have p := cover_pad (m := 259 - j) (k := 9 + j) (by omega) hc hg (by rw [eN]; exact hcov)
    have eN' : (259 - j - 1) + (9 + j + 1) + 1 = 269 := by omega
    have em : 259 - (j + 1) = 259 - j - 1 := by omega
    have eS : W9set ∪ Finset.Ioc (259 - (j + 1)) 259
        = insert (259 - j) (W9set ∪ Finset.Ioc (259 - j) 259) := by
      generalize W9set = S
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ioc]
      have key : (259 - (j + 1) < x ∧ x ≤ 259) ↔ x = 259 - j ∨ (259 - j < x ∧ x ≤ 259) := by
        omega
      rw [key]; exact or_left_comm
    rw [eN'] at p
    rw [eS, em]
    exact ⟨p.1, p.2.1, p.2.2⟩

/-- The 35 speeds `W9 ∪ {234,…,259}` cover the window of `(269, 233)`. -/
theorem cover35_233 :
    (W9set ∪ Finset.Ioc 233 259).card = 35 ∧ (∀ w ∈ W9set ∪ Finset.Ioc 233 259, 233 < w) ∧
      Covers 269 233 (W9set ∪ Finset.Ioc 233 259) :=
  cover269_pad 26 le_rfl

/-- **`J(35,233)` is false**, with 35 distinct speeds above 233. -/
theorem J35_fails_233 :
    ∃ w : Fin 35 → ℕ, Function.Injective w ∧ (∀ i, 233 < w i) ∧ ¬ JAt 35 233 w :=
  tuple_of_cover cover35_233.1 cover35_233.2.1 cover35_233.2.2

/-! ### `φ(q) ≥ 80` for `q ≥ 271` -/

/-- Units modulo `q` among the residues below `min q 480`. -/
def cnt9 (q : ℕ) : ℕ := (List.range (min q 480)).countP (fun a => Nat.gcd q a == 1)

theorem cnt9_le_totient (q : ℕ) : cnt9 q ≤ q.totient := by
  rw [Nat.totient_eq_card_coprime, cnt9, List.countP_eq_length_filter]
  have hnd : ((List.range (min q 480)).filter (fun a => Nat.gcd q a == 1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card (fun a ha => ?_)
  rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨lt_of_lt_of_le ha.1 (min_le_left _ _), by simpa [Nat.Coprime] using ha.2⟩

def chk9 (lo len : ℕ) : Bool := (List.range' lo len).all (fun q => decide (80 ≤ cnt9 q))

theorem of_chk9 {lo len q : ℕ} (h : chk9 lo len = true) (h1 : lo ≤ q) (h2 : q < lo + len) :
    80 ≤ q.totient := by
  have := List.all_eq_true.1 h q (List.mem_range'_1.2 ⟨h1, h2⟩)
  exact le_trans (of_decide_eq_true this) (cnt9_le_totient q)

theorem chk9a : chk9 271 100 = true := by decide +kernel
theorem chk9b : chk9 371 100 = true := by decide +kernel
theorem chk9c : chk9 471 100 = true := by decide +kernel
theorem chk9d : chk9 571 100 = true := by decide +kernel
theorem chk9e : chk9 671 100 = true := by decide +kernel
theorem chk9f : chk9 771 100 = true := by decide +kernel
theorem chk9g : chk9 871 100 = true := by decide +kernel
theorem chk9h : chk9 971 100 = true := by decide +kernel
theorem chk9i : chk9 1071 50 = true := by decide +kernel

theorem phi80 {q : ℕ} (h : 271 ≤ q) : 80 ≤ q.totient := by
  by_cases h1 : q < 371
  · exact of_chk9 chk9a (by omega) (by omega)
  by_cases h2 : q < 471
  · exact of_chk9 chk9b (by omega) (by omega)
  by_cases h3 : q < 571
  · exact of_chk9 chk9c (by omega) (by omega)
  by_cases h4 : q < 671
  · exact of_chk9 chk9d (by omega) (by omega)
  by_cases h5 : q < 771
  · exact of_chk9 chk9e (by omega) (by omega)
  by_cases h6 : q < 871
  · exact of_chk9 chk9f (by omega) (by omega)
  by_cases h7 : q < 971
  · exact of_chk9 chk9g (by omega) (by omega)
  by_cases h8 : q < 1071
  · exact of_chk9 chk9h (by omega) (by omega)
  by_cases h9 : q < 1121
  · exact of_chk9 chk9i (by omega) (by omega)
  by_contra c
  have c' : q.totient ≤ 79 := by omega
  have a := ThmK.le_two_mul_totient_sq q
  have a2 : q.totient ^ 2 ≤ 79 ^ 2 := Nat.pow_le_pow_left c' 2
  have q1 : q < 2 ^ 14 := by omega
  have w := ThmKLog.two_pow_omega_le (n := q) (by omega)
  have w13 : q.primeFactors.card < 14 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt w q1)
  have b := ThmKLog.le_totient_mul_omega q
  have : q.totient * (q.primeFactors.card + 1) ≤ 79 * 14 := Nat.mul_le_mul c' (by omega)
  omega

/-! ### The conjecture for the nine-speed sets -/

/-- For `m ≥ 270` the conjecture holds for `[m] ∪ W`, `|W| ≤ 9`. -/
theorem lrc_nine_from_270 (m : ℕ) (hm : 270 ≤ m) (W : Finset ℕ) (hW : W.card ≤ 9)
    (hpos : ∀ w ∈ W, 0 < w) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 m ∪ W,
      1 / (((Finset.Icc 1 m ∪ W).card : ℝ) + 1) ≤ nearestIntDist (x * t) :=
  ThmK.lrc_union2 (k := 9) (by omega) (fun q h _ => by
    have := phi80 (q := q) (by omega); omega) W hW hpos

/-- The nine-speed sets with `s ≥ 1`. -/
theorem lrc_Wfam_pos (s : ℕ) (hs : 1 ≤ s) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 (315 * s + 54) ∪ Wfam s,
      1 / (((Finset.Icc 1 (315 * s + 54) ∪ Wfam s).card : ℝ) + 1)
        ≤ nearestIntDist (x * t) :=
  lrc_nine_from_270 _ (by omega) (Wfam s) (Wfam_card s).le
    (fun w hw => lt_of_le_of_lt (Nat.zero_le _) (Wfam_gt s w hw))

theorem s0_card : (Finset.Icc 1 54 ∪ W54).card = 63 := by decide +kernel

theorem s0_residues : ∀ x ∈ Finset.Icc 1 54 ∪ W54,
    117 ≤ 64 * (17 * x % 117) ∧ 64 * (17 * x % 117) ≤ 63 * 117 := by decide +kernel

/-- `s = 0`: the time `17/117` is good for all of `[54] ∪ W`, at level `1/64`. -/
theorem lrc_Wfam_zero_time : ∀ x ∈ Finset.Icc 1 54 ∪ Wfam 0,
    1 / (((Finset.Icc 1 54 ∪ Wfam 0).card : ℝ) + 1)
      ≤ nearestIntDist ((x : ℝ) * (17 / 117)) := by
  intro x hx
  rw [← W54_eq] at hx ⊢
  have e : (((Finset.Icc 1 54 ∪ W54).card : ℝ) + 1) = ((64 : ℕ) : ℝ) := by
    rw [s0_card]; norm_num
  rw [e]
  obtain ⟨h1, h2⟩ := s0_residues x hx
  have dm := Nat.div_add_mod (17 * x) 117
  generalize 17 * x / 117 = z at dm
  generalize 17 * x % 117 = r at dm h1 h2
  have dmr : (117 : ℝ) * z + r = 17 * x := by exact_mod_cast dm
  have h1r : (117 : ℝ) ≤ 64 * r := by exact_mod_cast h1
  have h2r : (64 : ℝ) * r ≤ 63 * 117 := by exact_mod_cast h2
  have ex : (x : ℝ) * (17 / 117) = z + r / 117 := by
    field_simp; linarith
  apply le_nid_of_good (by norm_num : 0 < 64)
  refine ⟨(z : ℤ), ?_, ?_⟩
  · rw [ex, Int.cast_natCast]; push_cast; linarith
  · rw [ex, Int.cast_natCast]; push_cast; linarith

/-- All the nine-speed sets, every `s ≥ 0`. -/
theorem lrc_Wfam_all (s : ℕ) :
    ∃ t : ℝ, ∀ x ∈ Finset.Icc 1 (315 * s + 54) ∪ Wfam s,
      1 / (((Finset.Icc 1 (315 * s + 54) ∪ Wfam s).card : ℝ) + 1)
        ≤ nearestIntDist (x * t) := by
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h
    exact ⟨17 / 117, lrc_Wfam_zero_time⟩
  · exact lrc_Wfam_pos s h

end LRSpectrumFull.PX
