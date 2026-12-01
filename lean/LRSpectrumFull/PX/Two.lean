/- Corollary `cor:two` (two thresholds). -/
import LRSpectrumFull.J12.Main
import LRSpectrumFull.J56.Main5
import LRSpectrumFull.AllM.Main

namespace LRSpectrumFull.PX

open LRSpectrumFull.J9

/-- The window statement `J(k,m)`: all positive speeds `w_1..w_k` have a good time. -/
def Holds (k m : ℕ) : Prop := ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w

def EvHolds (k : ℕ) : Prop := ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Holds k m

def EvFails (k : ℕ) : Prop := ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ¬ Holds k m

theorem evHolds_down_one {k : ℕ} (h : EvHolds (k + 1)) : EvHolds k := by
  obtain ⟨M, h⟩ := h
  refine ⟨max (M + 1) (k + 2), fun m hm w hw => ?_⟩
  have h1 : M + 1 ≤ m := le_trans (le_max_left _ _) hm
  have h2 : k + 2 ≤ m := le_trans (le_max_right _ _) hm
  exact J12.JAt_step h2 (fun w' hw' => h (m - 1) (by omega) w' hw') w hw

theorem evFails_up_one {k : ℕ} (h : EvFails k) : EvFails (k + 1) := by
  obtain ⟨M, h⟩ := h
  refine ⟨max M (k + 2), fun m hm H => ?_⟩
  have h1 : M ≤ m := le_trans (le_max_left _ _) hm
  have h2 : k + 2 ≤ m := le_trans (le_max_right _ _) hm
  refine h (m + 1) (by omega) (fun w hw => ?_)
  refine J12.JAt_step (k := k) (m := m + 1) (by omega) ?_ w hw
  rw [Nat.add_sub_cancel]
  exact H

theorem evHolds_down {a b : ℕ} (hab : a ≤ b) (h : EvHolds b) : EvHolds a := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (evHolds_down_one h)

theorem evFails_up {a b : ℕ} (hab : a ≤ b) (h : EvFails a) : EvFails b := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact evFails_up_one ih

theorem not_both {k : ℕ} (h : EvHolds k) (g : EvFails k) : False := by
  obtain ⟨M, h⟩ := h
  obtain ⟨M', g⟩ := g
  exact g (max M M') (le_max_right _ _) (h _ (le_max_left _ _))

theorem evHolds_five : EvHolds 5 := ⟨5, fun m hm w hw => J56.J5 m hm w hw⟩

theorem not_evHolds_nine : ¬ EvHolds 9 := by
  rintro ⟨M, h⟩
  obtain ⟨m, hm, _, w, _, hgt, hw⟩ := J_fails_infinitely_often 9 le_rfl M
  exact hw (h m hm w (fun i => lt_of_le_of_lt (Nat.zero_le _) (hgt i)))

theorem evFails_35 : EvFails 35 := by
  refine ⟨695, fun m hm H => ?_⟩
  obtain ⟨w, _, hgt, hw⟩ := AllM.J35_fails m hm
  exact hw (H w (fun i => lt_of_le_of_lt (Nat.zero_le _) (hgt i)))

theorem two_thresholds_aux :
    ∃ Kp Km : ℕ, 5 ≤ Kp ∧ Kp ≤ 8 ∧ Kp < Km ∧ Km ≤ 35 ∧
      (∀ k : ℕ, 1 ≤ k → (EvHolds k ↔ k ≤ Kp)) ∧
      (∀ k : ℕ, 1 ≤ k → (EvFails k ↔ Km ≤ k)) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ EvFails k := ⟨35, by norm_num, evFails_35⟩
  set Kp := Nat.findGreatest EvHolds 8 with hKp
  set Km := Nat.find hex with hKm
  have p5 : 5 ≤ Kp := Nat.le_findGreatest (by norm_num) evHolds_five
  have p8 : Kp ≤ 8 := Nat.findGreatest_le 8
  have pS : EvHolds Kp := Nat.findGreatest_spec (m := 5) (by norm_num) evHolds_five
  have mS : 1 ≤ Km ∧ EvFails Km := Nat.find_spec hex
  have m35 : Km ≤ 35 := Nat.find_min' hex ⟨by norm_num, evFails_35⟩
  have lt : Kp < Km := by
    by_contra c
    exact not_both (evHolds_down (not_lt.1 c) pS) mS.2
  refine ⟨Kp, Km, p5, p8, lt, m35, fun k _ => ⟨fun h => ?_, fun h => evHolds_down h pS⟩,
    fun k hk => ⟨fun h => Nat.find_min' hex ⟨hk, h⟩, fun h => evFails_up h mS.2⟩⟩
  have k8 : k ≤ 8 := by
    by_contra c
    exact not_evHolds_nine (evHolds_down (by omega : 9 ≤ k) h)
  exact Nat.le_findGreatest k8 h

/-- **Corollary (Two thresholds)**, written out. -/
theorem two_thresholds :
    ∃ Kp Km : ℕ, 5 ≤ Kp ∧ Kp ≤ 8 ∧ Kp < Km ∧ Km ≤ 35 ∧
      (∀ k : ℕ, 1 ≤ k →
        ((∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w) ↔ k ≤ Kp)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ((∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ¬ ∀ w : Fin k → ℕ, (∀ i, 0 < w i) → JAt k m w) ↔ Km ≤ k)) :=
  two_thresholds_aux

end LRSpectrumFull.PX
