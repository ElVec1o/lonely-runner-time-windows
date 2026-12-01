/- Assembly of the split checks into `FinOK 6 m` and into parts of `Residual m`. -/
import LRSpectrumFull.J6.Mix
import LRSpectrumFull.J6.Hand6A

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56

/-- The split check for `c` big speeds and `6 - c` simple speeds. -/
def Part (m c : ℕ) : Prop :=
  SemC (m + 7) c (m * (m + 5) / 6) (6 - c) (m + 1) (window 6 m)

theorem part_of_semC {m c N T k lo : ℕ} (hN : N = m + 7) (hT : T = m * (m + 5) / 6)
    (hk : k = 6 - c) (hlo : lo = m + 1) (h : SemC N c T k lo (window 6 m)) : Part m c := by
  subst hN hT hk hlo; exact h

theorem inW_of_memL {m : ℕ} {t : ℝ} (h : MemL (window 6 m) t) : InW m t := by
  obtain ⟨I, hI, ht⟩ := h
  rw [window, List.mem_singleton] at hI
  subst hI
  obtain ⟨t1, t2⟩ := ht
  simp only [Iv.lo, Iv.hi] at t1 t2
  constructor
  · have e : (((1 : ℕ)) : ℝ) / (((m + 6 + 1 : ℕ)) : ℝ) = 1 / ((m : ℝ) + 7) := by
      push_cast; ring
    rw [← e]; exact t1
  · have e : (((m + 6 : ℕ)) : ℝ) / (((m * (m + 6 + 1) : ℕ)) : ℝ)
        = ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by
      push_cast; ring
    rw [← e]; exact t2

theorem wit6_of_part {m : ℕ} (S C : List ℕ) (hlen : S.length + C.length = 6)
    (hS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5)) (hC : ∀ w ∈ C, m * (m + 5) < 6 * w)
    (P : Part m C.length) : Wit6 m (S ++ C) := by
  obtain ⟨t, ht, hg⟩ := P S C (by omega) rfl
    (fun s hs => ⟨(hS s hs).1, by have := (hS s hs).2; omega⟩)
    (fun w hw => by have := hC w hw; omega)
  exact ⟨t, inW_of_memL ht, hg⟩

theorem residual_of_parts {m : ℕ} (h1 : Part m 1) (h2 : Part m 2) (h3 : Part m 3) :
    Residual m := by
  intro S C hlen c1 c3 hS hC
  refine wit6_of_part S C hlen hS hC ?_
  have : C.length = 1 ∨ C.length = 2 ∨ C.length = 3 := by omega
  rcases this with h | h | h <;> rw [h] <;> assumption

/-- All six split checks give the finite statement (any `m ≥ 1`). -/
theorem finOK6_of_parts {m : ℕ} (hm : 0 < m) (h1 : Part m 1) (h2 : Part m 2)
    (h3 : Part m 3) (h4 : Part m 4) (h5 : Part m 5) (h6 : Part m 6) : FinOK 6 m := by
  intro ws hlen hge
  have key : Wit6 m ws := by
    set p : ℕ → Bool := fun s => decide (6 * s ≤ m * (m + 5)) with hp
    set S := ws.filter p with hS
    set C := ws.filter (fun s => !p s) with hC
    have perm : (S ++ C).Perm ws := List.filter_append_perm p ws
    have hl : S.length + C.length = 6 := by
      have := perm.length_eq
      rw [List.length_append] at this; omega
    have sS : ∀ s ∈ S, m + 1 ≤ s ∧ 6 * s ≤ m * (m + 5) := by
      intro s hs
      rw [hS, List.mem_filter] at hs
      exact ⟨hge s hs.1, of_decide_eq_true hs.2⟩
    have sC : ∀ s ∈ C, m * (m + 5) < 6 * s := by
      intro s hs
      rw [hC, List.mem_filter] at hs
      have h := hs.2
      simp only [hp, Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    refine Wit6.perm ?_ perm
    by_cases c0 : C.length = 0
    · have hCn : C = [] := List.length_eq_zero_iff.1 c0
      rw [hCn, List.append_nil]
      exact no_big6 hm S (by omega) (fun s hs =>
        ⟨by have := (sS s hs).1; omega, (sS s hs).2⟩)
    refine wit6_of_part S C hl sS sC ?_
    have : C.length = 1 ∨ C.length = 2 ∨ C.length = 3 ∨ C.length = 4 ∨ C.length = 5
        ∨ C.length = 6 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> assumption
  obtain ⟨t, hI, hg⟩ := key
  refine ⟨t, ⟨⟨1, m + 6 + 1, m + 6, m * (m + 6 + 1)⟩, by simp [window], ?_, ?_⟩, hg⟩
  · have e : (((1 : ℕ)) : ℝ) / (((m + 6 + 1 : ℕ)) : ℝ) = 1 / ((m : ℝ) + 7) := by
      push_cast; ring
    show (((1 : ℕ)) : ℝ) / (((m + 6 + 1 : ℕ)) : ℝ) ≤ t
    rw [e]; exact hI.1
  · have e : (((m + 6 : ℕ)) : ℝ) / (((m * (m + 6 + 1) : ℕ)) : ℝ)
        = ((m : ℝ) + 6) / ((m : ℝ) * ((m : ℝ) + 7)) := by
      push_cast; ring
    show t ≤ (((m + 6 : ℕ)) : ℝ) / (((m * (m + 6 + 1) : ℕ)) : ℝ)
    rw [e]; exact hI.2

end LRSpectrumFull.J6
