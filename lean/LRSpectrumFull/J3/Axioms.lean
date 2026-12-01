/- Axiom audit and non-vacuity instances for J(3). -/
import LRSpectrumFull.J3.Main

namespace LRSpectrumFull.J3

/-- The vector is the intended one: `(1,2,3,4,6,10)` for `m = 3`, `a,b,c = 4,6,10`. -/
example : List.ofFn (speeds 3 4 6 10) = [1, 2, 3, 4, 6, 10] := by decide

/-- Instance in the finite range. -/
example : (1 : ℝ) / 7 ≤ ML (speeds 3 4 6 10) := by
  have := ML_speeds (m := 3) (a := 4) (b := 6) (c := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- Instance in the hand range. -/
example : (1 : ℝ) / 104 ≤ ML (speeds 100 101 102 100000) := by
  have := ML_speeds (m := 100) (a := 101) (b := 102) (c := 100000) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- The hypotheses of the three hand cases are satisfiable. -/
example : Wit 30 31 32 100000 := caseOne (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)
example : Wit 26 27 243 1000 := caseTwo (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)
example : Wit 10 41 42 43 := caseThree (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

/-- Negative control: the checker is not constantly true. With level `1/N` raised to
`N = m+3` on the same shape of interval it rejects `m = 5` (known failing triple `{6,8,14}`
at level `1/8`). -/
example : check 8 3 6 [⟨1, 8, 7, 40⟩] = false := by decide +kernel

#print axioms J3
#print axioms ML_ge
#print axioms ML_speeds
#print axioms ML_ge_of_J3
#print axioms lemma1
#print axioms lemma2
#print axioms lemma3
#print axioms lemma4
#print axioms lemma5
#print axioms lemma6
#print axioms lemma7
#print axioms lemma8
#print axioms caseOne
#print axioms caseTwo
#print axioms caseThree
#print axioms check_sound
#print axioms checkM_all

end LRSpectrumFull.J3
