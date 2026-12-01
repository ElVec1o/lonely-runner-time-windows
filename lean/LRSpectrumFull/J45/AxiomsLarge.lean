/- Axiom audit for the unconditional J(4). Expected: [propext, Classical.choice, Quot.sound]
or a subset. The two `example`/theorem blocks restate the result with every definition of
this development unfolded, except `nearestIntDist` and `ML`. -/
import LRSpectrumFull.J45.Large
import LRSpectrumFull.J9.AllK

namespace LRSpectrumFull.J45

/-- J(4) written out. -/
theorem J4_written_out : ∀ m : ℕ, 4 ≤ m → ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ∃ t : ℝ, 1 / ((m : ℝ) + 5) ≤ t ∧ t ≤ ((m : ℝ) + 4) / ((m : ℝ) * ((m : ℝ) + 5)) ∧
      1 / ((m : ℝ) + 5) ≤ nearestIntDist ((a : ℝ) * t) ∧
      1 / ((m : ℝ) + 5) ≤ nearestIntDist ((b : ℝ) * t) ∧
      1 / ((m : ℝ) + 5) ≤ nearestIntDist ((c : ℝ) * t) ∧
      1 / ((m : ℝ) + 5) ≤ nearestIntDist ((d : ℝ) * t) := J4

/-- The same in the form used by the `J9` development. -/
theorem JStatement_four : LRSpectrumFull.J9.JStatement 4 :=
  LRSpectrumFull.J9.JStatement_four_iff.2 J4

end LRSpectrumFull.J45

open LRSpectrumFull.J45

#print LRSpectrumFull.nearestIntDist
#print axioms J4
#print axioms J4_large
#print axioms J4_written_out
#print axioms JStatement_four
#print axioms ML_speeds4
#print axioms ML4_ge
#print axioms J4_instance_large
#print axioms J4_small
#print axioms wit4_large
#print axioms two_big_tiling
#print axioms two_big_wide
#print axioms one_big
#print axioms witness
#print axioms skel3
#print axioms skel4
#print axioms skel_side
