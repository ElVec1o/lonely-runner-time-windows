/- J(6) from the finite checks (`m ≤ 60`: full checker for `m ≤ 19`, split checker beyond;
two big speeds up to `m = 140`), the hand cases of one and three big speeds, conditional on
the case of two big speeds for `m ≥ 141`, which is NOT proved here. -/
import LRSpectrumFull.J6.Assembly6
import LRSpectrumFull.J6.FinLow6
import LRSpectrumFull.J6.FinSplit6

namespace LRSpectrumFull.J6

open LRSpectrumFull LRSpectrumFull.J3 LRSpectrumFull.J56

theorem finOK6_le60 (m : ℕ) (h1 : 6 ≤ m) (h2 : m ≤ 60) : FinOK 6 m := by
  by_cases a : m ≤ 19
  · exact finOK6_low m h1 a
  by_cases b : m ≤ 41
  · have c : 20 ≤ m := by omega
    exact finOK6_of_parts (by omega) (part1_20_41 m c b) (part2_20_41 m c b)
      (part3_20_41 m c b) (part4_20_41 m c b) (part5_20_41 m c b) (part6_20_41 m c b)
  · have c : 42 ≤ m := by omega
    exact finOK6_of_residual c (residual_of_parts (part1_42_60 m c h2) (part2_42_60 m c h2)
      (part3_42_60 m c h2))

theorem J6_le_60 (m : ℕ) (h1 : 6 ≤ m) (h2 : m ≤ 60) (w : Fin 6 → ℕ) (hw : ∀ i, 0 < w i) :
    LRSpectrumFull.J9.JAt 6 m w :=
  jat_of_finOK (by omega) (finOK6_le60 m h1 h2) w hw

/-- **J(6), conditional** on the case of two big speeds for `m ≥ 141`. -/
theorem J6_of_twoBig (res : ∀ m, 141 ≤ m → TwoBig m) : LRSpectrumFull.J9.JStatement 6 :=
  J6_of_checks finOK6_le60 part2_61_140 part3_61_65 res

end LRSpectrumFull.J6
