/- Generated: all finite checks. -/
import LRSpectrumFull.J45.Fin00
import LRSpectrumFull.J45.Fin01
import LRSpectrumFull.J45.Fin02
import LRSpectrumFull.J45.Fin03
import LRSpectrumFull.J45.Fin04
import LRSpectrumFull.J45.Fin05
import LRSpectrumFull.J45.Fin06
import LRSpectrumFull.J45.Fin07
import LRSpectrumFull.J45.Fin08
import LRSpectrumFull.J45.Fin09
import LRSpectrumFull.J45.Fin10
import LRSpectrumFull.J45.Fin11
import LRSpectrumFull.J45.Fin12
import LRSpectrumFull.J45.Fin13
import LRSpectrumFull.J45.Fin14
import LRSpectrumFull.J45.Fin15
import LRSpectrumFull.J45.Fin16
import LRSpectrumFull.J45.Fin17
import LRSpectrumFull.J45.Fin18
import LRSpectrumFull.J45.Fin19
import LRSpectrumFull.J45.Fin20
import LRSpectrumFull.J45.Fin21
import LRSpectrumFull.J45.Fin22
import LRSpectrumFull.J45.Fin23
import LRSpectrumFull.J45.Fin24
import LRSpectrumFull.J45.Fin25
import LRSpectrumFull.J45.Fin26
import LRSpectrumFull.J45.Fin27
import LRSpectrumFull.J45.Fin28
import LRSpectrumFull.J45.Fin29
import LRSpectrumFull.J45.Fin30
import LRSpectrumFull.J45.Fin31
import LRSpectrumFull.J45.Fin32
import LRSpectrumFull.J45.Fin33
import LRSpectrumFull.J45.Fin34
import LRSpectrumFull.J45.Fin35
import LRSpectrumFull.J45.Fin36
import LRSpectrumFull.J45.Fin37

namespace LRSpectrumFull.J45

open LRSpectrumFull.J3

theorem fcheck4_all (m : ℕ) (h1 : 4 ≤ m) (h2 : m ≤ 28) :
    fcheck (m + 5) 4 (m + 1) [⟨1, m + 5, m + 4, m * (m + 5)⟩] = true := by
  interval_cases m
  · exact fc4_4_268
  · exact fc4_5_11
  · exact fc4_6_5
  · exact fc4_7_5
  · exact fc4_8_1
  · exact fc4_9_5
  · exact fc4_10_5
  · exact fc4_11_5
  · exact fc4_12_5
  · exact fc4_13_7
  · exact fc4_14_12
  · exact fc4_15_12
  · exact fc4_16_14
  · exact fc4_17_19
  · exact fc4_18_21
  · exact fc4_19_21
  · exact fc4_20_23
  · exact fc4_21_23
  · exact fc4_22_23
  · exact fc4_23_27
  · exact fc4_24_29
  · exact fc4_25_34
  · exact fc4_26_36
  · exact fc4_27_40
  · exact fc4_28_42

end LRSpectrumFull.J45
