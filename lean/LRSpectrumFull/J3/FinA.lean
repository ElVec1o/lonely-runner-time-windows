/- J(3) finite check, m = 4 .. 8. -/
import LRSpectrumFull.J3.Checker

namespace LRSpectrumFull.J3

theorem checkM_4 : checkM 4 = true := by decide +kernel
theorem checkM_5 : checkM 5 = true := by decide +kernel
theorem checkM_6 : checkM 6 = true := by decide +kernel
theorem checkM_7 : checkM 7 = true := by decide +kernel
theorem checkM_8 : checkM 8 = true := by decide +kernel

end LRSpectrumFull.J3
