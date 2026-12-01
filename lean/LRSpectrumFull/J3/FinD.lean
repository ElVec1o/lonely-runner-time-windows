/- J(3) finite check, m = 22 .. 25. -/
import LRSpectrumFull.J3.Checker

namespace LRSpectrumFull.J3

theorem checkM_22 : checkM 22 = true := by decide +kernel
theorem checkM_23 : checkM 23 = true := by decide +kernel
theorem checkM_24 : checkM 24 = true := by decide +kernel
theorem checkM_25 : checkM 25 = true := by decide +kernel

end LRSpectrumFull.J3
