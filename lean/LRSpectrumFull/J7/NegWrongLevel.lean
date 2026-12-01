/- NEGATIVE CONTROL: this module MUST FAIL to build.  Level N = 15 instead of 16 at m = 8
(window `[1/15, 14/120]`); the Rust mirror (shift 1) rejects it after 17403 piece operations. -/
import LRSpectrumFull.J7.Kernel

set_option maxRecDepth 100000

namespace LRSpectrumFull.J7

theorem neg_wrong_level : subK 15 9 [] [⟨1, 15, 14, 120⟩] 7 9 = true := by decide +kernel

end LRSpectrumFull.J7
