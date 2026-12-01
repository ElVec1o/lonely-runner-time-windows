/- Negative control: MUST FAIL.  The first family of SA is removed. -/
import LRSpectrumFull.J8.Run.B06D
import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
namespace J8.Neg
theorem neg_sigma : checkCf SB (SA.drop 1) J8.Run.B06.cf = true := by
  decide +kernel
end J8.Neg
