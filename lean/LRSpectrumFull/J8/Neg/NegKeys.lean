/- Negative control: MUST FAIL.  The configuration (P = {1,3,5,7}, H = empty) is removed. -/
import LRSpectrumFull.J8.Run.Keys
set_option autoImplicit false
set_option maxRecDepth 100000
namespace J8.Neg
theorem neg_keys : keysM (tabKeys.erase (256 * 170 + 0)) 160 16 = true := by
  decide +kernel
end J8.Neg
