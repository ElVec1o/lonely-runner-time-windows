/- Negative control: MUST FAIL.  One expected cover of a configuration is removed. -/
import LRSpectrumFull.J8.Run.K053
set_option autoImplicit false
set_option maxRecDepth 100000
namespace J8.Neg
open J8.Run.K053 in
theorem neg_cover : searchCfg c11.p c11.h c11.L c11.den c11.tris c11.r (c11.ex.drop 1) = true := by
  decide +kernel
end J8.Neg
