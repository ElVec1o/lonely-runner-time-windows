import LRSpectrumFull.J8.Run.B02D
import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B02
theorem gen0 : genEq 82 132 420 ts0 lit0 = true := by decide +kernel
theorem gen1 : genEq 82 132 420 ts1 lit1 = true := by decide +kernel
theorem gen2 : genEq 82 132 420 ts2 lit2 = true := by decide +kernel
theorem gen3 : genEq 82 132 420 ts3 lit3 = true := by decide +kernel
theorem cfg : cfgOk cf.p cf.den cf.L cf.tris = true := by decide +kernel
theorem chk : checkCf SB SA cf = true := by decide +kernel
theorem len : lib.length ≤ 1000000 := by decide +kernel
end J8.Run.B02
