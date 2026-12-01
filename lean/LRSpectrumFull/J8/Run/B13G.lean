import LRSpectrumFull.J8.Run.B13D
import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B13
theorem gen0 : genEq 165 8 60 ts0 lit0 = true := by decide +kernel
theorem gen1 : genEq 165 8 60 ts1 lit1 = true := by decide +kernel
theorem gen2 : genEq 165 8 60 ts2 lit2 = true := by decide +kernel
theorem cfg : cfgOk cf.p cf.den cf.L cf.tris = true := by decide +kernel
theorem chk : checkCf SB SA cf = true := by decide +kernel
theorem len : lib.length ≤ 1000000 := by decide +kernel
end J8.Run.B13
