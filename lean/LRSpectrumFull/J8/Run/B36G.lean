import LRSpectrumFull.J8.Run.B36D
import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B36
theorem gen0 : genEq 234 0 180180 ts0 lit0 = true := by decide +kernel
theorem gen1 : genEq 234 0 180180 ts1 lit1 = true := by decide +kernel
theorem gen2 : genEq 234 0 180180 ts2 lit2 = true := by decide +kernel
theorem gen3 : genEq 234 0 180180 ts3 lit3 = true := by decide +kernel
theorem gen4 : genEq 234 0 180180 ts4 lit4 = true := by decide +kernel
theorem gen5 : genEq 234 0 180180 ts5 lit5 = true := by decide +kernel
theorem cfg : cfgOk cf.p cf.den cf.L cf.tris = true := by decide +kernel
theorem chk : checkCf SB SA cf = true := by decide +kernel
theorem len : lib.length ≤ 1000000 := by decide +kernel
end J8.Run.B36
