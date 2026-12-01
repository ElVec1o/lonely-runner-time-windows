/- NEGATIVE CONTROLS for module 10: one floor changed by 1 (time t0); and the two floor lists
of the two ends of `J` made inconsistent.  Both MUST fail. -/
import LRSpectrumFull.J8.Seven
set_option autoImplicit false
namespace J8.Neg
open J8 J8.C J8.Seven
theorem bad_t0 : checkCert 12 U1
    ⟨1, 10, [1], nm 1 0, piv0 ++ [[-1, 2], [-1, 2], [-3, 3]]⟩ = true := by decide +kernel
theorem bad_J : checkCert 12 U2
    ⟨3, 10, g22n, g22d, piv1 ++ [[0, 3], [0, 2]]⟩ = true := by decide +kernel
end J8.Neg
