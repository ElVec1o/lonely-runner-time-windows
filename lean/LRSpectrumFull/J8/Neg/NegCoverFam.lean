/- NEGATIVE CONTROL for the coverage check: with the first family of the first chunk removed
the chunks do not concatenate to `SA`; the build MUST fail. -/
import LRSpectrumFull.J8.CertAll
set_option autoImplicit false
set_option maxRecDepth 100000
namespace J8.Neg
theorem bad_cover : SA = (J8.chunks.flatten).tail := by exact rfl
end J8.Neg
