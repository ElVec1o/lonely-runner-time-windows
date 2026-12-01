import LRSpectrumFull.J8.Run.B12D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B12
theorem seg0 : topSeg 162 12 420 1 lib 1 cf.ex 0 45 = true := by decide +kernel
theorem seg1 : topSeg 162 12 420 1 lib 1 cf.ex 45 33 = true := by decide +kernel
end J8.Run.B12
