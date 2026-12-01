import LRSpectrumFull.J8.Run.B10D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B10
theorem seg0 : topSeg 150 32 420 1 lib 1 cf.ex 0 53 = true := by decide +kernel
theorem seg1 : topSeg 150 32 420 1 lib 1 cf.ex 53 39 = true := by decide +kernel
end J8.Run.B10
