import LRSpectrumFull.J8.Run.B04D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B04
theorem seg0 : topSeg 86 128 420 1 lib 1 cf.ex 0 56 = true := by decide +kernel
theorem seg1 : topSeg 86 128 420 1 lib 1 cf.ex 56 53 = true := by decide +kernel
end J8.Run.B04
