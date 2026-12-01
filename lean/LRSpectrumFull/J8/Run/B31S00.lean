import LRSpectrumFull.J8.Run.B31D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B31
theorem seg0 : topSeg 202 16 420 1 lib 1 cf.ex 0 52 = true := by decide +kernel
theorem seg1 : topSeg 202 16 420 1 lib 1 cf.ex 52 54 = true := by decide +kernel
end J8.Run.B31
