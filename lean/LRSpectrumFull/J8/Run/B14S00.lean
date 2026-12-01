import LRSpectrumFull.J8.Run.B14D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B14
theorem seg0 : topSeg 166 8 420 1 lib 1 cf.ex 0 61 = true := by decide +kernel
theorem seg1 : topSeg 166 8 420 1 lib 1 cf.ex 61 184 = true := by decide +kernel
theorem seg2 : topSeg 166 8 420 1 lib 1 cf.ex 245 1000000 = true := by decide +kernel
end J8.Run.B14
