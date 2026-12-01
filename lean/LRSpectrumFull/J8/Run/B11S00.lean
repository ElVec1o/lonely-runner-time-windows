import LRSpectrumFull.J8.Run.B11D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B11
theorem seg0 : topSeg 154 32 420 1 lib 1 cf.ex 0 80 = true := by decide +kernel
theorem seg1 : topSeg 154 32 420 1 lib 1 cf.ex 80 130 = true := by decide +kernel
theorem seg2 : topSeg 154 32 420 1 lib 1 cf.ex 210 1000000 = true := by decide +kernel
end J8.Run.B11
