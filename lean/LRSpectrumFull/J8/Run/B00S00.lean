import LRSpectrumFull.J8.Run.B00D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B00
theorem seg0 : topSeg 42 192 420 1 lib 1 cf.ex 0 31 = true := by decide +kernel
theorem seg1 : topSeg 42 192 420 1 lib 1 cf.ex 31 36 = true := by decide +kernel
end J8.Run.B00
