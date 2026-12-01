import LRSpectrumFull.J8.Run.B00D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B00
theorem seg6 : topSeg 42 192 420 1 lib 1 cf.ex 256 398 = true := by decide +kernel
theorem seg7 : topSeg 42 192 420 1 lib 1 cf.ex 654 1000000 = true := by decide +kernel
end J8.Run.B00
