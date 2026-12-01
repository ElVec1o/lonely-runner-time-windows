import LRSpectrumFull.J8.Run.B07D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B07
theorem seg2 : topSeg 138 48 420 1 lib 1 cf.ex 93 48 = true := by decide +kernel
theorem seg3 : topSeg 138 48 420 1 lib 1 cf.ex 141 109 = true := by decide +kernel
end J8.Run.B07
