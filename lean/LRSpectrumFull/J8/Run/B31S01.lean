import LRSpectrumFull.J8.Run.B31D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B31
theorem seg2 : topSeg 202 16 420 1 lib 1 cf.ex 106 114 = true := by decide +kernel
theorem seg3 : topSeg 202 16 420 1 lib 1 cf.ex 220 1000000 = true := by decide +kernel
end J8.Run.B31
