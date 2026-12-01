import LRSpectrumFull.J8.Run.B32D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B32
theorem seg2 : topSeg 210 4 420 1 lib 1 cf.ex 81 31 = true := by decide +kernel
theorem seg3 : topSeg 210 4 420 1 lib 1 cf.ex 112 1000000 = true := by decide +kernel
end J8.Run.B32
