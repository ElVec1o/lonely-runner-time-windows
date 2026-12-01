import LRSpectrumFull.J8.Run.B13D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B13
theorem seg2 : topSeg 165 8 60 1 lib 1 cf.ex 59 39 = true := by decide +kernel
theorem seg3 : topSeg 165 8 60 1 lib 1 cf.ex 98 138 = true := by decide +kernel
theorem seg4 : topSeg 165 8 60 1 lib 1 cf.ex 236 1000000 = true := by decide +kernel
end J8.Run.B13
