import LRSpectrumFull.J8.Run.B43D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B43
theorem seg0 : topSeg 362 0 60 1 lib 1 cf.ex 0 60 = true := by decide +kernel
theorem seg1 : topSeg 362 0 60 1 lib 1 cf.ex 60 38 = true := by decide +kernel
theorem seg2 : topSeg 362 0 60 1 lib 1 cf.ex 98 1000000 = true := by decide +kernel
end J8.Run.B43
