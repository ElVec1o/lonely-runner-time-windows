import LRSpectrumFull.J8.Run.B39D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B39
theorem seg2 : topSeg 338 4 60 1 lib 1 cf.ex 79 73 = true := by decide +kernel
theorem seg3 : topSeg 338 4 60 1 lib 1 cf.ex 152 61 = true := by decide +kernel
theorem seg4 : topSeg 338 4 60 1 lib 1 cf.ex 213 1000000 = true := by decide +kernel
end J8.Run.B39
