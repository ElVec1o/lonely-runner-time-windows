import LRSpectrumFull.J8.Run.B39D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B39
theorem seg0 : topSeg 338 4 60 1 lib 1 cf.ex 0 41 = true := by decide +kernel
theorem seg1 : topSeg 338 4 60 1 lib 1 cf.ex 41 38 = true := by decide +kernel
end J8.Run.B39
