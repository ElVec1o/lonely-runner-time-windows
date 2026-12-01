import LRSpectrumFull.J8.Run.B28D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B28
theorem seg0 : topSeg 181 0 60 1 lib 1 cf.ex 0 57 = true := by decide +kernel
theorem seg1 : topSeg 181 0 60 1 lib 1 cf.ex 57 1000000 = true := by decide +kernel
end J8.Run.B28
