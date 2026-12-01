import LRSpectrumFull.J8.Run.B35D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B35
theorem seg0 : topSeg 218 0 420 1 lib 1 cf.ex 0 89 = true := by decide +kernel
theorem seg1 : topSeg 218 0 420 1 lib 1 cf.ex 89 1000000 = true := by decide +kernel
end J8.Run.B35
