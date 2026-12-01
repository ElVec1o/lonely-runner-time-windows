import LRSpectrumFull.J8.Run.B37D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B37
theorem seg0 : topSeg 298 64 60 1 lib 1 cf.ex 0 47 = true := by decide +kernel
theorem seg1 : topSeg 298 64 60 1 lib 1 cf.ex 47 49 = true := by decide +kernel
end J8.Run.B37
