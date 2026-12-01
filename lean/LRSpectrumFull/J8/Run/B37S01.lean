import LRSpectrumFull.J8.Run.B37D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B37
theorem seg2 : topSeg 298 64 60 1 lib 1 cf.ex 96 60 = true := by decide +kernel
theorem seg3 : topSeg 298 64 60 1 lib 1 cf.ex 156 1000000 = true := by decide +kernel
end J8.Run.B37
