import LRSpectrumFull.J8.Run.B21D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B21
theorem seg0 : topSeg 170 32 210 1 lib 1 cf.ex 0 134 = true := by decide +kernel
theorem seg1 : topSeg 170 32 210 1 lib 1 cf.ex 134 1000000 = true := by decide +kernel
end J8.Run.B21
