import LRSpectrumFull.J8.Run.B22D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B22
theorem seg0 : topSeg 170 64 210 1 lib 1 cf.ex 0 116 = true := by decide +kernel
theorem seg1 : topSeg 170 64 210 1 lib 1 cf.ex 116 1000000 = true := by decide +kernel
end J8.Run.B22
