import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg123 : topSeg 170 0 180180 2 lib 2 cf.ex 206 3 = true := by decide +kernel
theorem seg124 : topSeg 170 0 180180 2 lib 2 cf.ex 209 2 = true := by decide +kernel
end J8.Run.B16
