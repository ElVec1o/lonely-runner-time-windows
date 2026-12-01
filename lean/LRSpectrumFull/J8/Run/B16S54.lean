import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg127 : topSeg 170 0 180180 2 lib 2 cf.ex 217 4 = true := by decide +kernel
theorem seg128 : topSeg 170 0 180180 2 lib 2 cf.ex 221 9 = true := by decide +kernel
end J8.Run.B16
