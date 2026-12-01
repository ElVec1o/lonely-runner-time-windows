import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg56 : topSeg 170 0 180180 2 lib 2 cf.ex 72 1 = true := by decide +kernel
theorem seg57 : topSeg 170 0 180180 2 lib 2 cf.ex 73 1 = true := by decide +kernel
theorem seg58 : topSeg 170 0 180180 2 lib 2 cf.ex 74 1 = true := by decide +kernel
end J8.Run.B16
