import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg88 : topSeg 170 0 180180 2 lib 2 cf.ex 128 1 = true := by decide +kernel
theorem seg89 : topSeg 170 0 180180 2 lib 2 cf.ex 129 2 = true := by decide +kernel
theorem seg90 : topSeg 170 0 180180 2 lib 2 cf.ex 131 1 = true := by decide +kernel
end J8.Run.B16
