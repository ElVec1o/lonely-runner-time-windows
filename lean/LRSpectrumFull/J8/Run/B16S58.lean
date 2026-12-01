import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg135 : topSeg 170 0 180180 2 lib 2 cf.ex 261 18 = true := by decide +kernel
theorem seg136 : topSeg 170 0 180180 2 lib 2 cf.ex 279 365 = true := by decide +kernel
theorem seg137 : topSeg 170 0 180180 2 lib 2 cf.ex 644 1000000 = true := by decide +kernel
end J8.Run.B16
