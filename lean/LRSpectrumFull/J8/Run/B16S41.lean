import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg97 : topSeg 170 0 180180 2 lib 2 cf.ex 140 4 = true := by decide +kernel
theorem seg98 : topSeg 170 0 180180 2 lib 2 cf.ex 144 2 = true := by decide +kernel
theorem seg99 : topSeg 170 0 180180 2 lib 2 cf.ex 146 2 = true := by decide +kernel
end J8.Run.B16
