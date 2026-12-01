import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg107 : topSeg 170 0 180180 2 lib 2 cf.ex 171 2 = true := by decide +kernel
theorem seg108 : topSeg 170 0 180180 2 lib 2 cf.ex 173 2 = true := by decide +kernel
theorem seg109 : topSeg 170 0 180180 2 lib 2 cf.ex 175 2 = true := by decide +kernel
end J8.Run.B16
