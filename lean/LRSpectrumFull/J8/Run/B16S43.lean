import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg102 : topSeg 170 0 180180 2 lib 2 cf.ex 155 2 = true := by decide +kernel
theorem seg103 : topSeg 170 0 180180 2 lib 2 cf.ex 157 5 = true := by decide +kernel
theorem seg104 : topSeg 170 0 180180 2 lib 2 cf.ex 162 2 = true := by decide +kernel
end J8.Run.B16
