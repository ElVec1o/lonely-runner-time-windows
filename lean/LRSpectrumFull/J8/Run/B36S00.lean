import LRSpectrumFull.J8.Run.B36D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B36
theorem seg0 : topSeg 234 0 180180 2 lib 1 cf.ex 0 129 = true := by decide +kernel
theorem seg1 : topSeg 234 0 180180 2 lib 1 cf.ex 129 1000000 = true := by decide +kernel
end J8.Run.B36
