import LRSpectrumFull.J8.Run.B03D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B03
theorem seg0 : topSeg 85 128 60 1 lib 1 cf.ex 0 40 = true := by decide +kernel
theorem seg1 : topSeg 85 128 60 1 lib 1 cf.ex 40 50 = true := by decide +kernel
end J8.Run.B03
