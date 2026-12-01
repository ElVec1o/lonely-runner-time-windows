import LRSpectrumFull.J8.Run.B30D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B30
theorem seg0 : topSeg 186 0 210 1 lib 1 cf.ex 0 1000000 = true := by decide +kernel
end J8.Run.B30
