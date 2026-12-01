import LRSpectrumFull.J8.Run.B27D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B27
theorem seg2 : topSeg 178 4 420 1 lib 1 cf.ex 126 1000000 = true := by decide +kernel
end J8.Run.B27
