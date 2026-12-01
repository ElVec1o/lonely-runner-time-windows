import LRSpectrumFull.J8.Run.B15D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B15
theorem seg2 : topSeg 169 2 60 1 lib 1 cf.ex 105 1000000 = true := by decide +kernel
end J8.Run.B15
