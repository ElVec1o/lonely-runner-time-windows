import LRSpectrumFull.J8.Run.B33D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B33
theorem seg2 : topSeg 213 0 60 1 lib 1 cf.ex 88 1000000 = true := by decide +kernel
end J8.Run.B33
