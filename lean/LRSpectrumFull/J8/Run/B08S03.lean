import LRSpectrumFull.J8.Run.B08D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B08
theorem seg6 : topSeg 146 36 420 1 lib 1 cf.ex 230 75 = true := by decide +kernel
theorem seg7 : topSeg 146 36 420 1 lib 1 cf.ex 305 1000000 = true := by decide +kernel
end J8.Run.B08
