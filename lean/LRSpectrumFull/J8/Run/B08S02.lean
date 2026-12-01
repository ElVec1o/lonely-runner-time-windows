import LRSpectrumFull.J8.Run.B08D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B08
theorem seg4 : topSeg 146 36 420 1 lib 1 cf.ex 117 46 = true := by decide +kernel
theorem seg5 : topSeg 146 36 420 1 lib 1 cf.ex 163 67 = true := by decide +kernel
end J8.Run.B08
