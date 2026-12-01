import LRSpectrumFull.J8.Run.B02D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B02
theorem seg0 : topSeg 82 132 420 1 lib 1 cf.ex 0 27 = true := by decide +kernel
theorem seg1 : topSeg 82 132 420 1 lib 1 cf.ex 27 31 = true := by decide +kernel
end J8.Run.B02
