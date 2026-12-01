import LRSpectrumFull.J8.Run.B06D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B06
theorem seg2 : topSeg 106 128 420 1 lib 1 cf.ex 84 53 = true := by decide +kernel
theorem seg3 : topSeg 106 128 420 1 lib 1 cf.ex 137 94 = true := by decide +kernel
theorem seg4 : topSeg 106 128 420 1 lib 1 cf.ex 231 1000000 = true := by decide +kernel
end J8.Run.B06
