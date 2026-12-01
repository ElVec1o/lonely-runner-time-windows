import LRSpectrumFull.J8.Run.B05D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B05
theorem seg2 : topSeg 90 128 420 1 lib 1 cf.ex 104 85 = true := by decide +kernel
theorem seg3 : topSeg 90 128 420 1 lib 1 cf.ex 189 1000000 = true := by decide +kernel
end J8.Run.B05
