import LRSpectrumFull.J8.Run.B12D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B12
theorem seg2 : topSeg 162 12 420 1 lib 1 cf.ex 78 54 = true := by decide +kernel
theorem seg3 : topSeg 162 12 420 1 lib 1 cf.ex 132 108 = true := by decide +kernel
end J8.Run.B12
