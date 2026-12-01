import LRSpectrumFull.J8.Run.B04D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B04
theorem seg2 : topSeg 86 128 420 1 lib 1 cf.ex 109 1000000 = true := by decide +kernel
end J8.Run.B04
