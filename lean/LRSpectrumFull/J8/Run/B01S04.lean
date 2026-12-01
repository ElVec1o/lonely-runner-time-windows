import LRSpectrumFull.J8.Run.B01D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B01
theorem seg8 : topSeg 74 144 420 1 lib 1 cf.ex 286 1000000 = true := by decide +kernel
end J8.Run.B01
