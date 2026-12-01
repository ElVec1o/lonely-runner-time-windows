import LRSpectrumFull.J8.Run.B12D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B12
theorem seg4 : topSeg 162 12 420 1 lib 1 cf.ex 240 128 = true := by decide +kernel
theorem seg5 : topSeg 162 12 420 1 lib 1 cf.ex 368 1000000 = true := by decide +kernel
end J8.Run.B12
