import LRSpectrumFull.J8.Run.B38D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B38
theorem seg4 : topSeg 330 16 60 1 lib 1 cf.ex 173 49 = true := by decide +kernel
theorem seg5 : topSeg 330 16 60 1 lib 1 cf.ex 222 1000000 = true := by decide +kernel
end J8.Run.B38
