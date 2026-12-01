import LRSpectrumFull.J8.Run.B09D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B09
theorem seg2 : topSeg 149 32 60 1 lib 1 cf.ex 63 31 = true := by decide +kernel
theorem seg3 : topSeg 149 32 60 1 lib 1 cf.ex 94 52 = true := by decide +kernel
end J8.Run.B09
