import LRSpectrumFull.J8.Run.B09D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B09
theorem seg0 : topSeg 149 32 60 1 lib 1 cf.ex 0 26 = true := by decide +kernel
theorem seg1 : topSeg 149 32 60 1 lib 1 cf.ex 26 37 = true := by decide +kernel
end J8.Run.B09
