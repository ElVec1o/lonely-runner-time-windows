import LRSpectrumFull.J8.Run.B09D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B09
theorem seg4 : topSeg 149 32 60 1 lib 1 cf.ex 146 1000000 = true := by decide +kernel
end J8.Run.B09
