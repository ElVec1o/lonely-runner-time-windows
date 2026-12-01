import LRSpectrumFull.J8.Run.B16D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B16
theorem seg76 : topSeg 170 0 180180 2 lib 2 cf.ex 105 2 = true := by decide +kernel
theorem seg77 : topSeg 170 0 180180 2 lib 2 cf.ex 107 3 = true := by decide +kernel
theorem seg78 : topSeg 170 0 180180 2 lib 2 cf.ex 110 2 = true := by decide +kernel
theorem seg79 : topSeg 170 0 180180 2 lib 2 cf.ex 112 3 = true := by decide +kernel
end J8.Run.B16
