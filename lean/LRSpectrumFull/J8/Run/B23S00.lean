import LRSpectrumFull.J8.Run.B23D
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.B23
theorem seg0 : topSeg 170 128 210 1 lib 1 cf.ex 0 80 = true := by decide +kernel
theorem seg1 : topSeg 170 128 210 1 lib 1 cf.ex 80 111 = true := by decide +kernel
theorem seg2 : topSeg 170 128 210 1 lib 1 cf.ex 191 1000000 = true := by decide +kernel
end J8.Run.B23
