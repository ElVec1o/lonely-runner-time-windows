import LRSpectrumFull.J8.Run.Tab
import LRSpectrumFull.J8.Run.Keys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8
theorem tab_keys : tab.map keyOf = tabKeys := by decide +kernel
end J8
