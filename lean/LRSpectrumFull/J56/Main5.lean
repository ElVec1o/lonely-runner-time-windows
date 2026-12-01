/- **J(5)** for every `m ≥ 5`, unconditional. -/
import LRSpectrumFull.J56.Main5Cond
import LRSpectrumFull.J56.FinAll5

namespace LRSpectrumFull.J56

theorem J5 : J9.JStatement 5 := J5_of_fin finOK5_range

theorem J5_written_out : J5Statement := JStatement_five_iff.1 J5

end LRSpectrumFull.J56
