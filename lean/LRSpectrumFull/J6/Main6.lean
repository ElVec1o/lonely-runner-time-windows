/- **J(6)**: the finite checks (`Main6Cond`) together with the hand proof of the case of two
big speeds for `m ≥ 141` (`Two6F`). -/
import LRSpectrumFull.J6.Main6Cond
import LRSpectrumFull.J6.Two6F

namespace LRSpectrumFull.J6

theorem J6 : LRSpectrumFull.J9.JStatement 6 :=
  J6_of_twoBig (fun _ hm => two_big6 hm)

end LRSpectrumFull.J6
