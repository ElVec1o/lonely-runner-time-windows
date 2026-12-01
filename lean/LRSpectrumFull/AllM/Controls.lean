/- Negative controls: the checker accepts the largest leaf and rejects tamperings of it;
the tree checker rejects a tree with a hole. -/
import LRSpectrumFull.AllM.All

namespace LRSpectrumFull.AllM

def ctlLeaf : LeafD :=
  { nu := 1600, M := 1980, b := 1600,
    H := [0,2,4,6,8,11,17,20,26],
    S := [(9,8,1,16,0), (3,17,1,13,0), (20,0,1,20,0), (18,2,7,148,0), (9,17,1,25,(-1)), (15,11,1,25,0), (20,6,3,80,0), (11,4,1,27,0)],
    C := [(29,79,99),(0,1,0),(30,614,770),(1,1,0),(34,143,180),(2,1,0),(33,236,297),(3,1,0),(27,176,220),(4,1,0),(5,1,0),(32,105,132),(6,1,0),(7,1,0),(8,1,0),(9,1,0),(10,1,0),(27,177,220),(28,529,660),(31,175,220),(11,1,0),(12,1,0),(28,530,660),(29,80,99),(30,621,770),(13,1,0),(14,1,0),(15,1,0),(16,1,0),(17,1,0),(32,106,132),(31,176,220),(33,239,297),(34,145,180),(18,1,0),(19,1,0),(20,1,0),(21,1,0),(22,1,0),(23,1,0),(24,1,0),(25,1,0),(26,1,0)] }

theorem ctl_good : leafOK ctlLeaf = true := by decide +kernel
/-- last chain link removed -/
theorem ctl_dropLast : leafOK { ctlLeaf with C := ctlLeaf.C.dropLast } = false := by
  decide +kernel
/-- first chain link removed -/
theorem ctl_dropFirst : leafOK { ctlLeaf with C := ctlLeaf.C.tail } = false := by
  decide +kernel
/-- a middle chain link removed -/
theorem ctl_dropMid : leafOK { ctlLeaf with C := ctlLeaf.C.eraseIdx 20 } = false := by
  decide +kernel
/-- one pivot hole removed: 36 speeds -/
theorem ctl_count : leafOK { ctlLeaf with H := ctlLeaf.H.tail } = false := by decide +kernel
/-- residue shifted -/
theorem ctl_nu : leafOK { ctlLeaf with nu := ctlLeaf.nu + 1 } = false := by decide +kernel
/-- no extra speeds -/
theorem ctl_noS : leafOK { ctlLeaf with S := [] } = false := by decide +kernel
/-- empty tree, and a binary split with one child empty -/
theorem ctl_tree_empty : check hdrs .empty 0 1 none = false := by decide +kernel
theorem ctl_tree_hole : check hdrs (.split 2 [.leaf 0, .empty]) 0 1 none = false := by
  decide +kernel

end LRSpectrumFull.AllM
