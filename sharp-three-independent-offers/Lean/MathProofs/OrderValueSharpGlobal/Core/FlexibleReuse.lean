import MathProofs.OrderValueSharpGlobal.Core.FlexibleCover
namespace SharpIntervals
open OrderValueDyadic
theorem general_subbox_flexible {A B : Region} (h : GeneralCoverBox B)
    (incl : regionIn A B = true) : FlexibleCoverBox A :=
  fun r hr => Or.inl (h r (regionIn_sound incl _ hr))
theorem flexible_subbox {A B : Region} (h : FlexibleCoverBox B)
    (incl : regionIn A B = true) : FlexibleCoverBox A :=
  fun r hr => h r (regionIn_sound incl _ hr)
#print axioms general_subbox_flexible
#print axioms flexible_subbox
end SharpIntervals
