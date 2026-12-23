import MathProofs.OrderValueSharpGlobal.Core.HybridCover
namespace SharpIntervals
open OrderValueDyadic
theorem general_subbox_hybrid {A B : Region} (h : GeneralCoverBox B)
    (incl : regionIn A B = true) : HybridCoverBox A :=
  fun r hr => Or.inl (h r (regionIn_sound incl _ hr))
theorem hybrid_subbox {A B : Region} (h : HybridCoverBox B)
    (incl : regionIn A B = true) : HybridCoverBox A :=
  fun r hr => h r (regionIn_sound incl _ hr)
#print axioms general_subbox_hybrid
#print axioms hybrid_subbox
end SharpIntervals
