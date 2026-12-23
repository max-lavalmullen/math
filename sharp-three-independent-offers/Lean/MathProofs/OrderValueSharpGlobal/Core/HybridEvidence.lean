import MathProofs.OrderValueSharpGlobal.Core.HybridCover
namespace SharpIntervals
open OrderValueDyadic

/-- An unindexed proof bundle. The only internal-node verification is equality
of actual leaf boxes with the prescribed partition, checked once by the kernel. -/
inductive HybridEvidence
  | leaf (R : Region) (h : HybridCoverBox R)
  | split (i : Fin 8) (l r : HybridEvidence)

def hybridEvidenceCheck (R : Region) : HybridEvidence → Bool
  | .leaf T _ => regionEq R T
  | .split i l r => hybridEvidenceCheck (cutBox R i).1 l && hybridEvidenceCheck (cutBox R i).2 r

theorem hybrid_evidence_sound {R : Region} {e : HybridEvidence} (ok : hybridEvidenceCheck R e = true) : HybridCoverBox R := by
  induction e generalizing R with
  | leaf T h =>
    have H := regionEq_sound ok
    rw [H]
    exact h
  | split i l r L H =>
    simp only [hybridEvidenceCheck,Bool.and_eq_true] at ok
    exact hybrid_join (i:=i) (L ok.1) (H ok.2)

#print axioms hybrid_evidence_sound
end SharpIntervals
