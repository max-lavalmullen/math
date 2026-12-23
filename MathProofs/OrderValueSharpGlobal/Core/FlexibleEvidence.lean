import MathProofs.OrderValueSharpGlobal.Core.FlexibleCover
namespace SharpIntervals
open OrderValueDyadic

/-- An unindexed proof bundle. The only internal-node verification is equality
of actual leaf boxes with the prescribed partition, checked once by the kernel. -/
inductive FlexibleEvidence
  | leaf (R : Region) (h : FlexibleCoverBox R)
  | split (i : Fin 8) (l r : FlexibleEvidence)

def flexibleEvidenceCheck (R : Region) : FlexibleEvidence → Bool
  | .leaf T _ => regionEq R T
  | .split i l r => flexibleEvidenceCheck (cutBox R i).1 l && flexibleEvidenceCheck (cutBox R i).2 r

theorem flexible_evidence_sound {R : Region} {e : FlexibleEvidence} (ok : flexibleEvidenceCheck R e = true) : FlexibleCoverBox R := by
  induction e generalizing R with
  | leaf T h =>
    have H := regionEq_sound ok
    rw [H]
    exact h
  | split i l r L H =>
    simp only [flexibleEvidenceCheck,Bool.and_eq_true] at ok
    exact flexible_join (i:=i) (L ok.1) (H ok.2)

#print axioms flexible_evidence_sound
end SharpIntervals
