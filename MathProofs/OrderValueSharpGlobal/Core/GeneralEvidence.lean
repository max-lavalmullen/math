import MathProofs.OrderValueSharpGlobal.Core.GeneralCover
namespace SharpIntervals
open OrderValueDyadic

/-- An unindexed proof bundle. The only internal-node verification is equality
of actual leaf boxes with the prescribed partition, checked once by the kernel. -/
inductive GeneralEvidence
  | leaf (R : Region) (h : GeneralCoverBox R)
  | split (i : Fin 8) (l r : GeneralEvidence)

def generalEvidenceCheck (R : Region) : GeneralEvidence → Bool
  | .leaf T _ => regionEq R T
  | .split i l r => generalEvidenceCheck (cutBox R i).1 l && generalEvidenceCheck (cutBox R i).2 r

theorem general_evidence_sound {R : Region} {e : GeneralEvidence} (ok : generalEvidenceCheck R e = true) : GeneralCoverBox R := by
  induction e generalizing R with
  | leaf T h =>
    have H := regionEq_sound ok
    rw [H]
    exact h
  | split i l r L H =>
    simp only [generalEvidenceCheck,Bool.and_eq_true] at ok
    exact general_join (i:=i) (L ok.1) (H ok.2)

#print axioms general_evidence_sound
end SharpIntervals
