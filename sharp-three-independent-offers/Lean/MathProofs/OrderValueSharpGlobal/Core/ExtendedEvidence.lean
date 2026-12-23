import MathProofs.OrderValueSharpGlobal.Core.ExtendedCover
namespace SharpIntervals
open OrderValueDyadic

/-- An unindexed proof bundle. The only internal-node verification is equality
of actual leaf boxes with the prescribed partition, checked once by the kernel. -/
inductive ExtendedEvidence
  | leaf (R : Region) (h : ExtendedCoverBox R)
  | split (i : Fin 8) (l r : ExtendedEvidence)

def extendedEvidenceCheck (R : Region) : ExtendedEvidence → Bool
  | .leaf T _ => regionEq R T
  | .split i l r => extendedEvidenceCheck (cutBox R i).1 l && extendedEvidenceCheck (cutBox R i).2 r

theorem extended_evidence_sound {R : Region} {e : ExtendedEvidence} (ok : extendedEvidenceCheck R e = true) : ExtendedCoverBox R := by
  induction e generalizing R with
  | leaf T h =>
    have H := regionEq_sound ok
    rw [H]
    exact h
  | split i l r L H =>
    simp only [extendedEvidenceCheck,Bool.and_eq_true] at ok
    exact extended_join (i:=i) (L ok.1) (H ok.2)

theorem extended_mixed_leaf {R : Region} (ok : MixedCoverBox R) : ExtendedCoverBox R := extended_old ok
#print axioms extended_evidence_sound
end SharpIntervals
