import MathProofs.OrderValueSharpGlobal.Joins.MixedJoinFast
namespace SharpIntervals
open OrderValueDyadic

/-- An unindexed proof bundle. The only internal-node verification is equality
of actual leaf boxes with the prescribed partition, checked once by the kernel. -/
inductive CoverEvidence
  | leaf (R : Region) (h : MixedCoverBox R)
  | split (i : Fin 8) (l r : CoverEvidence)

def evidenceCheck (R : Region) : CoverEvidence → Bool
  | .leaf T _ => regionEq R T
  | .split i l r => evidenceCheck (cutBox R i).1 l && evidenceCheck (cutBox R i).2 r

theorem evidence_sound {R : Region} {e : CoverEvidence} (ok : evidenceCheck R e = true) : MixedCoverBox R := by
  induction e generalizing R with
  | leaf T h =>
    have H := regionEq_sound ok
    rw [H]
    exact h
  | split i l r L H =>
    simp only [evidenceCheck,Bool.and_eq_true] at ok
    exact mixed_cover_join (i:=i) (L ok.1) (H ok.2)

theorem centered_cover_of_check {R : Region} (ok : centerCheck (sixOf (capsSharp R)) = true) : MixedCoverBox R := by
  intro r hr
  exact Or.inr ⟨capsSharp R,capsSharp_contains hr,ok⟩
theorem old_cover_of_stability {R : Region} (h : StabilityCoverBox R) : MixedCoverBox R := fun r hr => Or.inl (h r hr)

#print axioms evidence_sound
#print axioms centered_cover_of_check
end SharpIntervals
