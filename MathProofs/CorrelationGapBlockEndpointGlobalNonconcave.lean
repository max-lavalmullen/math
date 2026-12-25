import MathProofs.CorrelationGapBlockEndpointGlobalTwo
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite002
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section

theorem exact_at_gap_unique {L:ℕ}{g a b:ℝ}
    (A:ExactDistanceAtGap L g a)(B:ExactDistanceAtGap L g b):a=b:=by
  apply le_antisymm
  · obtain ⟨q,hq,G,D⟩:=A.2
    obtain ⟨q',hq',O,U⟩:=B.1 q hq G
    exact (D q' hq' O).trans U
  · obtain ⟨q,hq,G,D⟩:=B.2
    obtain ⟨q',hq',O,U⟩:=A.1 q hq G
    exact (D q' hq' O).trans U

/-- A profile that gives the exact worst nearest-optimal-law distance at
every feasible gap cannot satisfy the midpoint concavity inequality. -/
theorem actual_profile_nonconcave (H:ℝ→ℝ)
    (E:∀g:ℝ,0≤g→g≤2/27→ExactDistanceAtGap 2 g (H g)):
    H (1/27)<(H (1/36)+H (5/108))/2:=by
  obtain ⟨A,B,C,_,_⟩:=profile_nonconcave_midpoint
  have E1:=exact_at_gap_unique (E (1/36) (by norm_num) (by norm_num)) A
  have E2:=exact_at_gap_unique (E (1/27) (by norm_num) (by norm_num)) B
  have E3:=exact_at_gap_unique (E (5/108) (by norm_num) (by norm_num)) C
  rw [E1,E2,E3]
  norm_num

#print axioms exact_at_gap_unique
#print axioms actual_profile_nonconcave
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite002
