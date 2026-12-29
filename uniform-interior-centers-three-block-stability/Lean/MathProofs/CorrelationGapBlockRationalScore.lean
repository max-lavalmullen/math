import MathProofs.CorrelationGapBlockMinimumThreeDiameterGrid
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid
open Finset MathProofs.DiametralMixtures
noncomputable section
def rationalScore {n:ℕ}(s:Fin n→Bool)(p q:Fin n→ℚ):ℚ:=
    (∑i,(if s i then 1 else -1)*(p i-q i))/2

theorem rational_score_cast {n:ℕ}(s:Fin n→Bool)(p q:Fin n→ℚ):
    (rationalScore s p q:ℝ)=score s (fun i=>(p i:ℝ)) (fun i=>(q i:ℝ)):=by
  simp [rationalScore,score,sg]
  apply congrArg (fun x:ℝ=>x/2)
  apply sum_congr rfl
  intro i _
  cases E:s i <;> simp [E]

#print axioms rational_score_cast
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid
