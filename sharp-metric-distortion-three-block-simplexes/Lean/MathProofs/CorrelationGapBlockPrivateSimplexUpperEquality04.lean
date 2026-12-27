import MathProofs.CorrelationGapBlockPrivateSimplexRectangle04
import MathProofs.CorrelationGapBlockMixtureContractionEquality
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex04.Rectangle
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem contraction_classify (g:ℝ)(gl:((23/21:ℚ):ℝ)<g)(gh:g<((202/177:ℚ):ℝ))(u v:Fin 11→ℝ)(us:∑i,u i=1)(vs:∑i,v i=1):
    MathProofs.DiametralMixtures.tv (mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u) (mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) v)=(((-2006/513:ℚ):ℝ)*g+((6868/1539:ℚ):ℝ))*MathProofs.DiametralMixtures.tv u v ↔
       ((∀i,v i<u i→i∈A)∧(∀i,u i<v i→i∈B))∨((∀i,v i<u i→i∈B)∧(∀i,u i<v i→i∈A)):=by
  exact contraction_equality_rectangle (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u v us vs (((-2006/513:ℚ):ℝ)*g+((6868/1539:ℚ):ℝ)) A B (classify g gl gh)
#print axioms contraction_classify
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex04.Rectangle
