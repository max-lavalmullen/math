import MathProofs.CorrelationGapBlockPrivateSimplexDiameter04
import MathProofs.CorrelationGapBlockMixtureVertexWitness
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex04.Forward
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem upper (g:ℝ)(gl:((23/21:ℚ):ℝ)<g)(gh:g<((202/177:ℚ):ℝ))(u v:Fin 11→ℝ)(us:∑i,u i=1)(vs:∑i,v i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) v)  ≤  (((-2006/513:ℚ):ℝ)*g+((6868/1539:ℚ):ℝ))*MathProofs.DiametralMixtures.tv u v:=by
  apply mixture_contraction (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u v us vs
  intro i j
  exact affine_tv_upper _ _ _ _ ((-2006/513:ℚ):ℝ) ((6868/1539:ℚ):ℝ) ((23/21:ℚ):ℝ) ((202/177:ℚ):ℝ) g
    (rational_endpoint_bound _ _ _ _ (-2006/513:ℚ) (6868/1539:ℚ) (23/21:ℚ) (Diameter.pairsL i j))
    (rational_endpoint_bound _ _ _ _ (-2006/513:ℚ) (6868/1539:ℚ) (202/177:ℚ) (Diameter.pairsR i j)) gl.le gh.le
def s:Fin 20→Bool:=![true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true]
theorem signedL:rationalScore s (fun x=>a (ids 0) x*(23/21:ℚ)+b (ids 0) x) (fun x=>a (ids 9) x*(23/21:ℚ)+b (ids 9) x)=(-2006/513:ℚ)*(23/21:ℚ)+(6868/1539:ℚ):=by decide +kernel
theorem signedR:rationalScore s (fun x=>a (ids 0) x*(202/177:ℚ)+b (ids 0) x) (fun x=>a (ids 9) x*(202/177:ℚ)+b (ids 9) x)=(-2006/513:ℚ)*(202/177:ℚ)+(6868/1539:ℚ):=by decide +kernel
theorem sharp_upper (g:ℝ)(gl:((23/21:ℚ):ℝ)<g)(gh:g<((202/177:ℚ):ℝ)):∃u v:Fin 11→ℝ,(∀i,0 ≤ u i)∧(∀i,0 ≤ v i)∧∑i,u i=1∧∑i,v i=1∧MathProofs.DiametralMixtures.tv u v=1∧
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) v)=((-2006/513:ℚ):ℝ)*g+((6868/1539:ℚ):ℝ):=by
  obtain ⟨u,v,un,vn,us,vs,E,T⟩:=vertex_pair_attains (fun i=>lawAffine (a (ids i)) (b (ids i)) g) (0:Fin 11) 9 (by decide)
  refine ⟨u,v,un,vn,us,vs,E,T.trans ?_⟩
  exact signed_pair_exact _ _ _ _ s (-2006/513:ℚ) (6868/1539:ℚ) (23/21:ℚ) (202/177:ℚ) g (Diameter.pairsL 0 9) (Diameter.pairsR 0 9) signedL signedR gl.le gh.le
#print axioms upper
#print axioms sharp_upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex04.Forward
