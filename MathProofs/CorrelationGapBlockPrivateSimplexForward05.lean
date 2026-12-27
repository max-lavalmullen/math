import MathProofs.CorrelationGapBlockPrivateSimplexDiameter05
import MathProofs.CorrelationGapBlockMixtureVertexWitness
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex05.Forward
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem upper (u v:Fin 11→ℝ)(us:∑i,u i=1)(vs:∑i,v i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) v)  ≤  (((15/4:ℚ):ℝ)*((2/3:ℚ):ℝ)+((-7/4:ℚ):ℝ))*MathProofs.DiametralMixtures.tv u v:=by
  apply mixture_contraction (fun i=>lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) u v us vs
  intro i j
  exact affine_tv_upper _ _ _ _ ((15/4:ℚ):ℝ) ((-7/4:ℚ):ℝ) ((2/3:ℚ):ℝ) ((2/3:ℚ):ℝ) ((2/3:ℚ):ℝ)
    (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (2/3:ℚ) (Diameter.pairsL i j))
    (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (2/3:ℚ) (Diameter.pairsR i j)) (by norm_num:((2/3:ℚ):ℝ) ≤ ((2/3:ℚ):ℝ)) (by norm_num:((2/3:ℚ):ℝ) ≤ ((2/3:ℚ):ℝ))
def s:Fin 20→Bool:=![true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true]
theorem signedL:rationalScore s (fun x=>a (ids 0) x*(2/3:ℚ)+b (ids 0) x) (fun x=>a (ids 4) x*(2/3:ℚ)+b (ids 4) x)=(15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem signedR:rationalScore s (fun x=>a (ids 0) x*(2/3:ℚ)+b (ids 0) x) (fun x=>a (ids 4) x*(2/3:ℚ)+b (ids 4) x)=(15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem sharp_upper :∃u v:Fin 11→ℝ,(∀i,0 ≤ u i)∧(∀i,0 ≤ v i)∧∑i,u i=1∧∑i,v i=1∧MathProofs.DiametralMixtures.tv u v=1∧
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) v)=((15/4:ℚ):ℝ)*((2/3:ℚ):ℝ)+((-7/4:ℚ):ℝ):=by
  obtain ⟨u,v,un,vn,us,vs,E,T⟩:=vertex_pair_attains (fun i=>lawAffine (a (ids i)) (b (ids i)) ((2/3:ℚ):ℝ)) (0:Fin 11) 4 (by decide)
  refine ⟨u,v,un,vn,us,vs,E,T.trans ?_⟩
  exact signed_pair_exact _ _ _ _ s (15/4:ℚ) (-7/4:ℚ) (2/3:ℚ) (2/3:ℚ) ((2/3:ℚ):ℝ) (Diameter.pairsL 0 4) (Diameter.pairsR 0 4) signedL signedR (by norm_num:((2/3:ℚ):ℝ) ≤ ((2/3:ℚ):ℝ)) (by norm_num:((2/3:ℚ):ℝ) ≤ ((2/3:ℚ):ℝ))
#print axioms upper
#print axioms sharp_upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex05.Forward
