import MathProofs.CorrelationGapBlockPrivateSimplexDiameter06
import MathProofs.CorrelationGapBlockMixtureVertexWitness
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Forward
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem upper (u v:Fin 11→ℝ)(us:∑i,u i=1)(vs:∑i,v i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v)  ≤  (((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ))*MathProofs.DiametralMixtures.tv u v:=by
  apply mixture_contraction (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u v us vs
  intro i j
  exact affine_tv_upper _ _ _ _ ((-293/108:ℚ):ℝ) ((1021/324:ℚ):ℝ) ((23/21:ℚ):ℝ) ((23/21:ℚ):ℝ) ((23/21:ℚ):ℝ)
    (rational_endpoint_bound _ _ _ _ (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (Diameter.pairsL i j))
    (rational_endpoint_bound _ _ _ _ (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (Diameter.pairsR i j)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ))
def s:Fin 20→Bool:=![true,false,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false]
theorem signedL:rationalScore s (fun x=>a (ids 1) x*(23/21:ℚ)+b (ids 1) x) (fun x=>a (ids 2) x*(23/21:ℚ)+b (ids 2) x)=(-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem signedR:rationalScore s (fun x=>a (ids 1) x*(23/21:ℚ)+b (ids 1) x) (fun x=>a (ids 2) x*(23/21:ℚ)+b (ids 2) x)=(-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem sharp_upper :∃u v:Fin 11→ℝ,(∀i,0 ≤ u i)∧(∀i,0 ≤ v i)∧∑i,u i=1∧∑i,v i=1∧MathProofs.DiametralMixtures.tv u v=1∧
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) v)=((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ):=by
  obtain ⟨u,v,un,vn,us,vs,E,T⟩:=vertex_pair_attains (fun i=>lawAffine (a (ids i)) (b (ids i)) ((23/21:ℚ):ℝ)) (1:Fin 11) 2 (by decide)
  refine ⟨u,v,un,vn,us,vs,E,T.trans ?_⟩
  exact signed_pair_exact _ _ _ _ s (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (23/21:ℚ) ((23/21:ℚ):ℝ) (Diameter.pairsL 1 2) (Diameter.pairsR 1 2) signedL signedR (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ))
#print axioms upper
#print axioms sharp_upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Forward
