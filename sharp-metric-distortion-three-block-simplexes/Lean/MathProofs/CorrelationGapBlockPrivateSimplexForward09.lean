import MathProofs.CorrelationGapBlockPrivateSimplexDiameter09
import MathProofs.CorrelationGapBlockMixtureVertexWitness
import MathProofs.CorrelationGapBlockRationalScore
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex09.Forward
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem upper (g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ))(u v:Fin 12→ℝ)(us:∑i,u i=1)(vs:∑i,v i=1):
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) v)  ≤  (((-196/33:ℚ):ℝ)*g+((896/99:ℚ):ℝ))*MathProofs.DiametralMixtures.tv u v:=by
  apply mixture_contraction (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u v us vs
  intro i j
  exact affine_tv_upper _ _ _ _ ((-196/33:ℚ):ℝ) ((896/99:ℚ):ℝ) ((37/26:ℚ):ℝ) ((32/21:ℚ):ℝ) g
    (rational_endpoint_bound _ _ _ _ (-196/33:ℚ) (896/99:ℚ) (37/26:ℚ) (Diameter.pairsL i j))
    (rational_endpoint_bound _ _ _ _ (-196/33:ℚ) (896/99:ℚ) (32/21:ℚ) (Diameter.pairsR i j)) gl.le gh.le
def s:Fin 20→Bool:=![true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true]
theorem signedL:rationalScore s (fun x=>a (ids 0) x*(37/26:ℚ)+b (ids 0) x) (fun x=>a (ids 1) x*(37/26:ℚ)+b (ids 1) x)=(-196/33:ℚ)*(37/26:ℚ)+(896/99:ℚ):=by decide +kernel
theorem signedR:rationalScore s (fun x=>a (ids 0) x*(32/21:ℚ)+b (ids 0) x) (fun x=>a (ids 1) x*(32/21:ℚ)+b (ids 1) x)=(-196/33:ℚ)*(32/21:ℚ)+(896/99:ℚ):=by decide +kernel
theorem sharp_upper (g:ℝ)(gl:((37/26:ℚ):ℝ)<g)(gh:g<((32/21:ℚ):ℝ)):∃u v:Fin 12→ℝ,(∀i,0 ≤ u i)∧(∀i,0 ≤ v i)∧∑i,u i=1∧∑i,v i=1∧MathProofs.DiametralMixtures.tv u v=1∧
    MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) u) (MathProofs.DiametralMixtures.mix (fun i=>lawAffine (a (ids i)) (b (ids i)) g) v)=((-196/33:ℚ):ℝ)*g+((896/99:ℚ):ℝ):=by
  obtain ⟨u,v,un,vn,us,vs,E,T⟩:=vertex_pair_attains (fun i=>lawAffine (a (ids i)) (b (ids i)) g) (0:Fin 12) 1 (by decide)
  refine ⟨u,v,un,vn,us,vs,E,T.trans ?_⟩
  exact signed_pair_exact _ _ _ _ s (-196/33:ℚ) (896/99:ℚ) (37/26:ℚ) (32/21:ℚ) g (Diameter.pairsL 0 1) (Diameter.pairsR 0 1) signedL signedR gl.le gh.le
#print axioms upper
#print axioms sharp_upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex09.Forward
