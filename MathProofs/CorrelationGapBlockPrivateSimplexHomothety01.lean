import MathProofs.CorrelationGapBlockPrivateSimplex01
import MathProofs.CorrelationGapBlockPrivateSimplexHomothety
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex01.Homothety
open Finset MathProofs.FiniteMomentCompression MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
def V(g:ℝ)(i:Fin 14)(x:Fin 20):ℝ:=lawAffine (a (ids i)) (b (ids i)) g x
theorem support (g:ℝ)(i:Fin 14)(x:Fin 20)(hx:x∉S):V g i x=0:=by obtain ⟨A,B⟩:=outsideQ i x hx;simp [V,lawAffine,affineLaw,A,B]
theorem moment (g:ℝ)(i:Fin 14)(j:Fin 5):∑x,V g i x*feat x j=target g j:=affine_moments _ _ g (momentA i) (momentB i) j
theorem homothetic(g h:ℝ)(gl:((1/9:ℚ):ℝ)<g)(gh:g<((1/8:ℚ):ℝ))(hl:((1/9:ℚ):ℝ)<h)(hh:h<((1/8:ℚ):ℝ))(u v:Fin 14→ℝ)(us:∑i,u i=1)(vs:∑i,v i=1):
    (((18:ℚ):ℝ)*h+((-2:ℚ):ℝ))*MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (V g) u) (MathProofs.DiametralMixtures.mix (V g) v)=
      (((18:ℚ):ℝ)*g+((-2:ℚ):ℝ))*MathProofs.DiametralMixtures.tv (MathProofs.DiametralMixtures.mix (V h) u) (MathProofs.DiametralMixtures.mix (V h) v):=by
  have H:=private_tv_homothety feat S C pivot cover independent (fun i=>(W i:ℝ)) (fun i=>by change 0 < (W i:ℝ);exact_mod_cast wp i)
    _ _ (center_pos g gl gh) (center_pos h hl hh) (V g) (V h) (target g) (target h) (support g) (support h) (moment g) (moment h) (private_entry g) (private_entry h) u v us vs
  rw [scale,scale] at H;exact H
#print axioms homothetic
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex01.Homothety
