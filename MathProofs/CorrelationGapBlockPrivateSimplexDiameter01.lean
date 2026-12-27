import MathProofs.CorrelationGapBlockPrivateSimplex01
import MathProofs.CorrelationGapBlockDiametralSingleRectangle
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex01.Diameter
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pairsL:∀i j:Fin 14,rationalTV (fun x=>a (ids i) x*(1/9:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(1/9:ℚ)+b (ids j) x) ≤ (15:ℚ)*(1/9:ℚ)+(-5/3:ℚ):=by decide +kernel
theorem pairsR:∀i j:Fin 14,rationalTV (fun x=>a (ids i) x*(1/8:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(1/8:ℚ)+b (ids j) x) ≤ (15:ℚ)*(1/8:ℚ)+(-5/3:ℚ):=by decide +kernel
theorem upper (g:ℝ)(gl:((1/9:ℚ):ℝ)<g)(gh:g<((1/8:ℚ):ℝ))(p q:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(qn:∀i,0 ≤ q i)(ps:MathProofs.FiniteMomentCompression.posSupport p ⊆ S)(qs:MathProofs.FiniteMomentCompression.posSupport q ⊆ S)
    (pm:∀j,∑i,p i*feat i j=target g j)(qm:∀j,∑i,q i*feat i j=target g j):
    MathProofs.DiametralMixtures.tv p q ≤ ((15:ℚ):ℝ)*g+((-5/3:ℚ):ℝ):=by
  obtain ⟨lam,ln,ls,P,_⟩:=simplex g gl gh p pn ps pm
  obtain ⟨mu,mn,ms,Q,_⟩:=simplex g gl gh q qn qs qm
  rw [P,Q]
  apply mixture_tv_upper _ lam mu ln mn ls ms
  intro i j
  exact affine_tv_upper _ _ _ _ ((15:ℚ):ℝ) ((-5/3:ℚ):ℝ) ((1/9:ℚ):ℝ) ((1/8:ℚ):ℝ) g
    (rational_endpoint_bound _ _ _ _ (15:ℚ) (-5/3:ℚ) (1/9:ℚ) (pairsL i j))
    (rational_endpoint_bound _ _ _ _ (15:ℚ) (-5/3:ℚ) (1/8:ℚ) (pairsR i j)) gl.le gh.le
#print axioms upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex01.Diameter
