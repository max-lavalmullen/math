import MathProofs.CorrelationGapBlockPrivateSimplex03
import MathProofs.CorrelationGapBlockDiametralSingleRectangle
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex03.Diameter
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pairsL:∀i j:Fin 11,rationalTV (fun x=>a (ids i) x*(7/15:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(7/15:ℚ)+b (ids j) x) ≤ (15/4:ℚ)*(7/15:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem pairsR:∀i j:Fin 11,rationalTV (fun x=>a (ids i) x*(2/3:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(2/3:ℚ)+b (ids j) x) ≤ (15/4:ℚ)*(2/3:ℚ)+(-7/4:ℚ):=by decide +kernel
theorem upper (g:ℝ)(gl:((7/15:ℚ):ℝ)<g)(gh:g<((2/3:ℚ):ℝ))(p q:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(qn:∀i,0 ≤ q i)(ps:MathProofs.FiniteMomentCompression.posSupport p ⊆ S)(qs:MathProofs.FiniteMomentCompression.posSupport q ⊆ S)
    (pm:∀j,∑i,p i*feat i j=target g j)(qm:∀j,∑i,q i*feat i j=target g j):
    MathProofs.DiametralMixtures.tv p q ≤ ((15/4:ℚ):ℝ)*g+((-7/4:ℚ):ℝ):=by
  obtain ⟨lam,ln,ls,P,_⟩:=simplex g gl gh p pn ps pm
  obtain ⟨mu,mn,ms,Q,_⟩:=simplex g gl gh q qn qs qm
  rw [P,Q]
  apply mixture_tv_upper _ lam mu ln mn ls ms
  intro i j
  exact affine_tv_upper _ _ _ _ ((15/4:ℚ):ℝ) ((-7/4:ℚ):ℝ) ((7/15:ℚ):ℝ) ((2/3:ℚ):ℝ) g
    (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (7/15:ℚ) (pairsL i j))
    (rational_endpoint_bound _ _ _ _ (15/4:ℚ) (-7/4:ℚ) (2/3:ℚ) (pairsR i j)) gl.le gh.le
#print axioms upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex03.Diameter
