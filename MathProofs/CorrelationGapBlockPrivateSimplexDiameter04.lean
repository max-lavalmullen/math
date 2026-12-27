import MathProofs.CorrelationGapBlockPrivateSimplex04
import MathProofs.CorrelationGapBlockDiametralSingleRectangle
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex04.Diameter
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pairsL:∀i j:Fin 11,rationalTV (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x) ≤ (-2006/513:ℚ)*(23/21:ℚ)+(6868/1539:ℚ):=by decide +kernel
theorem pairsR:∀i j:Fin 11,rationalTV (fun x=>a (ids i) x*(202/177:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(202/177:ℚ)+b (ids j) x) ≤ (-2006/513:ℚ)*(202/177:ℚ)+(6868/1539:ℚ):=by decide +kernel
theorem upper (g:ℝ)(gl:((23/21:ℚ):ℝ)<g)(gh:g<((202/177:ℚ):ℝ))(p q:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(qn:∀i,0 ≤ q i)(ps:MathProofs.FiniteMomentCompression.posSupport p ⊆ S)(qs:MathProofs.FiniteMomentCompression.posSupport q ⊆ S)
    (pm:∀j,∑i,p i*feat i j=target g j)(qm:∀j,∑i,q i*feat i j=target g j):
    MathProofs.DiametralMixtures.tv p q ≤ ((-2006/513:ℚ):ℝ)*g+((6868/1539:ℚ):ℝ):=by
  obtain ⟨lam,ln,ls,P,_⟩:=simplex g gl gh p pn ps pm
  obtain ⟨mu,mn,ms,Q,_⟩:=simplex g gl gh q qn qs qm
  rw [P,Q]
  apply mixture_tv_upper _ lam mu ln mn ls ms
  intro i j
  exact affine_tv_upper _ _ _ _ ((-2006/513:ℚ):ℝ) ((6868/1539:ℚ):ℝ) ((23/21:ℚ):ℝ) ((202/177:ℚ):ℝ) g
    (rational_endpoint_bound _ _ _ _ (-2006/513:ℚ) (6868/1539:ℚ) (23/21:ℚ) (pairsL i j))
    (rational_endpoint_bound _ _ _ _ (-2006/513:ℚ) (6868/1539:ℚ) (202/177:ℚ) (pairsR i j)) gl.le gh.le
#print axioms upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex04.Diameter
