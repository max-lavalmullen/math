import MathProofs.CorrelationGapBlockPrivateSimplex06
import MathProofs.CorrelationGapBlockDiametralSingleRectangle
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Diameter
open Finset MathProofs.DiametralMixtures
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pairsL:∀i j:Fin 11,rationalTV (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x) ≤ (-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem pairsR:∀i j:Fin 11,rationalTV (fun x=>a (ids i) x*(23/21:ℚ)+b (ids i) x) (fun x=>a (ids j) x*(23/21:ℚ)+b (ids j) x) ≤ (-293/108:ℚ)*(23/21:ℚ)+(1021/324:ℚ):=by decide +kernel
theorem upper (p q:Fin 20→ℝ)(pn:∀i,0 ≤ p i)(qn:∀i,0 ≤ q i)(ps:MathProofs.FiniteMomentCompression.posSupport p ⊆ S)(qs:MathProofs.FiniteMomentCompression.posSupport q ⊆ S)
    (pm:∀j,∑i,p i*feat i j=target ((23/21:ℚ):ℝ) j)(qm:∀j,∑i,q i*feat i j=target ((23/21:ℚ):ℝ) j):
    MathProofs.DiametralMixtures.tv p q ≤ ((-293/108:ℚ):ℝ)*((23/21:ℚ):ℝ)+((1021/324:ℚ):ℝ):=by
  obtain ⟨lam,ln,ls,P,_⟩:=simplex p pn ps pm
  obtain ⟨mu,mn,ms,Q,_⟩:=simplex q qn qs qm
  rw [P,Q]
  apply mixture_tv_upper _ lam mu ln mn ls ms
  intro i j
  exact affine_tv_upper _ _ _ _ ((-293/108:ℚ):ℝ) ((1021/324:ℚ):ℝ) ((23/21:ℚ):ℝ) ((23/21:ℚ):ℝ) ((23/21:ℚ):ℝ)
    (rational_endpoint_bound _ _ _ _ (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (pairsL i j))
    (rational_endpoint_bound _ _ _ _ (-293/108:ℚ) (1021/324:ℚ) (23/21:ℚ) (pairsR i j)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ)) (by norm_num:((23/21:ℚ):ℝ) ≤ ((23/21:ℚ):ℝ))
#print axioms upper
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.PrivateSimplex06.Diameter
