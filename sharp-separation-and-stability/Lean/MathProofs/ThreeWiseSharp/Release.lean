import MathProofs.ThreeWiseSharp.Sharp
import MathProofs.ThreeWiseSharp.OptimalTV
import MathProofs.ThreeWiseSharp.PayoffStability
import MathProofs.ThreeWiseSharp.GeneralTV

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total)
noncomputable section

def NonfullGlobal (r : ℝ) : Prop :=
  ∀ x : RV, (∀ i,0≤x i ∧ x i≤1) →
    ∃ q : Law I, IsAlmostIndependent x q ∧
      ∀ j : Fin 41, j≠16 → ∀ p : Unrestricted, HasMarginals p x →
        r*expect p (rayPay j)≤expect q (rayPay j)

theorem sharp_nonfull_global (r : ℝ) : NonfullGlobal r ↔ r≤19/27 := by
  constructor
  · intro h
    apply no_larger_nonfull_coefficient r
    intro j hj x hx p hp
    obtain ⟨q,hq,hall⟩ := h x hx
    exact ⟨q,hq,hall j hj p hp⟩
  · intro hr x hx
    obtain ⟨T,q,hT,hm,rfl,hq,_⟩ := attaining_shift x hx (by decide)
    let d := CorrelationGapFinite.productLaw x T
    have hd : Best x d := ⟨T,hT,rfl,hm⟩
    have hq' : IsAlmostIndependent x (shift x d) := hq
    refine ⟨shift x d,hq',?_⟩
    intro j hj p hp
    have hn : 0≤expect p (rayPay j) :=
      sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (rayPay_nonneg j S))
    exact (mul_le_mul_of_nonneg_right hr hn).trans (nonfull_separation19 j hj x hx d hd p hp)

#print axioms sharp_nonfull_global
#print axioms ray_mixture_separation19
#print axioms square_root_order_sharp
#print axioms arbitrary_payoff_total_variation
#print axioms normalized_payoff_uniform_stability
end
end MathProofs.ConcaveCoverage.Box
