import MathProofs.CorrelationGapBlockGridSharpStability
import MathProofs.CorrelationGapBlockMinimumGrid
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def SharpMinimumCoverage (L:ℕ)(v:ℝ):Prop :=
  (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3)→v≤ expect q coverage)∧
  ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧expect q coverage=v

theorem sharp_minimum_from_grid (L:ℕ)(hL:1< L)(z:Coeff)(he:0< z.e)
    (c:Fin 4→SortedGrid L)(w:Fin 4→ℝ)(wn:∀i,0≤ w i)
    (mom:GridMoments (basisMass c w))
    (neg:∀x:SortedGrid L,z.R (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2≤ 0)
    (zero:∀i,z.R (toTriple (c i)).1 (toTriple (c i)).2.1 (toTriple (c i)).2.2=0):
    SharpMinimumCoverage L (exactGridValue L z):=by
  have HL:0<(L:ℝ):=by exact_mod_cast (show 0< L by omega)
  have heL:0< z.e*(L:ℝ)^3:=mul_pos he (pow_pos HL 3)
  constructor
  · intro q hq
    have H:=gridCost_gap (by omega:0< L) z he q hq
    have N:∑x,gridProb q x*gridCost z x≤ 0:=by
      apply sum_nonpos
      intro x _
      exact mul_nonpos_of_nonneg_of_nonpos (gridProb_nonneg q hq x)
        (div_nonpos_of_nonpos_of_nonneg (neg x) heL.le)
    linarith
  · have pn:∀x,0≤ basisMass c w x:=by
      intro x;unfold basisMass
      exact sum_nonneg (fun i _=>mul_nonneg (wn i) (by unfold pointMass;split_ifs <;> norm_num))
    obtain ⟨q,hq,E⟩:=gridMoments_realize hL (basisMass c w) pn mom
    have H:=gridCost_gap (by omega:0< L) z he q hq
    rw [E,basisMass_weighted_sum] at H
    have Z:∀i,gridCost z (c i)=0:=by intro i;unfold gridCost;rw [zero i,zero_div]
    simp_rw [Z,mul_zero,sum_const_zero] at H
    exact ⟨q,hq,by linarith⟩

#print axioms sharp_minimum_from_grid
end
end MathProofs.CorrelationGapBlockGridReduction
