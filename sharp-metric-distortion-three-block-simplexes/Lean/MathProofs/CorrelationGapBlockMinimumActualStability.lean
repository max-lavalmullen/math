import MathProofs.CorrelationGapBlockMinimumRigidityAll
import MathProofs.CorrelationGapBlockMinimumStabilityCore
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

def minCost {L:ℕ}(z:Coeff)(x:SortedGrid L):ℝ:=-gridCost z x

theorem minCost_gap {L:ℕ}(hL:0 < L)(z:Coeff)(he:0 < z.e)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3)):
    ∑x,gridProb q x*minCost z x=expect q coverage-exactGridValue L z:=by
  unfold minCost
  simp_rw [mul_neg, sum_neg_distrib,gridCost_gap hL z he q hq]
  ring

theorem sharp_min_basis_stability {L:ℕ}(hL:1 < L)(z:Coeff)(he:0 < z.e)
    (opt:sharpMinValue L=exactGridValue L z)
    (c:Fin 4 → SortedGrid L)(inj:Function.Injective c)(hdet:(gridMatrix c).det≠ 0)
    (w:Fin 4 → ℝ)(wp:∀i,0≤ w i)(wm:∑i,w i=1)
    (W:Matrix.vecMul w (gridMatrix c)=momentVector L)
    (Z:∀i,minCost z (c i)=0)
    (K:ℝ)
    (upper:∀p:SortedGrid L → ℝ,(∀x,0≤ p x) → 
        (∀i,w i=∑x,p x*gridCoordinate c x i) → 
        tvDistance p (basisMass c w)≤K*(∑x,p x*minCost z x))
    (v:SortedGrid L)(out:∀i,v≠ c i)(vp:0 < minCost z v)
    (wz:∀i,w i=0 → gridCoordinate c v i≤ 0)
    (winner:(1+∑i,|gridCoordinate c v i|)/2=K*minCost z v):
    (∀q:Law (Ground 3 L),IsPI q (fun _=>1/3) → 
      tvDistance (gridProb q) (basisMass c w)≤K*(expect q coverage-sharpMinValue L)) ∧
    ∃q:Law (Ground 3 L),IsPI q (fun _=>1/3)∧0 < expect q coverage-sharpMinValue L∧
      tvDistance (gridProb q) (basisMass c w)=K*(expect q coverage-sharpMinValue L):=by
  have Lp:0 < L:=by omega
  have A:=gridCoordinate_basis c hdet
  constructor
  · intro q hq
    have H:∀i,w i=∑x,gridProb q x*gridCoordinate c x i:=
      (grid_coordinate_moment_relation c hdet (gridProb q) w W).mp (gridProb_has_moments Lp q hq)
    have D:=upper (gridProb q) (gridProb_nonneg q hq) H
    rw [minCost_gap Lp z he q hq,←opt] at D
    exact D
  · obtain ⟨t,ht,hn,hm,H,HC,TV⟩:=sharp_direction_attained_weak c inj w (gridCoordinate c) v (minCost z)
      out wp wz wm (gridCoordinate_sum c hdet v) A Z
    let p:=perturbMass c w (gridCoordinate c) v t
    have M:GridMoments p:=(grid_coordinate_moment_relation c hdet p w W).mpr (fun i=>(H i).symm)
    obtain ⟨q,hq,E⟩:=gridMoments_realize hL p hn M
    have C:=minCost_gap Lp z he q hq
    rw [E,←opt] at C
    change (∑x,p x*minCost z x)=_ at HC
    rw [HC] at C
    refine ⟨q,hq,by rw [←C];exact mul_pos ht vp,?_⟩
    rw [E,←C]
    change tvDistance p (basisMass c w)=_ at TV
    rw [TV]
    linarith only [congrArg (fun x:ℝ=>t*x) winner]

theorem basis_moments_vec {L:ℕ}(c:Fin 4 → SortedGrid L)(w:Fin 4 → ℝ)
    (H:GridMoments (basisMass c w)):Matrix.vecMul w (gridMatrix c)=momentVector L:=by
  funext j
  have V:=H j
  rw [basisMass_weighted_sum] at V
  exact V

#print axioms minCost_gap
#print axioms sharp_min_basis_stability
#print axioms basis_moments_vec
end
end MathProofs.CorrelationGapBlockGridReduction
