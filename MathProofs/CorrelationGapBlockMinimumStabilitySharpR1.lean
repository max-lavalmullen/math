import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask00
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask01
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask02
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask03
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask04
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask05
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask06
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask07
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask08
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask09
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask10
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask11
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask12
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask13
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask14
import MathProofs.CorrelationGapBlockMinimumStabilityR1Mask15
import MathProofs.CorrelationGapBlockMinimumStabilityWinR1
import MathProofs.CorrelationGapBlockMinimumStabilityLiftR1
import MathProofs.CorrelationGapBlockMinimumStabilityUniform
namespace MathProofs.CorrelationGapBlockMinimumGrid.R1MinSharp
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem mask_certs (m:ℕ)(hm:2≤ m)(σ:Fin 4 → ℝ)(ss:∀i,σ i=1∨σ i= -1):
    ∀x:SortedGrid (3*m+1),(∀i,x≠ R1.point m (by omega) i) →
      minSignedReward (R1.point m (by omega)) (gridCoordinate (R1.point m (by omega))) σ x≤
      R1Coord.K m*minCost (R1.z m) x:=by
  have M:2≤ (m:ℝ):=by exact_mod_cast hm
  rcases ss 0 with S0|S0 <;> rcases ss 1 with S1|S1 <;> rcases ss 2 with S2|S2 <;> rcases ss 3 with S3|S3
  · have E:σ=R1Mask15.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask15.mask 0
        rw [S0]
        norm_num [R1Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask15.mask 1
        rw [S1]
        norm_num [R1Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask15.mask 2
        rw [S2]
        norm_num [R1Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask15.mask 3
        rw [S3]
        norm_num [R1Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask15.mask (R1Mask15.lambda m) (fun x y z xy yz zL out=>R1Mask15.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask15.lambda,R1Mask15.lambdaNum,R1Mask15.lambdaDen] using H
  · have E:σ=R1Mask14.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask14.mask 0
        rw [S0]
        norm_num [R1Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask14.mask 1
        rw [S1]
        norm_num [R1Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask14.mask 2
        rw [S2]
        norm_num [R1Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask14.mask 3
        rw [S3]
        norm_num [R1Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask14.mask (R1Mask14.lambda m) (fun x y z xy yz zL out=>R1Mask14.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask14.lambda,R1Mask14.lambdaNum,R1Mask14.lambdaDen] using H
  · have E:σ=R1Mask13.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask13.mask 0
        rw [S0]
        norm_num [R1Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask13.mask 1
        rw [S1]
        norm_num [R1Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask13.mask 2
        rw [S2]
        norm_num [R1Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask13.mask 3
        rw [S3]
        norm_num [R1Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask13.mask (R1Mask13.lambda m) (fun x y z xy yz zL out=>R1Mask13.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask13.lambda,R1Mask13.lambdaNum,R1Mask13.lambdaDen] using H
  · have E:σ=R1Mask12.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask12.mask 0
        rw [S0]
        norm_num [R1Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask12.mask 1
        rw [S1]
        norm_num [R1Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask12.mask 2
        rw [S2]
        norm_num [R1Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask12.mask 3
        rw [S3]
        norm_num [R1Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask12.mask (R1Mask12.lambda m) (fun x y z xy yz zL out=>R1Mask12.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask12.lambda,R1Mask12.lambdaNum,R1Mask12.lambdaDen] using H
  · have E:σ=R1Mask11.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask11.mask 0
        rw [S0]
        norm_num [R1Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask11.mask 1
        rw [S1]
        norm_num [R1Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask11.mask 2
        rw [S2]
        norm_num [R1Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask11.mask 3
        rw [S3]
        norm_num [R1Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask11.mask (R1Mask11.lambda m) (fun x y z xy yz zL out=>R1Mask11.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask11.lambda,R1Mask11.lambdaNum,R1Mask11.lambdaDen] using H
  · have E:σ=R1Mask10.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask10.mask 0
        rw [S0]
        norm_num [R1Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask10.mask 1
        rw [S1]
        norm_num [R1Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask10.mask 2
        rw [S2]
        norm_num [R1Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask10.mask 3
        rw [S3]
        norm_num [R1Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask10.mask (R1Mask10.lambda m) (fun x y z xy yz zL out=>R1Mask10.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask10.lambda,R1Mask10.lambdaNum,R1Mask10.lambdaDen] using H
  · have E:σ=R1Mask09.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask09.mask 0
        rw [S0]
        norm_num [R1Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask09.mask 1
        rw [S1]
        norm_num [R1Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask09.mask 2
        rw [S2]
        norm_num [R1Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask09.mask 3
        rw [S3]
        norm_num [R1Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask09.mask (R1Mask09.lambda m) (fun x y z xy yz zL out=>R1Mask09.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask09.lambda,R1Mask09.lambdaNum,R1Mask09.lambdaDen] using H
  · have E:σ=R1Mask08.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask08.mask 0
        rw [S0]
        norm_num [R1Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask08.mask 1
        rw [S1]
        norm_num [R1Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask08.mask 2
        rw [S2]
        norm_num [R1Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask08.mask 3
        rw [S3]
        norm_num [R1Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask08.mask (R1Mask08.lambda m) (fun x y z xy yz zL out=>R1Mask08.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask08.lambda,R1Mask08.lambdaNum,R1Mask08.lambdaDen] using H
  · have E:σ=R1Mask07.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask07.mask 0
        rw [S0]
        norm_num [R1Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask07.mask 1
        rw [S1]
        norm_num [R1Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask07.mask 2
        rw [S2]
        norm_num [R1Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask07.mask 3
        rw [S3]
        norm_num [R1Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask07.mask (R1Mask07.lambda m) (fun x y z xy yz zL out=>R1Mask07.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask07.lambda,R1Mask07.lambdaNum,R1Mask07.lambdaDen] using H
  · have E:σ=R1Mask06.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask06.mask 0
        rw [S0]
        norm_num [R1Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask06.mask 1
        rw [S1]
        norm_num [R1Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask06.mask 2
        rw [S2]
        norm_num [R1Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask06.mask 3
        rw [S3]
        norm_num [R1Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask06.mask (R1Mask06.lambda m) (fun x y z xy yz zL out=>R1Mask06.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask06.lambda,R1Mask06.lambdaNum,R1Mask06.lambdaDen] using H
  · have E:σ=R1Mask05.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask05.mask 0
        rw [S0]
        norm_num [R1Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask05.mask 1
        rw [S1]
        norm_num [R1Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask05.mask 2
        rw [S2]
        norm_num [R1Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask05.mask 3
        rw [S3]
        norm_num [R1Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask05.mask (R1Mask05.lambda m) (fun x y z xy yz zL out=>R1Mask05.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask05.lambda,R1Mask05.lambdaNum,R1Mask05.lambdaDen] using H
  · have E:σ=R1Mask04.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask04.mask 0
        rw [S0]
        norm_num [R1Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask04.mask 1
        rw [S1]
        norm_num [R1Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask04.mask 2
        rw [S2]
        norm_num [R1Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask04.mask 3
        rw [S3]
        norm_num [R1Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask04.mask (R1Mask04.lambda m) (fun x y z xy yz zL out=>R1Mask04.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask04.lambda,R1Mask04.lambdaNum,R1Mask04.lambdaDen] using H
  · have E:σ=R1Mask03.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask03.mask 0
        rw [S0]
        norm_num [R1Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask03.mask 1
        rw [S1]
        norm_num [R1Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask03.mask 2
        rw [S2]
        norm_num [R1Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask03.mask 3
        rw [S3]
        norm_num [R1Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask03.mask (R1Mask03.lambda m) (fun x y z xy yz zL out=>R1Mask03.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask03.lambda,R1Mask03.lambdaNum,R1Mask03.lambdaDen] using H
  · have E:σ=R1Mask02.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask02.mask 0
        rw [S0]
        norm_num [R1Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask02.mask 1
        rw [S1]
        norm_num [R1Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask02.mask 2
        rw [S2]
        norm_num [R1Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask02.mask 3
        rw [S3]
        norm_num [R1Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask02.mask (R1Mask02.lambda m) (fun x y z xy yz zL out=>R1Mask02.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask02.lambda,R1Mask02.lambdaNum,R1Mask02.lambdaDen] using H
  · have E:σ=R1Mask01.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask01.mask 0
        rw [S0]
        norm_num [R1Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask01.mask 1
        rw [S1]
        norm_num [R1Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask01.mask 2
        rw [S2]
        norm_num [R1Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask01.mask 3
        rw [S3]
        norm_num [R1Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask01.mask (R1Mask01.lambda m) (fun x y z xy yz zL out=>R1Mask01.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask01.lambda,R1Mask01.lambdaNum,R1Mask01.lambdaDen] using H
  · have E:σ=R1Mask00.mask:=by
      funext i
      fin_cases i
      · change σ 0=R1Mask00.mask 0
        rw [S0]
        norm_num [R1Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R1Mask00.mask 1
        rw [S1]
        norm_num [R1Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R1Mask00.mask 2
        rw [S2]
        norm_num [R1Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R1Mask00.mask 3
        rw [S3]
        norm_num [R1Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R1Lift.signed_lift m hm R1Mask00.mask (R1Mask00.lambda m) (fun x y z xy yz zL out=>R1Mask00.signed_bound m x y z hm xy yz zL out) x out
    simpa [R1Mask00.lambda,R1Mask00.lambdaNum,R1Mask00.lambdaDen] using H

theorem sharp (m:ℕ)(hm:2≤ m):
    (∀q:Law (Ground 3 (3*m+1)),IsPI q (fun _=>1/3) →
        tvDistance (gridProb q) (basisMass (R1.point m (by omega)) (R1.weight m))≤
        R1Coord.K m*(expect q coverage-sharpMinValue (3*m+1)))∧
    ∃q:Law (Ground 3 (3*m+1)),IsPI q (fun _=>1/3)∧0 < expect q coverage-sharpMinValue (3*m+1)∧
        tvDistance (gridProb q) (basisMass (R1.point m (by omega)) (R1.weight m))=
        R1Coord.K m*(expect q coverage-sharpMinValue (3*m+1)):=by
  have Hm:2≤ m:=by omega
  have M:2≤ (m:ℝ):=by exact_mod_cast Hm
  have WM:∑i,R1.weight m i=1:=by
    have H:=R1.moments m Hm 0
    rw [basisMass_weighted_sum] at H
    simpa [gridFeature,momentVector] using H
  have Z (i:Fin 4):minCost (R1.z m) (R1.point m Hm i)=0:=by
    unfold minCost gridCost
    rw [R1.contact_zero m Hm i,zero_div,neg_zero]
  apply sharp_min_basis_stability (by omega) (R1.z m) (by norm_num [R1.z]) (R1Coord.opt_eq m Hm)
    (R1.point m Hm) (R1.point_inj m Hm) (R1.point_det_pos m Hm).ne' (R1.weight m)
    (R1.weight_nonneg m M) WM (basis_moments_vec _ _ (R1.moments m Hm)) Z (R1Coord.K m)
    _ (R1Win.witness m hm) (R1Win.witness_out m hm) (R1Win.cost_pos m hm) (R1Win.zero_weight_ok m hm) (R1Win.winner_eq m hm)
  intro p pn H
  exact min_signed_uniform_bound (R1.point m Hm) (R1.point_inj m Hm) (gridCoordinate (R1.point m Hm)) p (R1.weight m) pn
    (gridCoordinate_basis _ (R1.point_det_pos m Hm).ne') H (minCost (R1.z m)) Z (R1Coord.K m) (mask_certs m hm)
#print axioms mask_certs
#print axioms sharp
end
end MathProofs.CorrelationGapBlockMinimumGrid.R1MinSharp
