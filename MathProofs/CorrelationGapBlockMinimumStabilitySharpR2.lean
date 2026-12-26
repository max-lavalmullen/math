import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask00
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask01
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask02
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask03
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask04
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask05
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask06
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask07
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask08
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask09
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask10
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask11
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask12
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask13
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask14
import MathProofs.CorrelationGapBlockMinimumStabilityR2Mask15
import MathProofs.CorrelationGapBlockMinimumStabilityWinR2
import MathProofs.CorrelationGapBlockMinimumStabilityLiftR2
import MathProofs.CorrelationGapBlockMinimumStabilityUniform
namespace MathProofs.CorrelationGapBlockMinimumGrid.R2MinSharp
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem mask_certs (m:ℕ)(hm:9≤ m)(σ:Fin 4 → ℝ)(ss:∀i,σ i=1∨σ i= -1):
    ∀x:SortedGrid (3*m+2),(∀i,x≠ R2.point m (by omega) i) →
      minSignedReward (R2.point m (by omega)) (gridCoordinate (R2.point m (by omega))) σ x≤
      R2Coord.K m*minCost (R2.z m) x:=by
  have M:9≤ (m:ℝ):=by exact_mod_cast hm
  rcases ss 0 with S0|S0 <;> rcases ss 1 with S1|S1 <;> rcases ss 2 with S2|S2 <;> rcases ss 3 with S3|S3
  · have E:σ=R2Mask15.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask15.mask 0
        rw [S0]
        norm_num [R2Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask15.mask 1
        rw [S1]
        norm_num [R2Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask15.mask 2
        rw [S2]
        norm_num [R2Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask15.mask 3
        rw [S3]
        norm_num [R2Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask15.mask (R2Mask15.lambda m) (fun x y z xy yz zL out=>R2Mask15.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask15.lambda,R2Mask15.lambdaNum,R2Mask15.lambdaDen] using H
  · have E:σ=R2Mask14.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask14.mask 0
        rw [S0]
        norm_num [R2Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask14.mask 1
        rw [S1]
        norm_num [R2Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask14.mask 2
        rw [S2]
        norm_num [R2Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask14.mask 3
        rw [S3]
        norm_num [R2Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask14.mask (R2Mask14.lambda m) (fun x y z xy yz zL out=>R2Mask14.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask14.lambda,R2Mask14.lambdaNum,R2Mask14.lambdaDen] using H
  · have E:σ=R2Mask13.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask13.mask 0
        rw [S0]
        norm_num [R2Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask13.mask 1
        rw [S1]
        norm_num [R2Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask13.mask 2
        rw [S2]
        norm_num [R2Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask13.mask 3
        rw [S3]
        norm_num [R2Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask13.mask (R2Mask13.lambda m) (fun x y z xy yz zL out=>R2Mask13.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask13.lambda,R2Mask13.lambdaNum,R2Mask13.lambdaDen] using H
  · have E:σ=R2Mask12.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask12.mask 0
        rw [S0]
        norm_num [R2Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask12.mask 1
        rw [S1]
        norm_num [R2Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask12.mask 2
        rw [S2]
        norm_num [R2Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask12.mask 3
        rw [S3]
        norm_num [R2Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask12.mask (R2Mask12.lambda m) (fun x y z xy yz zL out=>R2Mask12.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask12.lambda,R2Mask12.lambdaNum,R2Mask12.lambdaDen] using H
  · have E:σ=R2Mask11.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask11.mask 0
        rw [S0]
        norm_num [R2Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask11.mask 1
        rw [S1]
        norm_num [R2Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask11.mask 2
        rw [S2]
        norm_num [R2Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask11.mask 3
        rw [S3]
        norm_num [R2Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask11.mask (R2Mask11.lambda m) (fun x y z xy yz zL out=>R2Mask11.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask11.lambda,R2Mask11.lambdaNum,R2Mask11.lambdaDen] using H
  · have E:σ=R2Mask10.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask10.mask 0
        rw [S0]
        norm_num [R2Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask10.mask 1
        rw [S1]
        norm_num [R2Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask10.mask 2
        rw [S2]
        norm_num [R2Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask10.mask 3
        rw [S3]
        norm_num [R2Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask10.mask (R2Mask10.lambda m) (fun x y z xy yz zL out=>R2Mask10.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask10.lambda,R2Mask10.lambdaNum,R2Mask10.lambdaDen] using H
  · have E:σ=R2Mask09.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask09.mask 0
        rw [S0]
        norm_num [R2Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask09.mask 1
        rw [S1]
        norm_num [R2Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask09.mask 2
        rw [S2]
        norm_num [R2Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask09.mask 3
        rw [S3]
        norm_num [R2Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask09.mask (R2Mask09.lambda m) (fun x y z xy yz zL out=>R2Mask09.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask09.lambda,R2Mask09.lambdaNum,R2Mask09.lambdaDen] using H
  · have E:σ=R2Mask08.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask08.mask 0
        rw [S0]
        norm_num [R2Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask08.mask 1
        rw [S1]
        norm_num [R2Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask08.mask 2
        rw [S2]
        norm_num [R2Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask08.mask 3
        rw [S3]
        norm_num [R2Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask08.mask (R2Mask08.lambda m) (fun x y z xy yz zL out=>R2Mask08.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask08.lambda,R2Mask08.lambdaNum,R2Mask08.lambdaDen] using H
  · have E:σ=R2Mask07.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask07.mask 0
        rw [S0]
        norm_num [R2Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask07.mask 1
        rw [S1]
        norm_num [R2Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask07.mask 2
        rw [S2]
        norm_num [R2Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask07.mask 3
        rw [S3]
        norm_num [R2Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask07.mask (R2Mask07.lambda m) (fun x y z xy yz zL out=>R2Mask07.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask07.lambda,R2Mask07.lambdaNum,R2Mask07.lambdaDen] using H
  · have E:σ=R2Mask06.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask06.mask 0
        rw [S0]
        norm_num [R2Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask06.mask 1
        rw [S1]
        norm_num [R2Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask06.mask 2
        rw [S2]
        norm_num [R2Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask06.mask 3
        rw [S3]
        norm_num [R2Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask06.mask (R2Mask06.lambda m) (fun x y z xy yz zL out=>R2Mask06.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask06.lambda,R2Mask06.lambdaNum,R2Mask06.lambdaDen] using H
  · have E:σ=R2Mask05.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask05.mask 0
        rw [S0]
        norm_num [R2Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask05.mask 1
        rw [S1]
        norm_num [R2Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask05.mask 2
        rw [S2]
        norm_num [R2Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask05.mask 3
        rw [S3]
        norm_num [R2Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask05.mask (R2Mask05.lambda m) (fun x y z xy yz zL out=>R2Mask05.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask05.lambda,R2Mask05.lambdaNum,R2Mask05.lambdaDen] using H
  · have E:σ=R2Mask04.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask04.mask 0
        rw [S0]
        norm_num [R2Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask04.mask 1
        rw [S1]
        norm_num [R2Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask04.mask 2
        rw [S2]
        norm_num [R2Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask04.mask 3
        rw [S3]
        norm_num [R2Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask04.mask (R2Mask04.lambda m) (fun x y z xy yz zL out=>R2Mask04.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask04.lambda,R2Mask04.lambdaNum,R2Mask04.lambdaDen] using H
  · have E:σ=R2Mask03.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask03.mask 0
        rw [S0]
        norm_num [R2Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask03.mask 1
        rw [S1]
        norm_num [R2Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask03.mask 2
        rw [S2]
        norm_num [R2Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask03.mask 3
        rw [S3]
        norm_num [R2Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask03.mask (R2Mask03.lambda m) (fun x y z xy yz zL out=>R2Mask03.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask03.lambda,R2Mask03.lambdaNum,R2Mask03.lambdaDen] using H
  · have E:σ=R2Mask02.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask02.mask 0
        rw [S0]
        norm_num [R2Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask02.mask 1
        rw [S1]
        norm_num [R2Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask02.mask 2
        rw [S2]
        norm_num [R2Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask02.mask 3
        rw [S3]
        norm_num [R2Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask02.mask (R2Mask02.lambda m) (fun x y z xy yz zL out=>R2Mask02.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask02.lambda,R2Mask02.lambdaNum,R2Mask02.lambdaDen] using H
  · have E:σ=R2Mask01.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask01.mask 0
        rw [S0]
        norm_num [R2Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask01.mask 1
        rw [S1]
        norm_num [R2Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask01.mask 2
        rw [S2]
        norm_num [R2Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask01.mask 3
        rw [S3]
        norm_num [R2Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask01.mask (R2Mask01.lambda m) (fun x y z xy yz zL out=>R2Mask01.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask01.lambda,R2Mask01.lambdaNum,R2Mask01.lambdaDen] using H
  · have E:σ=R2Mask00.mask:=by
      funext i
      fin_cases i
      · change σ 0=R2Mask00.mask 0
        rw [S0]
        norm_num [R2Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R2Mask00.mask 1
        rw [S1]
        norm_num [R2Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R2Mask00.mask 2
        rw [S2]
        norm_num [R2Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R2Mask00.mask 3
        rw [S3]
        norm_num [R2Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    intro x out
    have H:=R2Lift.signed_lift m hm R2Mask00.mask (R2Mask00.lambda m) (fun x y z xy yz zL out=>R2Mask00.signed_bound m x y z hm xy yz zL out) x out
    simpa [R2Mask00.lambda,R2Mask00.lambdaNum,R2Mask00.lambdaDen] using H

theorem sharp (m:ℕ)(hm:9≤ m):
    (∀q:Law (Ground 3 (3*m+2)),IsPI q (fun _=>1/3) →
        tvDistance (gridProb q) (basisMass (R2.point m (by omega)) (R2.weight m))≤
        R2Coord.K m*(expect q coverage-sharpMinValue (3*m+2)))∧
    ∃q:Law (Ground 3 (3*m+2)),IsPI q (fun _=>1/3)∧0 < expect q coverage-sharpMinValue (3*m+2)∧
        tvDistance (gridProb q) (basisMass (R2.point m (by omega)) (R2.weight m))=
        R2Coord.K m*(expect q coverage-sharpMinValue (3*m+2)):=by
  have Hm:2≤ m:=by omega
  have M:2≤ (m:ℝ):=by exact_mod_cast Hm
  have WM:∑i,R2.weight m i=1:=by
    have H:=R2.moments m Hm 0
    rw [basisMass_weighted_sum] at H
    simpa [gridFeature,momentVector] using H
  have Z (i:Fin 4):minCost (R2.z m) (R2.point m Hm i)=0:=by
    unfold minCost gridCost
    rw [R2.contact_zero m Hm i,zero_div,neg_zero]
  apply sharp_min_basis_stability (by omega) (R2.z m) (by norm_num [R2.z]) (R2Coord.opt_eq m Hm)
    (R2.point m Hm) (R2.point_inj m Hm) (R2.point_det_pos m Hm).ne' (R2.weight m)
    (R2.weight_nonneg m M) WM (basis_moments_vec _ _ (R2.moments m Hm)) Z (R2Coord.K m)
    _ (R2Win.witness m hm) (R2Win.witness_out m hm) (R2Win.cost_pos m hm) (R2Win.zero_weight_ok m hm) (R2Win.winner_eq m hm)
  intro p pn H
  exact min_signed_uniform_bound (R2.point m Hm) (R2.point_inj m Hm) (gridCoordinate (R2.point m Hm)) p (R2.weight m) pn
    (gridCoordinate_basis _ (R2.point_det_pos m Hm).ne') H (minCost (R2.z m)) Z (R2Coord.K m) (mask_certs m hm)
#print axioms mask_certs
#print axioms sharp
end
end MathProofs.CorrelationGapBlockMinimumGrid.R2MinSharp
