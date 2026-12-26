import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask00
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask01
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask02
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask03
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask04
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask05
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask06
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask07
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask08
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask09
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask10
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask11
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask12
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask13
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask14
import MathProofs.CorrelationGapBlockMinimumStabilityR0Mask15
import MathProofs.CorrelationGapBlockMinimumStabilityWinR0
import MathProofs.CorrelationGapBlockMinimumStabilityLiftR0
import MathProofs.CorrelationGapBlockMinimumStabilityUniform
namespace MathProofs.CorrelationGapBlockMinimumGrid.R0MinSharp
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0

theorem mask_certs (m:ℕ)(hm:3≤ m)(σ:Fin 4 → ℝ)(ss:∀i,σ i=1∨σ i= -1):
    ∃beta:ℝ,0≤ beta∧∀x:SortedGrid (3*m+0),(∀i,x≠ R0.point m (by omega) i) →
      minSignedReward (R0.point m (by omega)) (gridCoordinate (R0.point m (by omega))) σ x≤
      R0Coord.K m*minCost (R0.z m) x + beta*gridCoordinate (R0.point m (by omega)) x 0:=by
  have M:3≤ (m:ℝ):=by exact_mod_cast hm
  rcases ss 0 with S0|S0 <;> rcases ss 1 with S1|S1 <;> rcases ss 2 with S2|S2 <;> rcases ss 3 with S3|S3
  · have E:σ=R0Mask15.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask15.mask 0
        rw [S0]
        norm_num [R0Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask15.mask 1
        rw [S1]
        norm_num [R0Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask15.mask 2
        rw [S2]
        norm_num [R0Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask15.mask 3
        rw [S3]
        norm_num [R0Mask15.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask15.lambda m/2,by have H:=R0Mask15.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask15.mask (R0Mask15.lambda m) (fun x y z xy yz zL out=>R0Mask15.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask14.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask14.mask 0
        rw [S0]
        norm_num [R0Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask14.mask 1
        rw [S1]
        norm_num [R0Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask14.mask 2
        rw [S2]
        norm_num [R0Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask14.mask 3
        rw [S3]
        norm_num [R0Mask14.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask14.lambda m/2,by have H:=R0Mask14.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask14.mask (R0Mask14.lambda m) (fun x y z xy yz zL out=>R0Mask14.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask13.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask13.mask 0
        rw [S0]
        norm_num [R0Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask13.mask 1
        rw [S1]
        norm_num [R0Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask13.mask 2
        rw [S2]
        norm_num [R0Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask13.mask 3
        rw [S3]
        norm_num [R0Mask13.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask13.lambda m/2,by have H:=R0Mask13.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask13.mask (R0Mask13.lambda m) (fun x y z xy yz zL out=>R0Mask13.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask12.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask12.mask 0
        rw [S0]
        norm_num [R0Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask12.mask 1
        rw [S1]
        norm_num [R0Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask12.mask 2
        rw [S2]
        norm_num [R0Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask12.mask 3
        rw [S3]
        norm_num [R0Mask12.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask12.lambda m/2,by have H:=R0Mask12.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask12.mask (R0Mask12.lambda m) (fun x y z xy yz zL out=>R0Mask12.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask11.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask11.mask 0
        rw [S0]
        norm_num [R0Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask11.mask 1
        rw [S1]
        norm_num [R0Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask11.mask 2
        rw [S2]
        norm_num [R0Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask11.mask 3
        rw [S3]
        norm_num [R0Mask11.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask11.lambda m/2,by have H:=R0Mask11.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask11.mask (R0Mask11.lambda m) (fun x y z xy yz zL out=>R0Mask11.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask10.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask10.mask 0
        rw [S0]
        norm_num [R0Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask10.mask 1
        rw [S1]
        norm_num [R0Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask10.mask 2
        rw [S2]
        norm_num [R0Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask10.mask 3
        rw [S3]
        norm_num [R0Mask10.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask10.lambda m/2,by have H:=R0Mask10.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask10.mask (R0Mask10.lambda m) (fun x y z xy yz zL out=>R0Mask10.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask09.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask09.mask 0
        rw [S0]
        norm_num [R0Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask09.mask 1
        rw [S1]
        norm_num [R0Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask09.mask 2
        rw [S2]
        norm_num [R0Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask09.mask 3
        rw [S3]
        norm_num [R0Mask09.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask09.lambda m/2,by have H:=R0Mask09.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask09.mask (R0Mask09.lambda m) (fun x y z xy yz zL out=>R0Mask09.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask08.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask08.mask 0
        rw [S0]
        norm_num [R0Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask08.mask 1
        rw [S1]
        norm_num [R0Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask08.mask 2
        rw [S2]
        norm_num [R0Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask08.mask 3
        rw [S3]
        norm_num [R0Mask08.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask08.lambda m/2,by have H:=R0Mask08.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask08.mask (R0Mask08.lambda m) (fun x y z xy yz zL out=>R0Mask08.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask07.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask07.mask 0
        rw [S0]
        norm_num [R0Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask07.mask 1
        rw [S1]
        norm_num [R0Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask07.mask 2
        rw [S2]
        norm_num [R0Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask07.mask 3
        rw [S3]
        norm_num [R0Mask07.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask07.lambda m/2,by have H:=R0Mask07.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask07.mask (R0Mask07.lambda m) (fun x y z xy yz zL out=>R0Mask07.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask06.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask06.mask 0
        rw [S0]
        norm_num [R0Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask06.mask 1
        rw [S1]
        norm_num [R0Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask06.mask 2
        rw [S2]
        norm_num [R0Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask06.mask 3
        rw [S3]
        norm_num [R0Mask06.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask06.lambda m/2,by have H:=R0Mask06.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask06.mask (R0Mask06.lambda m) (fun x y z xy yz zL out=>R0Mask06.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask05.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask05.mask 0
        rw [S0]
        norm_num [R0Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask05.mask 1
        rw [S1]
        norm_num [R0Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask05.mask 2
        rw [S2]
        norm_num [R0Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask05.mask 3
        rw [S3]
        norm_num [R0Mask05.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask05.lambda m/2,by have H:=R0Mask05.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask05.mask (R0Mask05.lambda m) (fun x y z xy yz zL out=>R0Mask05.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask04.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask04.mask 0
        rw [S0]
        norm_num [R0Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask04.mask 1
        rw [S1]
        norm_num [R0Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask04.mask 2
        rw [S2]
        norm_num [R0Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask04.mask 3
        rw [S3]
        norm_num [R0Mask04.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask04.lambda m/2,by have H:=R0Mask04.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask04.mask (R0Mask04.lambda m) (fun x y z xy yz zL out=>R0Mask04.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask03.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask03.mask 0
        rw [S0]
        norm_num [R0Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask03.mask 1
        rw [S1]
        norm_num [R0Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask03.mask 2
        rw [S2]
        norm_num [R0Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask03.mask 3
        rw [S3]
        norm_num [R0Mask03.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask03.lambda m/2,by have H:=R0Mask03.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask03.mask (R0Mask03.lambda m) (fun x y z xy yz zL out=>R0Mask03.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask02.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask02.mask 0
        rw [S0]
        norm_num [R0Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask02.mask 1
        rw [S1]
        norm_num [R0Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask02.mask 2
        rw [S2]
        norm_num [R0Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask02.mask 3
        rw [S3]
        norm_num [R0Mask02.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask02.lambda m/2,by have H:=R0Mask02.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask02.mask (R0Mask02.lambda m) (fun x y z xy yz zL out=>R0Mask02.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask01.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask01.mask 0
        rw [S0]
        norm_num [R0Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask01.mask 1
        rw [S1]
        norm_num [R0Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask01.mask 2
        rw [S2]
        norm_num [R0Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask01.mask 3
        rw [S3]
        norm_num [R0Mask01.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask01.lambda m/2,by have H:=R0Mask01.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask01.mask (R0Mask01.lambda m) (fun x y z xy yz zL out=>R0Mask01.signed_bound m x y z hm xy yz zL out)
  · have E:σ=R0Mask00.mask:=by
      funext i
      fin_cases i
      · change σ 0=R0Mask00.mask 0
        rw [S0]
        norm_num [R0Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 1=R0Mask00.mask 1
        rw [S1]
        norm_num [R0Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 2=R0Mask00.mask 2
        rw [S2]
        norm_num [R0Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
      · change σ 3=R0Mask00.mask 3
        rw [S3]
        norm_num [R0Mask00.mask,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> rfl
    rw [E]
    refine ⟨R0Mask00.lambda m/2,by have H:=R0Mask00.lambda_nn m M;positivity,?_⟩
    exact R0Lift.signed_lift m hm R0Mask00.mask (R0Mask00.lambda m) (fun x y z xy yz zL out=>R0Mask00.signed_bound m x y z hm xy yz zL out)

theorem sharp (m:ℕ)(hm:3≤ m):
    (∀q:Law (Ground 3 (3*m+0)),IsPI q (fun _=>1/3) →
        tvDistance (gridProb q) (basisMass (R0.point m (by omega)) (R0.weight m))≤
        R0Coord.K m*(expect q coverage-sharpMinValue (3*m+0)))∧
    ∃q:Law (Ground 3 (3*m+0)),IsPI q (fun _=>1/3)∧0 < expect q coverage-sharpMinValue (3*m+0)∧
        tvDistance (gridProb q) (basisMass (R0.point m (by omega)) (R0.weight m))=
        R0Coord.K m*(expect q coverage-sharpMinValue (3*m+0)):=by
  have Hm:2≤ m:=by omega
  have M:2≤ (m:ℝ):=by exact_mod_cast Hm
  have WM:∑i,R0.weight m i=1:=by
    have H:=R0.moments m Hm 0
    rw [basisMass_weighted_sum] at H
    simpa [gridFeature,momentVector] using H
  have Z (i:Fin 4):minCost (R0.z m) (R0.point m Hm i)=0:=by
    unfold minCost gridCost
    rw [R0.contact_zero m Hm i,zero_div,neg_zero]
  apply sharp_min_basis_stability (by omega) (R0.z m) (by norm_num [R0.z]) (R0Coord.opt_eq m Hm)
    (R0.point m Hm) (R0.point_inj m Hm) (R0.point_det_pos m Hm).ne' (R0.weight m)
    (R0.weight_nonneg m M) WM (basis_moments_vec _ _ (R0.moments m Hm)) Z (R0Coord.K m)
    _ (R0Win.witness m hm) (R0Win.witness_out m hm) (R0Win.cost_pos m hm) (R0Win.zero_weight_ok m hm) (R0Win.winner_eq m hm)
  intro p pn H
  have w0:R0.weight m 0=0:=by simp [R0.weight,R0.massnum]
  exact min_signed_global_bound (R0.point m Hm) (R0.point_inj m Hm) (gridCoordinate (R0.point m Hm)) p (R0.weight m) pn
    (gridCoordinate_basis _ (R0.point_det_pos m Hm).ne') H (minCost (R0.z m)) Z 0 w0 (R0Coord.K m) (mask_certs m hm)
#print axioms mask_certs
#print axioms sharp
end
end MathProofs.CorrelationGapBlockMinimumGrid.R0MinSharp
