import MathProofs.CorrelationGapBlockRayClass
import MathProofs.CorrelationGapBlockSharpTVDefect
import MathProofs.CorrelationGapBlockStrictFinite063
import MathProofs.CorrelationGapBlockStrictFinite064
import MathProofs.CorrelationGapBlockStrictFinite065
import MathProofs.CorrelationGapBlockStrictFinite066
import MathProofs.CorrelationGapBlockStrictFinite067
import MathProofs.CorrelationGapBlockStrictFinite068
import MathProofs.CorrelationGapBlockStrictFinite069
import MathProofs.CorrelationGapBlockStrictFinite070
import MathProofs.CorrelationGapBlockStrictFinite071
import MathProofs.CorrelationGapBlockStrictFinite083
import MathProofs.CorrelationGapBlockStrictFinite104
import MathProofs.CorrelationGapBlockStrictFinite125
import MathProofs.CorrelationGapBlockNearestGroup05
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite063
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 63))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 63-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(63:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 63),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 63 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 63))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 63-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(63:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite063
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite064
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 64))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 64-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(64:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 64),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 64 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 64))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 64-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(64:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite064
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite065
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 65))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 65-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(65:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 65),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 65 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 65))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 65-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(65:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite065
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite066
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 66))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 66-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(66:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 66),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 66 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 66))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 66-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(66:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite066
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite067
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 67))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 67-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(67:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 67),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 67 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 67))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 67-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(67:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite067
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite068
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 68))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 68-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(68:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 68),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 68 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 68))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 68-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(68:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite068
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite069
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 69))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 69-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(69:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 69),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 69 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 69))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 69-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(69:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite069
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite070
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 70))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 70-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(70:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 70),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 70 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 70))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 70-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(70:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite070
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite071
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 71))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 71-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(71:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 71),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 71 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 71))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 71-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(71:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite071
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite083
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 83))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 83-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(83:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 83),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 83 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 83))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 83-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(83:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite083
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 104))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 104-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(104:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 104),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 104 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 104))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 104-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(104:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite104
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 125))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 125-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(125:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 125),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 125 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 125))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 125-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(125:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
