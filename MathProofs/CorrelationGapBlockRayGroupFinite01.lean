import MathProofs.CorrelationGapBlockRayClass
import MathProofs.CorrelationGapBlockSharpTVDefect
import MathProofs.CorrelationGapBlockStrictFinite015
import MathProofs.CorrelationGapBlockStrictFinite016
import MathProofs.CorrelationGapBlockStrictFinite017
import MathProofs.CorrelationGapBlockStrictFinite018
import MathProofs.CorrelationGapBlockStrictFinite019
import MathProofs.CorrelationGapBlockStrictFinite020
import MathProofs.CorrelationGapBlockStrictFinite021
import MathProofs.CorrelationGapBlockStrictFinite022
import MathProofs.CorrelationGapBlockStrictFinite023
import MathProofs.CorrelationGapBlockStrictFinite024
import MathProofs.CorrelationGapBlockStrictFinite025
import MathProofs.CorrelationGapBlockStrictFinite026
import MathProofs.CorrelationGapBlockNearestGroup01
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite015
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 15))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 15-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(15:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 15),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 15 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 15))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 15-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(15:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite015
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite016
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 16))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 16-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(16:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 16),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 16 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 16))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 16-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(16:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite016
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite017
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 17))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 17-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(17:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 17),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 17 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 17))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 17-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(17:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite017
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite018
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 18))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 18-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(18:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 18),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 18 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 18))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 18-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(18:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite018
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite019
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 19))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 19-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(19:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 19),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 19 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 19))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 19-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(19:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite019
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite020
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 20))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 20-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(20:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 20),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 20 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 20))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 20-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(20:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite020
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite021
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 21))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 21-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(21:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 21),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 21 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 21))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 21-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(21:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite021
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite022
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 22))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 22-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(22:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 22),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 22 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 22))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 22-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(22:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite022
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite023
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 23))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 23-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(23:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 23),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 23 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 23))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 23-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(23:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite023
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite024
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 24))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 24-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(24:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 24),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 24 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 24))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 24-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(24:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite024
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite025
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 25))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 25-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(25:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 25),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 25 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 25))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 25-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(25:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite025
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite026
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 26))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 26-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(26:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 26),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 26 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 26))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 26-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(26:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite026
