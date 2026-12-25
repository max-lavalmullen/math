import MathProofs.CorrelationGapBlockRayClass
import MathProofs.CorrelationGapBlockSharpTVDefect
import MathProofs.CorrelationGapBlockStrictFinite051
import MathProofs.CorrelationGapBlockStrictFinite052
import MathProofs.CorrelationGapBlockStrictFinite053
import MathProofs.CorrelationGapBlockStrictFinite054
import MathProofs.CorrelationGapBlockStrictFinite055
import MathProofs.CorrelationGapBlockStrictFinite056
import MathProofs.CorrelationGapBlockStrictFinite057
import MathProofs.CorrelationGapBlockStrictFinite058
import MathProofs.CorrelationGapBlockStrictFinite059
import MathProofs.CorrelationGapBlockStrictFinite060
import MathProofs.CorrelationGapBlockStrictFinite061
import MathProofs.CorrelationGapBlockStrictFinite062
import MathProofs.CorrelationGapBlockNearestGroup04
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite051
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 51))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 51-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(51:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 51),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 51 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 51))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 51-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(51:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite051
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite052
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 52))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 52-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(52:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 52),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 52 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 52))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 52-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(52:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite052
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite053
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 53))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 53-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(53:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 53),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 53 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 53))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 53-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(53:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite053
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite054
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 54))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 54-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(54:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 54),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 54 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 54))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 54-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(54:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite054
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite055
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 55))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 55-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(55:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 55),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 55 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 55))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 55-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(55:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite055
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite056
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 56))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 56-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(56:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 56),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 56 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 56))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 56-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(56:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite056
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite057
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 57))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 57-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(57:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 57),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 57 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 57))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 57-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(57:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite057
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite058
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 58))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 58-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(58:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 58),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 58 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 58))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 58-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(58:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite058
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite059
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 59))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 59-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(59:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 59),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 59 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 59))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 59-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(59:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite059
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite060
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 60))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 60-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(60:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 60),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 60 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 60))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 60-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(60:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite060
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite061
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 61))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 61-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(61:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 61),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 61 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 61))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 61-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(61:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite061
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite062
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 62))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 62-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(62:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 62),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 62 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 62))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 62-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(62:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite062
