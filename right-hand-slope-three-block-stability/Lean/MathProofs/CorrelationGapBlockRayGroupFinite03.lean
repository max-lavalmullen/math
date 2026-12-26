import MathProofs.CorrelationGapBlockRayClass
import MathProofs.CorrelationGapBlockSharpTVDefect
import MathProofs.CorrelationGapBlockStrictFinite039
import MathProofs.CorrelationGapBlockStrictFinite040
import MathProofs.CorrelationGapBlockStrictFinite041
import MathProofs.CorrelationGapBlockStrictFinite042
import MathProofs.CorrelationGapBlockStrictFinite043
import MathProofs.CorrelationGapBlockStrictFinite044
import MathProofs.CorrelationGapBlockStrictFinite045
import MathProofs.CorrelationGapBlockStrictFinite046
import MathProofs.CorrelationGapBlockStrictFinite047
import MathProofs.CorrelationGapBlockStrictFinite048
import MathProofs.CorrelationGapBlockStrictFinite049
import MathProofs.CorrelationGapBlockStrictFinite050
import MathProofs.CorrelationGapBlockNearestGroup03
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite039
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 39))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 39-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(39:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 39),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 39 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 39))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 39-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(39:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite039
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite040
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 40))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 40-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(40:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 40),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 40 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 40))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 40-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(40:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite040
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite041
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 41))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 41-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(41:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 41),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 41 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 41))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 41-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(41:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite041
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite042
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 42))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 42-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(42:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 42),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 42 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 42))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 42-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(42:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite042
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite043
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 43))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 43-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(43:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 43),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 43 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 43))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 43-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(43:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite043
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite044
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 44))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 44-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(44:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 44),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 44 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 44))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 44-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(44:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite044
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite045
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 45))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 45-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(45:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 45),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 45 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 45))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 45-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(45:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite045
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite046
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 46))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 46-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(46:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 46),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 46 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 46))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 46-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(46:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite046
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite047
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 47))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 47-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(47:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 47),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 47 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 47))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 47-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(47:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite047
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite048
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 48))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 48-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(48:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 48),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 48 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 48))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 48-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(48:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite048
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite049
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 49))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 49-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(49:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 49),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 49 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 49))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 49-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(49:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite049
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite050
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 50))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 50-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(50:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 50),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 50 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 50))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 50-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(50:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite050
