import MathProofs.CorrelationGapBlockRayClass
import MathProofs.CorrelationGapBlockSharpTVDefect
import MathProofs.CorrelationGapBlockStrictFinite027
import MathProofs.CorrelationGapBlockStrictFinite028
import MathProofs.CorrelationGapBlockStrictFinite029
import MathProofs.CorrelationGapBlockStrictFinite030
import MathProofs.CorrelationGapBlockStrictFinite031
import MathProofs.CorrelationGapBlockStrictFinite032
import MathProofs.CorrelationGapBlockStrictFinite033
import MathProofs.CorrelationGapBlockStrictFinite034
import MathProofs.CorrelationGapBlockStrictFinite035
import MathProofs.CorrelationGapBlockStrictFinite036
import MathProofs.CorrelationGapBlockStrictFinite037
import MathProofs.CorrelationGapBlockStrictFinite038
import MathProofs.CorrelationGapBlockNearestGroup02
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite027
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 27))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 27-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(27:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 27),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 27 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 27))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 27-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(27:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite027
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite028
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 28))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 28-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(28:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 28),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 28 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 28))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 28-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(28:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite028
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite029
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 29))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 29-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(29:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 29),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 29 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 29))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 29-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(29:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite029
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite030
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 30))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 30-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(30:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 30),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 30 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 30))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 30-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(30:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite030
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite031
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 31))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 31-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(31:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 31),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 31 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 31))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 31-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(31:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite031
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite032
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 32))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 32-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(32:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 32),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 32 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 32))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 32-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(32:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite032
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite033
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 33))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 33-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(33:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 33),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 33 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 33))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 33-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(33:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite033
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite034
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 34))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 34-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(34:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 34),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 34 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 34))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 34-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(34:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite034
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite035
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 35))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 35-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(35:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 35),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 35 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 35))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 35-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(35:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite035
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite036
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 36))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 36-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(36:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 36),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 36 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 36))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 36-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(36:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite036
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite037
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 37))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 37-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(37:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 37),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 37 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 37))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 37-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(37:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite037
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite038
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (q:Law (Ground 3 38))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 38-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w i-t*gridCoordinate c vstar i)∧
        gridProb q=perturbMass c w (gridCoordinate c) vstar t:=by
  have H:=cramer_equality_ray (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar win_out
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(38:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
theorem every_ray_realized (t:ℝ)(ht:0≤t)(H:∀i,0≤w i-t*gridCoordinate c vstar i):
    ∃q:Law (Ground 3 38),IsPI q (fun _=>1/3)∧gridProb q=perturbMass c w (gridCoordinate c) vstar t:=
  ray_realizable (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out t ht H
theorem actual_ray_class:SharpRayClass 38 sharpK c w vstar:=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed sharpK (basisMass c w) sharp_stability.1 nearest q hq]
    exact sharp_ray q hq
  · exact every_ray_realized
#print axioms actual_ray_class
theorem sharp_defect (q:Law (Ground 3 38))(hq:IsPI q (fun _=>1/3)):
    offRayMass c vstar (gridProb q) ≤ 2*(gridMatrix c).det*gridResidual coeff vstar*
      (sharpK*(threeOpt 38-expect q coverage)-tvDistance (gridProb q) (basisMass c w)):=by
  have H:=cramer_defect_bound (by decide) coeff epos optimum c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass)
    (panelGrid_zero counts mass.count_le zero) vstar
    (by rw [←pstar_eval,pstar_exact];norm_num) chosen_ratio strict_ratio q hq
  dsimp only at H
  have E:coeff.e*(↑(38:ℕ):ℝ)^3*gridNormNumerator c vstar/(2*(gridMatrix c).det*gridResidual coeff vstar)=sharpK:=by
    rw [←bpoly_eval,bpoly_exact,←pstar_eval,pstar_exact,det_eq]
    norm_num [coeff,integerCoeff,sharpK]
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite038
