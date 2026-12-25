import MathProofs.CorrelationGapBlockRayClass
import MathProofs.CorrelationGapBlockSharpTVDefect
import MathProofs.CorrelationGapBlockStrictLarge07
import MathProofs.CorrelationGapBlockStrictLarge08
import MathProofs.CorrelationGapBlockStrictLarge09
import MathProofs.CorrelationGapBlockStrictLarge10
import MathProofs.CorrelationGapBlockStrictLarge11
import MathProofs.CorrelationGapBlockStrictLarge12
import MathProofs.CorrelationGapBlockStrictLarge13
import MathProofs.CorrelationGapBlockNearestLarge
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability07
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability07
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability08
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability08
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability09
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability09
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability10
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability10
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability11
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability11
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability12
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability12
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability13
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
theorem sharp_ray (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)↔
      ∃t:ℝ,0≤t∧(∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i)∧
        gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_equality_ray (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (win_out n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
theorem every_ray_realized (n:ℕ)(t:ℝ)(ht:0≤t)(H:∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) t:=
  ray_realizable (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact(z_epos n).ne') (w n) (w_moment n) (vstar n) (win_out n) t ht H
theorem actual_ray_class (n:ℕ):SharpRayClass (L n) (sharpK n) (c n) (w n) (vstar n):=by
  constructor
  · intro q hq
    rw [attainer_iff_fixed (sharpK n) (basisMass (c n) (w n)) (sharp_stability n).1
      (sharp_nearest_from_fixed (sharpK n) _ (sharp_stability n) (optimal_basis n)) q hq]
    exact sharp_ray n q hq
  · exact every_ray_realized n
#print axioms actual_ray_class
theorem sharp_defect (n:ℕ)(q:Law (Ground 3 (L n)))(hq:IsPI q (fun _=>1/3)):
    offRayMass (c n) (vstar n) (gridProb q) ≤ 2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n)*
      (sharpK n*(threeOpt (L n)-expect q coverage)-tvDistance (gridProb q) (basisMass (c n) (w n))):=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=cramer_defect_bound (by unfold L;omega) (z n) (z_epos n) (optimum n) (c n) (c_inj n) D
    (w n) (w_moment n) (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n))
    (vstar n) (by rw [←pstar_eval];exact evaluate_positive _ _ (by positivity) winner_cost_positive)
    (chosen_ratio n) (strict_ratio n) q hq
  dsimp only at H
  have E:(z n).e*(L n:ℝ)^3*gridNormNumerator (c n) (vstar n)/(2*(gridMatrix (c n)).det*gridResidual (z n) (vstar n))=sharpK n:=by
    rw [c_det,←bpoly_eval,←pstar_eval]
    unfold sharpK
    field_simp [(z_epos n).ne', (evaluate_positive _ (n:ℝ) (by positivity) winner_cost_positive).ne'] <;> ring
  rw [E] at H
  exact H
#print axioms sharp_defect
#print axioms sharp_ray
#print axioms every_ray_realized
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability13
