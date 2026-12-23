import MathProofs.WassersteinKineticLowerFromData
import MathProofs.WassersteinDualSmoothBounds

/-! Actual grouped weak tests satisfy the boundedness, Lipschitz,
and quadratic Taylor hypotheses of the dual lower comparison. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "eH" => dualEuclidean q

theorem euclidJointTest_actual_Taylor (c : WeakTest Ω q →₀ ℝ) :
    ∃ B : ℝ≥0, ∃ T : ℝ, (∀ z ∈ sourceBall d,
      (∀ p, ‖kernelJointDirectionalTest (euclidJointTest c) z p‖ ≤ B) ∧
        LipschitzWith B (kernelJointDirectionalTest (euclidJointTest c) z)) ∧
      ∀ x : X, ∀ z ∈ sourceBall d, ∀ u v : H,
        metricLiftTest (euclidJointTest c) x z v-metricLiftTest (euclidJointTest c) x z u -
        ⟪metricLiftGradient (euclidJointGradient c) x z u,v-u⟫_ℝ ≤ T*‖v-u‖^2 := by
  obtain ⟨B,hB⟩ := kernelJoint_smooth_uniform_bounds (euclidJointTest c)
    (fun i ↦ (euclidJointTest_smooth_compact c i).1)
    (fun i ↦ (euclidJointTest_smooth_compact c i).2)
  let P : H →L[ℝ] Y := (EuclideanSpace.equiv (Fin q) ℝ : H →L[ℝ] Y)
  refine ⟨B,(B:ℝ)*‖P‖^2,fun z hz ↦ ⟨(hB z hz).1,(hB z hz).2.1⟩,?_⟩
  intro x z hz u v
  let f := kernelJointDirectionalTest (euclidJointTest c) z
  let a : X×Y := (x,(eH).symm u)
  let b : X×Y := (x,(eH).symm v)
  have der (p : X×Y) : HasFDerivAt f (kernelJointDirectionalDerivative (euclidJointDerivative c) z p) p :=
    kernelJointDirectionalTest_hasFDerivAt (euclidJointTest_derivative c) z p
  have old := taylor_of_lipschitz_fderiv (fun p ↦ (der p).differentiableAt) (hB z hz).2.2 a b
  have dx : b-a = (0,P (v-u)) := by
    apply Prod.ext
    · exact _root_.sub_self _
    · change P v-P u = P (v-u)
      rw [map_sub]
  have pair : fderiv ℝ f a (b-a) =
      ⟪metricLiftGradient (euclidJointGradient c) x z u,v-u⟫_ℝ := by
    rw [(der a).fderiv,dx]
    simp only [kernelJointDirectionalDerivative,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,metricLiftGradient,directionSum,sum_inner,
      real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [euclidJointDerivative_gradient_pair]
    have eq : eH (P (v-u)) = v-u := (eH).apply_symm_apply _
    rw [eq]
  have norm_le : ‖b-a‖ ≤ ‖P‖*‖v-u‖ := by
    rw [dx,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact P.le_opNorm _
  rw [pair] at old
  refine old.trans ?_
  calc
    _ ≤ (B:ℝ)*(‖P‖*‖v-u‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) norm_le 2) B.coe_nonneg
    _ = _ := by ring

#print axioms euclidJointTest_actual_Taylor
end
end WassersteinHarmonicMapUniqueness
