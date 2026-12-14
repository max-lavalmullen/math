import MathProofs.WassersteinUnitBallIsotropy
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Unit-ball contraction of a finite family of Hilbert-valued test
gradients, with the same second moment as the metric energy. -/
open MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def directionSum (F : Fin d → H) (z : SourceEuclidean d) : H :=
  ∑ i, z i • F i

theorem directionSum_continuous (F : Fin d → H) : Continuous (directionSum F) := by
  exact continuous_finset_sum _ fun i _ ↦ (continuous_source_coord i).smul continuous_const

theorem unitBall_hilbert_direction_pairing (F G : Fin d → H) :
    (∫ z in sourceBall d, ⟪directionSum F z,directionSum G z⟫_ℝ) =
      lmtvCd d * ∑ i, ⟪F i,G i⟫_ℝ := by
  classical
  have I (i j : Fin d) : IntegrableOn (fun z : SourceEuclidean d ↦
      ⟪F j,G i⟫_ℝ*(z i*z j)) (sourceBall d) :=
    (continuous_const.mul ((continuous_source_coord i).mul (continuous_source_coord j)))
      |>.continuousOn.integrableOn_compact (sourceBall_compact d)
  have eq (z : SourceEuclidean d) :
      ⟪directionSum F z,directionSum G z⟫_ℝ =
        ∑ i, ∑ j, ⟪F j,G i⟫_ℝ*(z i*z j) := by
    simp only [directionSum,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ I i j))]
  have row (i : Fin d) : (∫ z : SourceEuclidean d in sourceBall d,
        ∑ j, ⟪F j,G i⟫_ℝ*(z i*z j)) = ⟪F i,G i⟫_ℝ*lmtvCd d := by
    rw [integral_finset_sum _ (fun j _ ↦ I i j)]
    simp only [integral_const_mul]
    change (∑ j, ⟪F j,G i⟫_ℝ*coordMoment i j) = _
    rw [Finset.sum_eq_single i]
    · rw [coordMoment_diag i]
    · intro j _ h
      rw [coordMoment_offdiag i j h.symm,mul_zero]
    · simp
  simp_rw [row,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem unitBall_hilbert_direction_norm_sq (F : Fin d → H) :
    (∫ z in sourceBall d, ‖directionSum F z‖^2) =
      lmtvCd d * ∑ i, ‖F i‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using unitBall_hilbert_direction_pairing F F

theorem unitBall_source_derivative_trace (D : Fin d → (SourceEuclidean d →L[ℝ] ℝ)) :
    (∫ z in sourceBall d, ∑ i : Fin d, z i * D i z) =
      lmtvCd d * ∑ i : Fin d, D i (EuclideanSpace.single i 1) := by
  let h (i : Fin d) : SourceEuclidean d := EuclideanSpace.single i 1
  have b (z : SourceEuclidean d) : z = ∑ i, z i • h i := by
    simpa only [h,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr z).symm
  have e (z : SourceEuclidean d) (i : Fin d) : D i z = ∑ j, z j*D i (h j) := by
    conv_lhs => rw [b z]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
  have I (i j : Fin d) : IntegrableOn (fun z : SourceEuclidean d ↦
      (D i (h j))*(z i*z j)) (sourceBall d) :=
    (continuous_const.mul ((continuous_source_coord i).mul (continuous_source_coord j)))
      |>.continuousOn.integrableOn_compact (sourceBall_compact d)
  have E (z : SourceEuclidean d) :
      (∑ i, z i*D i z) = ∑ i, ∑ j, (D i (h j))*(z i*z j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [e z i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [E]
  rw [integral_finset_sum _ (fun i _ ↦ integrable_finset_sum _ (fun j _ ↦ I i j))]
  have R (i : Fin d) : (∫ z : SourceEuclidean d in sourceBall d,
        ∑ j, (D i (h j))*(z i*z j)) = (D i (h i))*lmtvCd d := by
    rw [integral_finset_sum _ (fun j _ ↦ I i j)]
    simp only [integral_const_mul]
    change (∑ j, (D i (h j))*coordMoment i j) = _
    rw [Finset.sum_eq_single i]
    · rw [coordMoment_diag i]
    · intro j _ h
      rw [coordMoment_offdiag i j h.symm,mul_zero]
    · simp
  simp_rw [R,Finset.mul_sum,h]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem integrated_unitBall_hilbert_norm_sq {P : Type*} [MeasurableSpace P]
    (ρ : Measure P) [SFinite ρ] (G : P → Fin d → H)
    (iG : Integrable (fun p : SourceEuclidean d × P ↦ ‖directionSum (G p.2) p.1‖^2)
      ((volume.restrict (sourceBall d)).prod ρ)) :
    (∫ p : SourceEuclidean d × P, ‖directionSum (G p.2) p.1‖^2
      ∂(volume.restrict (sourceBall d)).prod ρ) =
      lmtvCd d * ∫ p, ∑ i, ‖G p i‖^2 ∂ρ := by
  rw [integral_prod_symm _ iG]
  simp_rw [unitBall_hilbert_direction_norm_sq,integral_const_mul]

theorem integrated_unitBall_source_trace {P : Type*} [MeasurableSpace P]
    (ρ : Measure P) [SFinite ρ] (D : P → Fin d → SourceEuclidean d →L[ℝ] ℝ)
    (iD : Integrable (fun p : SourceEuclidean d × P ↦ ∑ i, p.1 i * D p.2 i p.1)
      ((volume.restrict (sourceBall d)).prod ρ)) :
    (∫ p : SourceEuclidean d × P, ∑ i, p.1 i * D p.2 i p.1
      ∂(volume.restrict (sourceBall d)).prod ρ) =
      lmtvCd d * ∫ p, ∑ i, D p i (EuclideanSpace.single i 1) ∂ρ := by
  rw [integral_prod_symm _ iD]
  simp_rw [unitBall_source_derivative_trace,integral_const_mul]

#print axioms integrated_unitBall_hilbert_norm_sq
#print axioms integrated_unitBall_source_trace
#print axioms unitBall_hilbert_direction_pairing
#print axioms unitBall_hilbert_direction_norm_sq
#print axioms unitBall_source_derivative_trace
end
end WassersteinHarmonicMapUniqueness
