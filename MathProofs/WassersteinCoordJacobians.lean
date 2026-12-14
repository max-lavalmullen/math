import MathProofs.WassersteinOptimalJacobian
import MathProofs.WassersteinConfinedJacobianReduction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Coordinate changes between the wrapped Hilbert space and the
manuscript's product coordinates preserve the reference volume, the full
Jacobian identity, and the actual Euclidean transport cost. -/
open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "M" => Matrix (Fin q) (Fin q) ℝ
local notation "ℒY" => (volume : Measure Y)
local notation "ℒH" => (volume : Measure H)

abbrev coordHilbert (d : ℕ) : Coord d ≃ᵐ EuclideanSpace ℝ (Fin d) := (EuclideanSpace.measurableEquiv (Fin d)).symm

theorem coordHilbert_preserving : MeasurePreserving (coordHilbert q) ℒY ℒH :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin q)).symm

theorem coordHilbert_continuous : Continuous (coordHilbert q) :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous

theorem coordHilbert_cost (p : Y × Y) :
    ENNReal.ofReal (‖coordHilbert q p.1-coordHilbert q p.2‖^2) = quadraticCost p := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [quadraticCost,Real.norm_eq_abs,sq_abs]
  rfl

abbrev hilbertStdBasis (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

def jacobianMatrix (D : H →L[ℝ] H) : M :=
  LinearMap.toMatrix (hilbertStdBasis q) (hilbertStdBasis q) (D : H →ₗ[ℝ] H)

theorem jacobianMatrix_det (D : H →L[ℝ] H) : (jacobianMatrix D).det = D.det :=
  LinearMap.det_toMatrix _ _

theorem jacobianMatrix_measurable : Measurable (fun (D : H →L[ℝ] H) (i j : Fin q) ↦ jacobianMatrix D i j) := by
  unfold jacobianMatrix
  apply measurable_pi_lambda _
  intro i
  apply measurable_pi_lambda _
  intro j
  rw [show (fun D : H →L[ℝ] H ↦
      LinearMap.toMatrix (hilbertStdBasis q) (hilbertStdBasis q)
        (D : H →ₗ[ℝ] H) i j) = fun D ↦ (D ((hilbertStdBasis q) j)) i by
    funext D; rw [LinearMap.toMatrix_apply]; rfl]
  exact (EuclideanSpace.proj i).continuous.measurable.comp
    ((ContinuousLinearMap.apply ℝ H ((hilbertStdBasis q) j)).continuous.measurable)

theorem jacobianMatrix_mix (D G : H →L[ℝ] H) (s t : ℝ) :
    jacobianMatrix (s • D+t • G) = s • jacobianMatrix D+t • jacobianMatrix G := by
  unfold jacobianMatrix
  change LinearMap.toMatrix (hilbertStdBasis q) (hilbertStdBasis q) (s • (D : H →ₗ[ℝ] H)+t • (G : H →ₗ[ℝ] H)) = _
  rw [map_add,map_smul,map_smul]

theorem jacobianMatrix_posDef (D : H →L[ℝ] H) (hD : StrictSymmetricDifferential D) :
    (jacobianMatrix D).PosDef := by
  refine ⟨?_,?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,jacobianMatrix,LinearMap.toMatrix_apply]
    change (D ((hilbertStdBasis q) i)) j = (D ((hilbertStdBasis q) j)) i
    have HH := hD.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa only [hilbertStdBasis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul,mul_one] using HH
  · intro u hu
    let w := coordHilbert q u
    have h : w ≠ 0 := fun e ↦ hu ((coordHilbert q).injective (by exact e))
    have P := hD.2 w h
    have mul : (jacobianMatrix D).mulVec u = (hilbertStdBasis q).repr (D w) := by
      exact LinearMap.toMatrix_mulVec_repr (hilbertStdBasis q) (hilbertStdBasis q) (D : H →ₗ[ℝ] H) w
    rw [mul]
    simpa only [dotProduct,star_trivial,PiLp.inner_apply,RCLike.inner_apply,mul_comm] using P

theorem coord_pull_jacobian_rn {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (acμ : μ ≪ ℒY) (acν : ν ≪ ℒY) (F : H → H) (mF : Measurable F) (J : H → ℝ)
    (mapF : (μ.map (coordHilbert q)).map F = ν.map (coordHilbert q))
    (r : ∀ᵐ w ∂μ.map (coordHilbert q),
      (ν.map (coordHilbert q)).rnDeriv ℒH (F w)*ENNReal.ofReal (J w) =
        (μ.map (coordHilbert q)).rnDeriv ℒH w) :
    ∀ᵐ w ∂μ, ν.rnDeriv ℒY ((coordHilbert q).symm (F (coordHilbert q w))) *
        ENNReal.ofReal (J (coordHilbert q w)) = μ.rnDeriv ℒY w := by
  let e := coordHilbert q
  have elm := (coordHilbert_preserving (q:=q)).map_eq
  have eqμ := e.measurableEmbedding.rnDeriv_map μ ℒY
  have eqν := e.measurableEmbedding.rnDeriv_map ν ℒY
  rw [elm] at eqμ eqν
  have adv : ∀ᵐ w ∂ν.map e, (ν.map e).rnDeriv ℒH w = ν.rnDeriv ℒY (e.symm w) := by
    apply e.measurableEmbedding.ae_map_iff.2
    simpa only [MeasurableEquiv.symm_apply_apply] using acν.ae_le eqν
  have adv' : ∀ᵐ w ∂μ.map e,
      (ν.map e).rnDeriv ℒH (F w) = ν.rnDeriv ℒY (e.symm (F w)) := by
    apply ae_of_ae_map (f:=F) (p:=fun w ↦ (ν.map e).rnDeriv ℒH w = ν.rnDeriv ℒY (e.symm w))
      mF.aemeasurable
    rw [mapF]; exact adv
  have rs := e.measurableEmbedding.ae_map_iff.1 r
  have as' := e.measurableEmbedding.ae_map_iff.1 adv'
  filter_upwards [rs,as',acμ.ae_le eqμ] with w hr ha hb
  change ν.rnDeriv ℒY (e.symm (F (e w))) * ENNReal.ofReal (J (e w)) = _
  rw [← ha,← hb]
  exact hr

#print axioms coordHilbert_cost
#print axioms jacobianMatrix_det
#print axioms jacobianMatrix_measurable
#print axioms jacobianMatrix_mix
#print axioms jacobianMatrix_posDef
#print axioms coord_pull_jacobian_rn
end
end WassersteinHarmonicMapUniqueness
