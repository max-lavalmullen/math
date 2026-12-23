import MathProofs.WassersteinKernelDirectionalLimit
import MathProofs.WassersteinDualIsotropy

/-! The kernel source difference term has exactly the trace of the weak
source derivative as its normalized limit. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
local notation "X" => SourceEuclidean d
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)

def kernelJointDirectionalTest (φ : Fin d → X×Y → ℝ) (z : X) (p : X×Y) : ℝ :=
  ∑ i, z i * φ i p

def kernelJointDirectionalDerivative (D : Fin d → X×Y → (X×Y →L[ℝ] ℝ))
    (z : X) (p : X×Y) : X×Y →L[ℝ] ℝ := ∑ i, z i • D i p

theorem kernelJointDirectionalTest_hasFDerivAt
    {φ : Fin d → X×Y → ℝ} {D : Fin d → X×Y → (X×Y →L[ℝ] ℝ)}
    (der : ∀ i p, HasFDerivAt (φ i) (D i p) p) (z : X) (p : X×Y) :
    HasFDerivAt (kernelJointDirectionalTest φ z) (kernelJointDirectionalDerivative D z p) p := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact (der i p).const_mul (z i)

theorem kernelJoint_src_limit (hd : 0 < d) {Ω : Set X} (hΩ : IsOpen Ω)
    [IsFiniteMeasure ((ℒ).restrict Ω)] {C : Set X}
    (hC : IsCompact C) (sub : C ⊆ Ω) (κ : Kernel X Y) [IsMarkovKernel κ]
    (φ : Fin d → X×Y → ℝ) (mφ : ∀ i, Measurable (φ i))
    (D : Fin d → X×Y → (X×Y →L[ℝ] ℝ))
    (der : ∀ i p, HasFDerivAt (φ i) (D i p) p)
    {B : ℝ} {L : ℝ≥0}
    (bd : ∀ᵐ z ∂V, ∀ p, ‖kernelJointDirectionalTest φ z p‖ ≤ B)
    (lip : ∀ᵐ z ∂V, LipschitzWith L (kernelJointDirectionalTest φ z))
    (support : ∀ i x, x ∉ C → ∀ y, φ i (x,y) = 0)
    (intD : Integrable (fun p : X×(X×Y) ↦ ∑ i, p.1 i * D i p.2 (p.1,0))
      ((V).prod (((ℒ).restrict Ω).compProd κ))) :
    Tendsto (fun t : ℝ ↦ (∫ p, forwardKernelDQ Ω κ (kernelJointDirectionalTest φ) t p
        ∂(V).prod ((ℒ).restrict Ω))/lmtvCd d)
      (𝓝[>] 0)
      (𝓝 (-(∫ p : X×Y, ∑ i, D i p (EuclideanSpace.single i 1,0)
         ∂((ℒ).restrict Ω).compProd κ))) := by
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  have mφ' : Measurable (fun p : X×(X×Y) ↦ kernelJointDirectionalTest φ p.1 p.2) := by
    exact Finset.measurable_fun_sum _ (fun i _ ↦
      (((continuous_source_coord i).measurable.comp measurable_fst).mul ((mφ i).comp measurable_snd)))
  have rad : ∀ᵐ z : X ∂V, ‖z‖ ≤ (1:ℝ) := by
    filter_upwards [ae_restrict_mem (sourceBall_compact d).measurableSet] with z hz
    simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using hz
  have supp : ∀ z x, x ∉ C → ∀ y, kernelJointDirectionalTest φ z (x,y) = 0 := by
    intro z x hx y
    simp only [kernelJointDirectionalTest,support _ x hx y,mul_zero,Finset.sum_const_zero]
  have P := forwardKernelDQ_tendsto (m:=ℒ) (ν:=V) (κ:=κ) hΩ hC sub mφ'
    (kernelJointDirectionalDerivative D) (kernelJointDirectionalTest_hasFDerivAt der)
    bd lip rad supp
  have T := P.div_const (lmtvCd d)
  let η := ((ℒ).restrict Ω).compProd κ
  let E (p : X×Y) (i : Fin d) : X →L[ℝ] ℝ := (D i p).comp (ContinuousLinearMap.inl ℝ X Y)
  have ee (p : X×(X×Y)) : kernelJointDirectionalDerivative D p.1 p.2 (p.1,0) =
      ∑ i, p.1 i * E p.2 i p.1 := by
    simp only [kernelJointDirectionalDerivative,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,E,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have I := integrated_unitBall_source_trace η E intD
  have J :
      (∫ p : X×(X×Y), -kernelJointDirectionalDerivative D p.1 p.2 (p.1,0) ∂(V).prod η) / lmtvCd d =
        -(∫ p : X×Y, ∑ i, D i p (EuclideanSpace.single i 1,0) ∂η) := by
    simp_rw [ee]
    rw [integral_neg,I]
    simp only [E,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply]
    field_simp [(lmtvCd_pos hd).ne'] <;> ring
  rwa [J] at T

#print axioms kernelJointDirectionalTest_hasFDerivAt
#print axioms kernelJoint_src_limit
end
end WassersteinHarmonicMapUniqueness
