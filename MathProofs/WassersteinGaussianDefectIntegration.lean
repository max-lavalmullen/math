import MathProofs.WassersteinDefectSumAlgebra
import MathProofs.WassersteinGaussianUntiltedDefect
import MathProofs.WassersteinGaussianHeatedAdmissible

/-! Integrate the actual heat kinetic defect using the observed-action
comparison and the actual entropy mixed terms. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

set_option maxHeartbeats 2000000 in
theorem gaussianSourceDefect_le_entropy_mixed {d q : ℕ} {Ω : Set (Coord d)}
    {b : Coord d → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x, 0 ≤ b x) (hbc : HasCompactSupport b)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    (mv : ∀ i, Measurable (v i))
    (compare : kineticAction Ω κ v ≤ kineticAction Ω (latentHeatKernel b κ (heatNoise q 1))
      (gaussianHeatedVelocity b κ v))
    (mixedI : ∀ i : Fin d, Integrable (fun x ↦
      (fderiv ℝ (fun y ↦ (b y)^2) x (Pi.single i 1)) *
        gaussianSourceEntropyFlux (fun y ↦ (b y)^2) κ v i x) (volume.restrict Ω)) :
    Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin q, gaussianSourceFiberDefect b κ v i j x) (volume.restrict Ω) ∧
    (∀ᵐ x ∂volume.restrict Ω, 0 ≤ ∑ i : Fin d, ∑ j : Fin q, gaussianSourceFiberDefect b κ v i j x) ∧
    (1/2:ℝ)*(∫ x in Ω, ∑ i : Fin d, ∑ j : Fin q, gaussianSourceFiberDefect b κ v i j x) ≤
      -(∑ i : Fin d, ∫ x in Ω, (fderiv ℝ (fun y ↦ (b y)^2) x (Pi.single i 1)) *
        gaussianSourceEntropyFlux (fun y ↦ (b y)^2) κ v i x) := by
  let ν := heatNoise q 1
  letI : IsProbabilityMeasure ν := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  let μ : Measure (Coord d) := volume.restrict Ω
  let η := latentHeatKernel b κ ν
  letI : IsMarkovKernel η := latentHeatKernel_markov hb.continuous.measurable κ ν
  let ρ := phaseMeasure Ω κ
  let θ := phaseMeasure Ω η
  let w := gaussianHeatedVelocity b κ v
  let o (i : Fin d) (j : Fin q) (x : Coord d) := ∫ y, (v i (x,y) j)^2 ∂κ x
  let n (i : Fin d) (j : Fin q) (x : Coord d) := ∫ z, (w i (x,z) j)^2 ∂η x
  let k (i : Fin d) (j : Fin q) := gaussianSourceFiberDefect b κ v i j
  let m (i : Fin d) (x : Coord d) := (fderiv ℝ (fun y ↦ (b y)^2) x (Pi.single i 1)) *
        gaussianSourceEntropyFlux (fun y ↦ (b y)^2) κ v i x
  have V2 (i : Fin d) (j : Fin q) := admissible_coordinate_memLp hv i j
  have W2 (i : Fin d) (j : Fin q) :=
    gaussianHeatedVelocity_phase_memLp hb hb0 hbc κ hv hD hκ i j (mv i)
  have iV (i : Fin d) (j : Fin q) : Integrable (fun p ↦ (v i p j)^2) ρ :=
    (memLp_two_iff_integrable_sq (V2 i j).aestronglyMeasurable).mp (V2 i j)
  have iW (i : Fin d) (j : Fin q) : Integrable (fun p ↦ (w i p j)^2) θ :=
    (memLp_two_iff_integrable_sq (W2 i j).aestronglyMeasurable).mp (W2 i j)
  have io (i : Fin d) (j : Fin q) : Integrable (o i j) μ :=
    integral_fiber_integrable (Ω:=Ω) (κ:=κ) (iV i j)
  have inew (i : Fin d) (j : Fin q) : Integrable (n i j) μ :=
    integral_fiber_integrable (Ω:=Ω) (κ:=η) (iW i j)
  have iM (i : Fin d) : Integrable (m i) μ := mixedI i
  have FV : ∀ᵐ x ∂μ, ∀ (i : Fin d) (j : Fin q), Integrable (fun y ↦ (v i (x,y) j)^2) (κ x) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ((Measure.integrable_compProd_iff (iV i j).aestronglyMeasurable).mp (iV i j)).1
  have H : ∀ᵐ x ∂μ, (∀ i j, 0 ≤ k i j x ∧ k i j x ≤ o i j x) ∧
      ∀ i, (1/2:ℝ)*(∑ j,k i j x) ≤ (1/2:ℝ)*(∑ j,(o i j x-n i j x))-m i x := by
    filter_upwards [FV,hκ] with x hx hD'
    have HO (i : Fin d) := gaussianSourceFiberDefect_controls hb hb0 κ i x
      (fun j ↦ (measurable_pi_apply j).comp ((mv i).comp (measurable_const.prodMk measurable_id)))
      (fun j ↦ (memLp_two_iff_integrable_sq
        ((measurable_pi_apply j).comp ((mv i).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr (hx i j))
      (fun j ↦ compact_support_coordinate_memLp (κ x) hD hD' j)
    exact ⟨fun i j ↦ (HO i).1 j,fun i ↦ (HO i).2⟩
  have mk (i : Fin d) (j : Fin q) : AEStronglyMeasurable (k i j) μ := by
    have M := (gaussianUntiltedVelocity_measurable hb κ i j (mv i)).pow_const 2
    have A : Measurable (fun x : Coord d ↦ ∫ z,
        (gaussianUntiltedVelocity b κ v i (x,z) j)^2 ∂η x) :=
      (StronglyMeasurable.integral_kernel_prod_right (κ:=η)
        (f:=fun x z ↦ (gaussianUntiltedVelocity b κ v i (x,z) j)^2) M.stronglyMeasurable).measurable
    exact (io i j).aestronglyMeasurable.sub A.aestronglyMeasurable
  have ik (i : Fin d) (j : Fin q) : Integrable (k i j) μ := by
    apply (io i j).mono' (mk i j)
    filter_upwards [H] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i j).1]
    exact (hx.1 i j).2
  have ig : Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin q, k i j x) μ :=
    integrable_finset_sum Finset.univ (fun i _ ↦ integrable_finset_sum Finset.univ (fun j _ ↦ ik i j))
  have C_old (i : Fin d) (j : Fin q) : (∫ p, (v i p j)^2 ∂ρ) = ∫ x,o i j x ∂μ :=
    Measure.integral_compProd (iV i j)
  have C_new (i : Fin d) (j : Fin q) : (∫ p, (w i p j)^2 ∂θ) = ∫ x,n i j x ∂μ :=
    Measure.integral_compProd (iW i j)
  have cmp : ENNReal.ofReal ((1/2:ℝ)*(∑ i : Fin d, ∑ j : Fin q, ∫ x,o i j x ∂μ)) ≤
      ENNReal.ofReal ((1/2:ℝ)*(∑ i : Fin d, ∑ j : Fin q, ∫ x,n i j x ∂μ)) := by
    have T := compare
    rw [kineticAction_eq_coordinate_integrals V2,kineticAction_eq_coordinate_integrals W2] at T
    change ENNReal.ofReal ((1/2:ℝ)*∑ i : Fin d,∑ j : Fin q,∫ p,(v i p j)^2 ∂ρ) ≤
      ENNReal.ofReal ((1/2:ℝ)*∑ i : Fin d,∑ j : Fin q,∫ p,(w i p j)^2 ∂θ) at T
    simpa only [C_old,C_new] using T
  have nen (i : Fin d) (j : Fin q) (x : Coord d) : 0 ≤ n i j x := integral_nonneg fun _ ↦ sq_nonneg _
  have C := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg (nen i j)))).mp cmp
  have comp : (∑ i : Fin d,∑ j : Fin q,∫ x,o i j x ∂μ) ≤
      (∑ i : Fin d,∑ j : Fin q,∫ x,n i j x ∂μ) := by linarith only [C]
  exact ⟨ig,H.mono (fun x hx ↦ Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hx.1 i j).1)),
    integral_defect_le_entropy_sum k o n m ik io inew iM (H.mono fun _ hx ↦ hx.2) comp⟩

#print axioms gaussianSourceDefect_le_entropy_mixed
end
end WassersteinHarmonicMapUniqueness
