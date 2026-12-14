import MathProofs.WassersteinKernelDualNormalization

/-! The genuine nonlocal metric dual action converges to the local
kernel dual functional. Both sides use the actual pair restrictions. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (SourceEuclidean d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)
local notation "U" => Measure.restrict ℒ Ω
local notation "eH" => dualEuclidean q

def metricLiftTest (φ : Fin d → X×Y → ℝ) (x z : X) (y : H) : ℝ :=
  kernelJointDirectionalTest φ z (x,(eH).symm y)

def metricLiftGradient (G : X×Y → Fin d → H) (x z : X) (y : H) : H :=
  directionSum (G (x,(eH).symm y)) z

theorem kernel_dual_action_limit (hd : 0 < d) (hΩ : IsOpen Ω) [IsFiniteMeasure U]
    (a : X → ProbabilityMeasure K) (κ : Kernel X Y) [IsMarkovKernel κ]
    (matchLaw : ∀ x ∈ Ω, κ x = confinedLaw (a x))
    {C : Set X} (hC : IsCompact C) (sub : C ⊆ Ω)
    (φ : Fin d → X×Y → ℝ) (mφ : ∀ i, Measurable (φ i))
    (D : Fin d → X×Y → (X×Y →L[ℝ] ℝ))
    (der : ∀ i p, HasFDerivAt (φ i) (D i p) p) {B : ℝ} {L : ℝ≥0}
    (bd : ∀ᵐ z ∂V, ∀ p, ‖kernelJointDirectionalTest φ z p‖ ≤ B)
    (lip : ∀ᵐ z ∂V, LipschitzWith L (kernelJointDirectionalTest φ z))
    (support : ∀ i x, x ∉ C → ∀ y, φ i (x,y) = 0)
    (intD : Integrable (fun p : X×(X×Y) ↦ ∑ i, p.1 i * D i p.2 (p.1,0))
      ((V).prod ((U).compProd κ)))
    (G : X×Y → Fin d → H)
    (ig : Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod ((U).compProd κ)))
    (mN : Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2))
    (iN : Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure Ω))
    (iΔ : ∀ t > 0, Integrable (fun p : X×X ↦ forwardKernelDQ Ω κ (kernelJointDirectionalTest φ) t p.swap)
      (dualPairMeasure Ω)) :
    Tendsto (metricDualEnergy Ω a (metricLiftTest φ) (metricLiftGradient G)) (𝓝[>] 0)
      (𝓝 (-(∫ p : X×Y, ∑ i, D i p (EuclideanSpace.single i 1,0) ∂(U).compProd κ) -
           (∫ p, ∑ i, ‖G p i‖^2 ∂(U).compProd κ)/2)) := by
  have A := kernelJoint_src_limit hd hΩ hC sub κ φ mφ D der bd lip support intD
  have N := kernelDualPenalty_limit hd hΩ κ G ig mN iN
  refine (A.sub N).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have tp : 0<t := ht
  let f := kernelJointDirectionalTest φ
  let δ (p : X×X) := forwardKernelDQ Ω κ f t p.swap
  let n := metricDualPair Ω t (kernelDualPenalty κ G)
  have ix : ∀ᵐ p : X×X ∂dualPairMeasure Ω, p.1 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=V)).ae (ae_restrict_mem hΩ.measurableSet)
  have E : metricDualPair Ω t (fun x z ↦ metricDualDelta a (metricLiftTest φ) t x z -
      metricDualNorm a (metricLiftGradient G) x z) =ᵐ[dualPairMeasure Ω] (fun p ↦ δ p-n p) := by
    filter_upwards [ix] with p hp
    by_cases h : p.1+t • p.2 ∈ Ω
    · simp only [metricDualPair,indicator_of_mem h,δ,n,forwardKernelDQ,Prod.swap]
      simp only [metricDualDelta,metricLiftTest,metricDualNorm,metricLiftGradient,MeasurableEquiv.symm_apply_apply,
        f,dualKernelTest,kernelDualPenalty,matchLaw p.1 hp,matchLaw _ h]
    · simp only [metricDualPair,indicator_of_notMem h,δ,n,forwardKernelDQ,Prod.swap,
        _root_.sub_self]
  have in' : Integrable n (dualPairMeasure Ω) := by
    refine iN.norm.mono' ?_ ?_
    · have eq : n = {p : X×X | p.1+t • p.2 ∈ Ω}.indicator (fun p ↦ kernelDualPenalty κ G p.1 p.2) := by
        funext p; by_cases h : p.1+t • p.2 ∈ Ω <;> simp [n,metricDualPair,h]
      rw [eq]
      have mS := ((measurable_fst.add (measurable_snd.const_smul t)) hΩ.measurableSet)
      exact (mN.indicator mS).aestronglyMeasurable
    · exact ae_of_all _ (fun p ↦ by
        by_cases h : p.1+t • p.2 ∈ Ω
        · simp only [n,metricDualPair,indicator_of_mem h]; exact le_rfl
        · simp only [n,metricDualPair,indicator_of_notMem h,norm_zero]
          exact norm_nonneg _)
  have Int := integral_congr_ae E
  unfold metricDualEnergy
  rw [Int,integral_sub (iΔ t tp) in',sub_div]
  congr 1
  apply congrArg (fun b : ℝ ↦ b/lmtvCd d)
  exact (integral_prod_swap (μ:=V) (ν:=U) (forwardKernelDQ Ω κ f t)).symm

#print axioms kernel_dual_action_limit
end
end WassersteinHarmonicMapUniqueness
