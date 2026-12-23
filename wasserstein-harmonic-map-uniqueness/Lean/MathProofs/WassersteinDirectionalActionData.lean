import MathProofs.WassersteinKernelDualNormalization

/-! Isotropy and kernel Fubini supply all directional integrability
from a square-integrable joint velocity, not from smoothness or bounds. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)

theorem directional_action_integrability {S : Set X} [IsFiniteMeasure ((ℒ).restrict S)]
    (κ : Kernel X Y) [IsMarkovKernel κ] (G : X×Y → Fin d → H)
    (mg : ∀ i, Measurable (fun p ↦ G p i))
    (ig : Integrable (fun p ↦ ∑ i, ‖G p i‖^2) (((ℒ).restrict S).compProd κ)) :
    Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod (((ℒ).restrict S).compProd κ)) ∧
    Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) ∧
    Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure S) := by
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  let U := (ℒ).restrict S
  let ρ := U.compProd κ
  let D (z : X) (p : X×Y) := ‖directionSum (G p) z‖^2
  let N (x z : X) := kernelDualPenalty κ G x z
  have mD : Measurable (fun p : X×(X×Y) ↦ D p.1 p.2) := by
    unfold D directionSum
    exact ((Finset.measurable_fun_sum _ (fun i _ ↦
      ((continuous_source_coord i).measurable.comp measurable_fst).smul
        ((mg i).comp measurable_snd))).norm).pow_const 2
  have nonneg (z : X) (p : X×Y) : 0 ≤ D z p := sq_nonneg _
  have iD : Integrable (fun p : X×(X×Y) ↦ D p.1 p.2) ((V).prod ρ) := by
    apply (integrable_prod_iff' mD.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun p ↦ ?_),?_⟩
    · have c : Continuous (fun z ↦ D z p) := by
        unfold D directionSum
        exact ((continuous_finset_sum _ (fun i _ ↦
          (continuous_source_coord i).smul continuous_const)).norm).pow 2
      exact c.continuousOn.integrableOn_compact (sourceBall_compact d)
    · have eq (p : X×Y) : (∫ z, ‖D z p‖ ∂V) = lmtvCd d * ∑ i, ‖G p i‖^2 := by
        simpa only [Real.norm_of_nonneg (nonneg _ _),D] using unitBall_hilbert_direction_norm_sq (G p)
      simp only [eq]
      exact ig.const_mul _
  have nsm : StronglyMeasurable (fun p : (X×X)×Y ↦ D p.1.2 (p.1.1,p.2)) :=
    (mD.comp ((measurable_snd.comp measurable_fst).prodMk
       ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  have mN : Measurable (fun p : X×X ↦ N p.1 p.2) :=
    (nsm.integral_kernel_prod_right' (κ := κ.comap (Prod.fst : X×X → X) measurable_fst)).measurable.div_const 2
  refine ⟨iD,mN,?_⟩
  change Integrable _ (U.prod V)
  apply (integrable_prod_iff' mN.aestronglyMeasurable).mpr
  have b : ∀ᵐ z ∂V, Integrable (fun x ↦ N x z) U := by
    filter_upwards [iD.prod_right_ae] with z hz
    have I := ((Measure.integrable_compProd_iff hz.aestronglyMeasurable).mp hz).2
    convert I.div_const 2 using 1
    funext x
    simp only [N,kernelDualPenalty,D,Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨b,?_⟩
  refine (iD.integral_prod_left.div_const 2).congr ?_
  filter_upwards [iD.prod_right_ae] with z hz
  calc
    (∫ p, D z p ∂ρ) / 2 = (∫ x, ∫ y, D z (x,y) ∂κ x ∂U) / 2 := by
      rw [Measure.integral_compProd hz]
    _ = ∫ x, ‖N x z‖ ∂U := by
      rw [← integral_div]
      apply integral_congr_ae
      exact ae_of_all _ (fun x ↦ by
        change (∫ y, D z (x,y) ∂κ x)/2 = ‖(∫ y, D z (x,y) ∂κ x)/2‖
        rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg (fun _ ↦ nonneg _ _)) (by norm_num))])

#print axioms directional_action_integrability
end
end WassersteinHarmonicMapUniqueness
