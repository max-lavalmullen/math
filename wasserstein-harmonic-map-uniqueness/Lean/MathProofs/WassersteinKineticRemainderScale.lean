import MathProofs.WassersteinNonlocalChordRemainder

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

theorem lmtv_dir_upper_from_kinetic_with_remainder {Ω S : Set X} (hΩ : MeasurableSet Ω)
    (hS : MeasurableSet S) (hd : 0<d) [IsFiniteMeasure ((ℒ).restrict S)]
    (κ : Kernel X Y) [IsMarkovKernel κ] (G : X×Y → Fin d → H)
    (mN : Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2))
    (iN : Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure S))
    (ig : Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod (((ℒ).restrict S).compProd κ)))
    (cost : X → X → ℝ) {t : ℝ} (ht : 0<t)
    (iQ : Integrable (metricDualPair Ω t (fun x z ↦ cost x (x+t • z))) (dualPairMeasure Ω))
    {r : X×X → ℝ} (ir : Integrable r (dualPairMeasure Ω))
    (seg : ∀ᵐ p : X×X ∂dualPairMeasure Ω,
      metricDualPair Ω t (fun x z ↦ cost x (x+t • z)) p ≤
        t^2 * ((∫ u, S.indicator (fun x ↦ 2*kernelDualPenalty κ G x p.2)
          (p.1+(u*t) • p.2) ∂directionTime)+r p)) :
    lmtvDirApprox Ω t cost ≤ (∫ p, ∑ i, ‖G p i‖^2 ∂((ℒ).restrict S).compProd κ)/2 +
      (∫ p, r p ∂dualPairMeasure Ω)/(2*lmtvCd d) := by
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  let φ (p : X×X) := 2*kernelDualPenalty κ G p.1 p.2
  let R := S ×ˢ (univ : Set X)
  let g := R.indicator φ
  have mR : MeasurableSet R := hS.prod MeasurableSet.univ
  have hm : ((ℒ).prod V).restrict R = dualPairMeasure S := by
    exact (Measure.restrict_prod_eq_prod_univ S).symm
  have mg : Measurable g := (mN.const_mul 2).indicator mR
  have ng (p : X×X) : 0 ≤ g p := by
    by_cases hp : p ∈ R
    · rw [show g = R.indicator φ from rfl,indicator_of_mem hp]
      exact mul_nonneg (by norm_num) (div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) (by norm_num))
    · rw [show g = R.indicator φ from rfl,indicator_of_notMem hp]
  have i' : IntegrableOn φ R ((ℒ).prod V) := by
    unfold IntegrableOn
    rw [hm]
    exact iN.const_mul 2
  have ig' : Integrable g ((ℒ).prod V) := (integrable_indicator_iff mR).mpr i'
  have E : ∀ x z, g (x,z) = S.indicator (fun x' ↦ 2*kernelDualPenalty κ G x' z) x := by
    intro x z
    by_cases h : x ∈ S <;> simp [g,R,φ,h]
  have L := lmtv_dir_upper_from_average_with_remainder hΩ hd cost ht iQ mg ng ig' ir
    (by simpa only [E] using seg)
  have sum := kernelDualPenalty_integral κ G ig iN
  have eq : (∫ p, g p ∂(ℒ).prod V) = lmtvCd d *
      (∫ p : X×Y, ∑ i, ‖G p i‖^2 ∂((ℒ).restrict S).compProd κ) := by
    rw [show g = _ from rfl, integral_indicator mR, hm]
    unfold φ
    rw [integral_const_mul,sum]
    ring
  refine L.trans_eq ?_
  rw [eq]
  congr 1
  field_simp [(lmtvCd_pos hd).ne'] <;> ring

#print axioms lmtv_dir_upper_from_kinetic_with_remainder
end
end WassersteinHarmonicMapUniqueness
