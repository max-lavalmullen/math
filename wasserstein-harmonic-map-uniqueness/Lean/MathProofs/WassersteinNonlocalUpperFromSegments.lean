import MathProofs.WassersteinDirectionalAverage
import MathProofs.WassersteinNonlocalScaling
import MathProofs.WassersteinDualMetricIntegral
import MathProofs.WassersteinKernelDualNormalization

/-! A sharp comparison between the isotropic nonlocal action and the
actual quadratic kinetic action, once the directional segment estimate
has been established. The segment estimate is explicit, not inferred
from endpoints lying in a potentially nonconvex domain. -/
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

theorem lmtv_dir_upper_from_average {Ω : Set X} (hΩ : MeasurableSet Ω) (hd : 0<d)
    (cost : X → X → ℝ) {t : ℝ} (ht : 0<t)
    (iQ : Integrable (metricDualPair Ω t (fun x z ↦ cost x (x+t • z))) (dualPairMeasure Ω))
    {g : X×X → ℝ} (mg : Measurable g) (ng : ∀ p, 0 ≤ g p)
    (ig : Integrable g ((ℒ).prod V))
    (seg : ∀ᵐ p : X×X ∂dualPairMeasure Ω,
      metricDualPair Ω t (fun x z ↦ cost x (x+t • z)) p ≤
        t^2 * ∫ u, g (p.1+(u*t) • p.2,p.2) ∂directionTime) :
    lmtvDirApprox Ω t cost ≤ (∫ p, g p ∂(ℒ).prod V) / (2*lmtvCd d) := by
  let Q := metricDualPair Ω t (fun x z ↦ cost x (x+t • z))
  let N (p : X×X) := ∫ u : ℝ, g (p.1+(u*t) • p.2,p.2) ∂directionTime
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  obtain ⟨iN,eq⟩ := integral_directional_average ℒ V mg ng ig t
  change Integrable N ((ℒ).prod V) at iN
  change (∫ p, N p ∂(ℒ).prod V) = _ at eq
  have sub : dualPairMeasure Ω ≤ (ℒ).prod V := by
    change ((ℒ).restrict Ω).prod V ≤ (ℒ).prod V
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have step₁ := integral_mono_ae iQ ((iN.mono_measure sub).const_mul (t^2)) seg
  have step₂ : (∫ p, N p ∂dualPairMeasure Ω) ≤ ∫ p, N p ∂(ℒ).prod V :=
    integral_mono_measure sub (ae_of_all _ fun p ↦ integral_nonneg (fun _ ↦ ng _)) iN
  rw [eq] at step₂
  change (∫ p, Q p ∂dualPairMeasure Ω) ≤ ∫ p, t^2 * N p ∂dualPairMeasure Ω at step₁
  rw [integral_const_mul] at step₁
  have B := step₁.trans (mul_le_mul_of_nonneg_left step₂ (sq_nonneg t))
  have p : 0 < 2*lmtvCd d*t^2 := by have c := lmtvCd_pos hd; positivity
  have C := div_le_div_of_nonneg_right B p.le
  rw [lmtv_metric_rescale hΩ _ ht]
  unfold lmtvDirDirectional
  have hI : (∫ p, Q p ∂dualPairMeasure Ω) =
      ∫ x in Ω, ∫ z in sourceBall d, Ω.indicator (fun _ ↦ cost x (x+t • z)) (x+t • z) :=
    integral_prod Q iQ
  rw [← hI]
  refine C.trans_eq ?_
  have c := (lmtvCd_pos hd).ne'
  field_simp [ht.ne',c] <;> ring

theorem lmtv_dir_upper_from_kinetic_segments {Ω S : Set X} (hΩ : MeasurableSet Ω)
    (hS : MeasurableSet S) (hd : 0<d) [IsFiniteMeasure ((ℒ).restrict S)]
    (κ : Kernel X Y) [IsMarkovKernel κ] (G : X×Y → Fin d → H)
    (mN : Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2))
    (iN : Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure S))
    (ig : Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod (((ℒ).restrict S).compProd κ)))
    (cost : X → X → ℝ) {t : ℝ} (ht : 0<t)
    (iQ : Integrable (metricDualPair Ω t (fun x z ↦ cost x (x+t • z))) (dualPairMeasure Ω))
    (seg : ∀ᵐ p : X×X ∂dualPairMeasure Ω,
      metricDualPair Ω t (fun x z ↦ cost x (x+t • z)) p ≤
        t^2 * ∫ u, S.indicator (fun x ↦ 2*kernelDualPenalty κ G x p.2)
          (p.1+(u*t) • p.2) ∂directionTime) :
    lmtvDirApprox Ω t cost ≤ (∫ p, ∑ i, ‖G p i‖^2 ∂((ℒ).restrict S).compProd κ)/2 := by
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
  have L := lmtv_dir_upper_from_average hΩ hd cost ht iQ mg ng ig'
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
  field_simp [(lmtvCd_pos hd).ne'] <;> ring

#print axioms lmtv_dir_upper_from_average
#print axioms lmtv_dir_upper_from_kinetic_segments
end
end WassersteinHarmonicMapUniqueness
