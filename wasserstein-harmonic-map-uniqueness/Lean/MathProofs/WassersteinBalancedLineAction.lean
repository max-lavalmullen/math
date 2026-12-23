import MathProofs.WassersteinBalancedLineEquation
import MathProofs.WassersteinSpaceTimeDriftAction
import MathProofs.WassersteinPhaseEuclideanWeak
import MathProofs.WassersteinTransportDualIncrement

/-! The balanced drift's energy is measured in the Euclidean target norm
of the original optimization, not the coordinate sup norm. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1400000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "T" => phaseCoordinatesToEuclidean q

theorem phase_balanced_action_euclidean {s a b ε : ℝ} (hab : a ≤ b)
    (l : Kernel ℝ Y) [IsMarkovKernel l]
    {V : P → Y} (mV : Measurable V) (iV : Integrable V ((phaseLineTime s).compProd l))
    (iA : Integrable (fun p ↦ ‖dualEuclidean q (V p)‖^2) ((phaseLineTime s).compProd l))
    {η : ℝ → ℝ} (ηs : Continuous η) (ηc : HasCompactSupport η)
    (η0 : ∀ u, 0 ≤ η u) (nη : (∫ u, η u ∂volume) = 1)
    (sη : ∀ u ∉ Icc (-ε) ε, η u = 0)
    {χ : Y → ℝ} (χs : Continuous χ) (χc : HasCompactSupport χ)
    (χ0 : ∀ z, 0 ≤ χ z) (nχ : (∫ z, χ z ∂volume) = 1)
    {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) {c : Y → ℝ} (mc : Measurable c)
    (c0 : ∀ z, 0 ≤ c z) :
    let ρ := (phaseLineTime s).compProd l
    let r := phaseBalancedDensity ρ η χ c δ
    let U := phaseBalancedVelocity ρ V η χ c δ
    (∫ t in Ioc a b, ∫ z, r (t,z)*‖dualEuclidean q (U (t,z))‖^2 ∂volume) ≤
      ∫ t in Ioc (a-ε) (b+ε), (Ioc 0 s).indicator
        (fun u ↦ ∫ y, ‖dualEuclidean q (V (u,y))‖^2 ∂l u) t := by
  intro ρ r U
  let W (p : P) : H := dualEuclidean q (V p)
  have mW : Measurable W := (dualEuclidean q).measurable.comp mV
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound ηs ηc
  obtain ⟨D,hD⟩ := compact_fun_uniform_norm_bound χs χc
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hη : ∃ C, 0 ≤ C ∧ ∀ u, η u ≤ C := ⟨C,C0,fun u ↦ (le_abs_self _).trans (hC u)⟩
  have hχ : ∃ D, 0 ≤ D ∧ ∀ z, χ z ≤ D := ⟨D,D0,fun z ↦ (le_abs_self _).trans (hD z)⟩
  have A := spacetime_regularized_drift_action hab l mW iA ηs.measurable η0 hη
    (ηs.integrable_of_hasCompactSupport ηc) nη sη χs.measurable χ0
    (χs.integrable_of_hasCompactSupport χc) nχ hχ δ0 δ1 mc c0
  let w (t : ℝ) (z : Y) (p : P) := χ (z-p.2)*((1-δ)*η (t-p.1))
  let r' (t : ℝ) (z : Y) := (∫ p, w t z p ∂ρ)+δ*c z
  let j' (t : ℝ) (z : Y) := ∫ p, w t z p • W p ∂ρ
  let b' (t : ℝ) (z : Y) := (r' t z)⁻¹ • j' t z
  change (∫ t in Ioc a b, ∫ z, r' t z * ‖b' t z‖^2 ∂volume) ≤ _ at A
  have er (t : ℝ) (z : Y) : r' t z = r (t,z) := by
    change (∫ p, w t z p ∂ρ)+δ*c z = (1-δ)*(∫ p, η (t-p.1)*χ (z-p.2) ∂ρ)+δ*c z
    rw [← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun p ↦ by unfold w; ring
  have ej (t : ℝ) (z : Y) :
      j' t z = T (phaseBalancedMomentum ρ V η χ δ (t,z)) := by
    let g (p : P) := (η (t-p.1)*χ (z-p.2)) • V p
    have m : Continuous (fun p : P ↦ η (t-p.1)*χ (z-p.2)) :=
      (ηs.comp (continuous_const.sub continuous_fst)).mul
        (χs.comp (continuous_const.sub continuous_snd))
    have ig : Integrable g ρ := by
      apply (iV.norm.const_mul (C*D)).mono' (m.aestronglyMeasurable.smul iV.aestronglyMeasurable)
      exact ae_of_all _ fun p ↦ by
        change ‖(η (t-p.1)*χ (z-p.2)) • V p‖ ≤ (C*D)*‖V p‖
        rw [norm_smul,norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hC _) (hD _) (norm_nonneg _) C0) (norm_nonneg _)
    change (∫ p, w t z p • T (V p) ∂ρ) = T ((1-δ) • ∫ p, g p ∂ρ)
    rw [map_smul]
    change (∫ p, w t z p • T (V p) ∂ρ) =
      (1-δ) • ((T).toContinuousLinearMap (∫ p, g p ∂ρ))
    rw [← ContinuousLinearMap.integral_comp_comm _ ig, ← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun p ↦ ?_
    change w t z p • T (V p) = (1-δ) • T (g p)
    rw [show g p = (η (t-p.1)*χ (z-p.2)) • V p from rfl,map_smul,smul_smul]
    congr 1
    unfold w
    ring
  have eb (t : ℝ) (z : Y) : b' t z = dualEuclidean q (U (t,z)) := by
    change (r' t z)⁻¹ • j' t z =
      T ((r (t,z))⁻¹ • phaseBalancedMomentum ρ V η χ δ (t,z))
    rw [er,ej,map_smul]
  simpa only [er,eb] using A

#print axioms phase_balanced_action_euclidean
end
end WassersteinHarmonicMapUniqueness
