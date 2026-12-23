import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The variable-time weak transformation can be proved without a
conditional density: transport each latent noise vector along the same
smooth shift and then integrate. The signed amplitude is smooth even at
zero heat time. -/
open ContinuousLinearMap Function Set MeasureTheory Filter
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def latentHeatShift (b : E → ℝ) (n : H) (z : E × H) : E × H :=
  (z.1,z.2+b z.1 • n)

@[simp] theorem latentHeatShift_neg_comp (b : E → ℝ) (n : H) (z : E × H) :
    latentHeatShift b (-n) (latentHeatShift b n z) = z := by
  apply Prod.ext
  · rfl
  · simp [latentHeatShift]

theorem latentHeatShift_continuous (b : E → ℝ) (hb : Continuous b) (n : H) :
    Continuous (latentHeatShift b n) :=
  continuous_fst.prodMk (continuous_snd.add ((hb.comp continuous_fst).smul continuous_const))

theorem latentHeatShift_contDiff {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (n : H) :
    ContDiff ℝ ∞ (latentHeatShift b n) :=
  contDiff_fst.prodMk (contDiff_snd.add ((hb.comp contDiff_fst).smul contDiff_const))

theorem latentHeatShift_test_support {b : E → ℝ} (cb : Continuous b)
    {ψ : E × H → ℝ} (hc : HasCompactSupport ψ) (n : H) :
    tsupport (ψ ∘ latentHeatShift b n) ⊆ latentHeatShift b (-n) '' tsupport ψ := by
  have K : IsCompact (latentHeatShift b (-n) '' tsupport ψ) :=
    hc.image (latentHeatShift_continuous b cb (-n))
  apply closure_minimal ?_ K.isClosed
  intro z hz
  refine ⟨latentHeatShift b n z, subset_closure ?_, latentHeatShift_neg_comp _ _ _⟩
  exact hz

theorem latentHeatShift_test_domain {b : E → ℝ} (cb : Continuous b)
    {ψ : E × H → ℝ} (hc : HasCompactSupport ψ) (n : H)
    {Ω : Set E} (hΩ : tsupport ψ ⊆ Ω ×ˢ univ) :
    HasCompactSupport (ψ ∘ latentHeatShift b n) ∧
      tsupport (ψ ∘ latentHeatShift b n) ⊆ Ω ×ˢ univ := by
  have K := hc.image (latentHeatShift_continuous b cb (-n))
  have H := latentHeatShift_test_support cb hc n
  refine ⟨K.of_isClosed_subset (isClosed_tsupport _) H, H.trans ?_⟩
  rintro u ⟨z,hz,rfl⟩
  exact ⟨(hΩ hz).1, mem_univ _⟩

theorem latentHeatShift_fderiv_test {b : E → ℝ} (hb : Differentiable ℝ b)
    {ψ : E × H → ℝ} (hψ : Differentiable ℝ ψ) (n : H) (z v : E × H) :
    fderiv ℝ (ψ ∘ latentHeatShift b n) z v =
      fderiv ℝ ψ (latentHeatShift b n z) (v.1,v.2+(fderiv ℝ b z.1 v.1) • n) := by
  let l : E × H →L[ℝ] ℝ := (fderiv ℝ b z.1).comp (fst ℝ E H)
  have A : HasFDerivAt (fun p : E × H ↦ b p.1) l z :=
    (hb z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have T : HasFDerivAt (fun p : E × H ↦ p.2 + b p.1 • n)
      (snd ℝ E H + l.smulRight n) z :=
    hasFDerivAt_snd.add (A.smul_const n)
  have D := (hψ (latentHeatShift b n z)).hasFDerivAt.comp z (hasFDerivAt_fst.prodMk T)
  rw [D.fderiv]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem latentHeatShift_integrable {ρ : Measure (E × H)} {ν : Measure H}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (hn : Integrable (fun n : H ↦ n) ν)
    {V : E × H → H} (hV : Integrable V ρ) (e : E)
    {b : E → ℝ} (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b)
    {ψ : E × H → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun p : (E × H) × H ↦
      fderiv ℝ ψ (latentHeatShift b p.2 p.1)
        (e,V p.1+(fderiv ℝ b p.1.1 e) • p.2)) (ρ.prod ν) := by
  have hD := hψ.continuous_fderiv le_rfl
  have hDb := hb.continuous_fderiv le_rfl
  obtain ⟨B,hB⟩ := (hbc.fderiv_apply ℝ e).exists_bound_of_continuous
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp hDb)
  obtain ⟨C,hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hD
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let M : (E × H) × H → ℝ := fun p ↦ C*(‖e‖ + ‖V p.1‖ + B*‖p.2‖)
  have HV : Integrable (fun p : (E × H) × H ↦ ‖V p.1‖) (ρ.prod ν) := by
    simpa only [mul_one] using hV.norm.mul_prod (integrable_const (μ := ν) (1:ℝ))
  have HN : Integrable (fun p : (E × H) × H ↦ ‖p.2‖) (ρ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ := ρ) (1:ℝ)).mul_prod hn.norm
  have hM : Integrable M (ρ.prod ν) :=
    (((integrable_const ‖e‖).add HV).add (HN.const_mul B)).const_mul C
  apply hM.mono'
  · have hShift : Continuous (fun p : (E × H) × H ↦ latentHeatShift b p.2 p.1) := by
      unfold latentHeatShift
      have cb := hb.continuous
      fun_prop
    have hCoeff : Continuous (fun p : (E × H) × H ↦ fderiv ℝ b p.1.1 e) :=
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp hDb).comp (continuous_fst.comp continuous_fst))
    have hmV : AEStronglyMeasurable (fun p : (E × H) × H ↦ V p.1) (ρ.prod ν) := hV.aestronglyMeasurable.comp_fst
    have hT : AEStronglyMeasurable (fun p : (E × H) × H ↦
        (e,V p.1+(fderiv ℝ b p.1.1 e) • p.2)) (ρ.prod ν) :=
      aestronglyMeasurable_const.prodMk
        (hmV.add (hCoeff.aestronglyMeasurable.smul continuous_snd.aestronglyMeasurable))
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E × H) (F := ℝ)).continuous.comp_aestronglyMeasurable
      ((hD.comp hShift).aestronglyMeasurable.prodMk hT)
  · filter_upwards [] with p
    refine ((fderiv ℝ ψ (latentHeatShift b p.2 p.1)).le_opNorm _).trans ?_
    have hNorm : ‖(e,V p.1+(fderiv ℝ b p.1.1 e) • p.2)‖ ≤
        ‖e‖ + ‖V p.1‖ + B*‖p.2‖ := by
      rw [Prod.norm_def]
      apply max_le
      · exact le_add_of_nonneg_right (mul_nonneg ((norm_nonneg _).trans (hB p.1.1)) (norm_nonneg _)) |>.trans'
          (le_add_of_nonneg_right (norm_nonneg (V p.1)))
      · calc
          _ ≤ ‖V p.1‖ + ‖(fderiv ℝ b p.1.1 e) • p.2‖ := norm_add_le _ _
          _ ≤ ‖V p.1‖ + B * ‖p.2‖ := by
            rw [norm_smul]
            exact add_le_add_left (mul_le_mul_of_nonneg_right (hB p.1.1) (norm_nonneg _)) _
          _ ≤ _ := by linarith [norm_nonneg e]
    exact mul_le_mul (hC _) hNorm (norm_nonneg _) hC₀

theorem latentHeatShift_preserves_weak_form {ρ : Measure (E × H)} {ν : Measure H}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (hn : Integrable (fun n : H ↦ n) ν)
    {V : E × H → H} (hV : Integrable V ρ) (e : E) {Ω : Set E}
    (hweak : ∀ ψ : E × H → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω ×ˢ univ →
      (∫ z, fderiv ℝ ψ z (e,V z) ∂ρ) = 0)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    {ψ : E × H → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hΩ : tsupport ψ ⊆ Ω ×ˢ univ) :
    (∫ p : (E × H) × H, fderiv ℝ ψ (latentHeatShift b p.2 p.1)
      (e,V p.1+(fderiv ℝ b p.1.1 e) • p.2) ∂ρ.prod ν) = 0 := by
  have J := latentHeatShift_integrable hn hV e (hb.of_le (by simp)) hbc (hψ.of_le (by simp)) hc
  rw [integral_prod_symm _ J]
  have H (n : H) :
      (∫ z, fderiv ℝ ψ (latentHeatShift b n z)
        (e,V z+(fderiv ℝ b z.1 e) • n) ∂ρ) = 0 := by
    obtain ⟨C,S⟩ := latentHeatShift_test_domain hb.continuous hc n hΩ
    have T := hweak (ψ ∘ latentHeatShift b n) (hψ.comp (latentHeatShift_contDiff hb n)) C S
    simp_rw [latentHeatShift_fderiv_test (hb.differentiable (by simp))
      (hψ.differentiable (by simp))] at T
    exact T
  simp only [H,integral_zero]

#print axioms latentHeatShift_preserves_weak_form
end
end WassersteinHarmonicMapUniqueness
