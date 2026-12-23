import MathProofs.WassersteinDualShiftIdentity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Discrete integration by parts for source-indexed probability laws,
without assuming an absolutely continuous law in the target variable. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Z : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Z] {m : Measure X} [IsAddHaarMeasure m]

def dualKernelTest (κ : Kernel X Z) (f : X×Z → ℝ) (x y : X) : ℝ :=
  ∫ z, f (x,z) ∂κ y

theorem dualKernelTest_meas (κ : Kernel X Z) [IsMarkovKernel κ]
    {f : X×Z → ℝ} (mf : Measurable f) :
    Measurable (fun p : X×X ↦ dualKernelTest κ f p.1 p.2) := by
  let κ' : Kernel (X×X) Z := κ.comap Prod.snd measurable_snd
  haveI : IsMarkovKernel κ' := inferInstance
  change Measurable (fun p : X×X ↦ ∫ z, f (p.1,z) ∂κ p.2)
  have m : StronglyMeasurable (fun p : (X×X)×Z ↦ f (p.1.1,p.2)) :=
    (mf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  exact (m.integral_kernel_prod_right' (κ := κ')).measurable

theorem dualKernelTest_norm (κ : Kernel X Z) [IsMarkovKernel κ]
    {f : X×Z → ℝ} {B : ℝ} (bd : ∀ p, ‖f p‖ ≤ B) (x y : X) :
    ‖dualKernelTest κ f x y‖ ≤ B := by
  unfold dualKernelTest
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ:=κ y) (ae_of_all _ (fun z ↦ bd (x,z)))

theorem compact_dual_kernel_ibp {C Ω : Set X} (hC : IsCompact C) (hΩ : MeasurableSet Ω)
    (κ : Kernel X Z) [IsMarkovKernel κ] (f : X×Z → ℝ) (mf : Measurable f)
    {B : ℝ} (bd : ∀ p, ‖f p‖ ≤ B) (sf : ∀ x ∉ C, ∀ y, f (x,y) = 0)
    {a : X} (sub : C ⊆ Ω) (pl : ∀ x ∈ C, x+a ∈ Ω) :
    (∫ x in Ω ∩ (fun x : X ↦ x+a) ⁻¹' Ω,
        (dualKernelTest κ f x (x+a) - dualKernelTest κ f x x) ∂m) =
      ∫ x in Ω, ∫ y, (f (x-a,y)-f (x,y)) ∂κ x ∂m := by
  let F := dualKernelTest κ f
  have mF := dualKernelTest_meas κ mf
  have supp : ∀ x ∉ C, ∀ y, F x y = 0 := by
    intro x hx y
    simp only [F,dualKernelTest,sf x hx,integral_zero]
  have int (g : X → X) (mg : Measurable g) : Integrable (fun x ↦ F x (g x)) m := by
    let u (x : X) := F x (g x)
    have mu : Measurable u := mF.comp (measurable_id.prodMk mg)
    haveI : IsFiniteMeasure (m.restrict C) := ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    have i : IntegrableOn u C m :=
      Integrable.of_bound mu.aestronglyMeasurable B (ae_of_all _ fun x ↦ dualKernelTest_norm κ bd x (g x))
    have j := (integrable_indicator_iff hC.measurableSet).2 i
    refine j.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ C
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (supp x hx (g x)).symm
  have eq := moving_shift_discrete_ibp (m:=m) hΩ sub pl F supp
    (int _ (continuous_id.add continuous_const).measurable) (int _ measurable_id)
  rw [eq]
  apply integral_congr_ae
  exact ae_of_all _ (fun x ↦ by
    have i (u : X) : Integrable (fun y ↦ f (u,y)) (κ x) :=
      Integrable.of_bound (mf.comp measurable_prodMk_left).aestronglyMeasurable B
        (ae_of_all _ fun y ↦ bd (u,y))
    exact (integral_sub (i _) (i _)).symm)

#print axioms dualKernelTest_meas
#print axioms compact_dual_kernel_ibp
end
end WassersteinHarmonicMapUniqueness
