import MathProofs.WassersteinKernelDualShift
import MathProofs.WassersteinDualDQ

/-! From truncated forward differences of the laws to the integrated
backward source derivative. The result is simultaneous in averaged
directions and permits singular target laws. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {m : Measure X} [IsAddHaarMeasure m] {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)]
  (ν : Measure X) [IsFiniteMeasure ν] (κ : Kernel X Y) [IsMarkovKernel κ]

def forwardKernelDQ (Ω : Set X) (κ : Kernel X Y) (f : X → X×Y → ℝ)
    (t : ℝ) (p : X×X) : ℝ :=
  Ω.indicator (fun _ ↦ (dualKernelTest κ (f p.1) p.2 (p.2+t • p.1)
    - dualKernelTest κ (f p.1) p.2 p.2)/t) (p.2+t • p.1)

def backwardKernelDQ (f : X → X×Y → ℝ) (t : ℝ) (p : X×(X×Y)) : ℝ :=
  (f p.1 (p.2.1-t • p.1,p.2.2)-f p.1 p.2)/t

theorem forwardKernelDQ_meas (hΩ : MeasurableSet Ω)
    {f : X → X×Y → ℝ} (mf : Measurable (fun p : X×(X×Y) ↦ f p.1 p.2))
    (t : ℝ) : Measurable (forwardKernelDQ Ω κ f t) := by
  let g (p : X×X) := p.2+t • p.1
  have mg : Measurable g := measurable_snd.add (measurable_fst.const_smul t)
  let F (p : (X×X)×Y) := f p.1.1 (p.1.2,p.2)
  have mF : StronglyMeasurable F :=
    (mf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  have mm (h : X×X → X) (mh : Measurable h) :
      Measurable (fun p : X×X ↦ dualKernelTest κ (f p.1) p.2 (h p)) :=
    (mF.integral_kernel_prod_right' (κ:=κ.comap h mh)).measurable
  have s := (((mm g mg).sub (mm Prod.snd measurable_snd)).div_const t).indicator (mg hΩ)
  have eq : forwardKernelDQ Ω κ f t = (g ⁻¹' Ω).indicator
      (fun p ↦ (dualKernelTest κ (f p.1) p.2 (g p)-dualKernelTest κ (f p.1) p.2 p.2)/t) := by
    funext p
    by_cases hz : p.2+t • p.1 ∈ Ω <;> simp [forwardKernelDQ,g,hz]
  rw [eq]
  exact s


theorem forwardKernelDQ_tendsto (hΩ : IsOpen Ω)
    {C : Set X} (hC : IsCompact C) (sub : C ⊆ Ω)
    {f : X → X×Y → ℝ} (mf : Measurable (fun p : X×(X×Y) ↦ f p.1 p.2))
    (D : X → (X×Y) → (X×Y →L[ℝ] ℝ))
    (der : ∀ z p, HasFDerivAt (f z) (D z p) p) {B R : ℝ} {L : ℝ≥0}
    (bounded : ∀ᵐ z ∂ν, ∀ p, ‖f z p‖ ≤ B)
    (lip : ∀ᵐ z ∂ν, LipschitzWith L (f z)) (radii : ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (support : ∀ z x, x ∉ C → ∀ y, f z (x,y) = 0) :
    Tendsto (fun t : ℝ ↦ ∫ p, forwardKernelDQ Ω κ f t p ∂ν.prod (m.restrict Ω))
      (𝓝[>] 0) (𝓝 (∫ p : X×(X×Y), -D p.1 p.2 (p.1,0)
        ∂ν.prod ((m.restrict Ω).compProd κ))) := by
  let η := (m.restrict Ω).compProd κ
  let joint := ν.prod η
  have aeb : ∀ᵐ p : X×(X×Y) ∂joint, ‖p.1‖ ≤ R := by
    have mS : MeasurableSet {p : X×(X×Y) | ‖p.1‖ ≤ R} :=
      measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
    exact (ae_prod_iff_ae_ae (p:=fun p : X×(X×Y) ↦ ‖p.1‖ ≤ R) mS).2 (radii.mono (fun _ hz ↦ ae_of_all _ fun _ ↦ hz))
  have al : ∀ᵐ p : X×(X×Y) ∂joint, LipschitzWith L (f p.1) := by
    rw [show joint = ν.prod η from rfl]
    exact (Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=η)).ae lip
  have Bd := backward_source_dq_integral joint id measurable_id f mf D der al aeb
  have Bm (t : ℝ) : Measurable (backwardKernelDQ f t) := by
    have mX : Measurable (fun p : X×(X×Y) ↦ p.2.1-t • p.1) :=
      (measurable_fst.comp measurable_snd).sub (measurable_fst.const_smul t)
    have mY : Measurable (fun p : X×(X×Y) ↦ p.2.2) := measurable_snd.comp measurable_snd
    exact (((mf.comp (measurable_fst.prodMk (mX.prodMk mY))).sub mf).div_const t)
  have iB (t) (ht : 0 < t) : Integrable (backwardKernelDQ f t) joint :=
    Integrable.of_bound (Bm t).aestronglyMeasurable ((L:ℝ)*R) (by
      filter_upwards [aeb,al] with p hp hl
      exact (backward_source_dq_norm hl p.1 p.2 ht).trans (mul_le_mul_of_nonneg_left hp L.coe_nonneg))
  obtain ⟨r,rp,inside⟩ := source_shift_compact_inside hC hΩ sub
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t*R < r :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      |>.eventually (gt_mem_nhds (by simpa using rp))
  have eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ p, backwardKernelDQ f t p ∂joint) =
      ∫ p, forwardKernelDQ Ω κ f t p ∂ν.prod (m.restrict Ω) := by
    filter_upwards [small,self_mem_nhdsWithin] with t rbound tp
    have tpos : 0<t := tp
    have ab : ∀ᵐ p : X×X ∂ν.prod (m.restrict Ω), ‖forwardKernelDQ Ω κ f t p‖ ≤ (2*B)/t := by
      have mS : MeasurableSet {p : X×X | ‖forwardKernelDQ Ω κ f t p‖ ≤ (2*B)/t} :=
        measurableSet_le (forwardKernelDQ_meas κ hΩ.measurableSet mf t).norm measurable_const
      apply (ae_prod_iff_ae_ae (p:=fun p : X×X ↦ ‖forwardKernelDQ Ω κ f t p‖ ≤ (2*B)/t) mS).2
      filter_upwards [bounded] with z hz
      apply ae_of_all
      intro x
      by_cases hx : x+t • z ∈ Ω
      · simp only [forwardKernelDQ,indicator_of_mem hx,norm_div,Real.norm_of_nonneg tpos.le]
        apply div_le_div_of_nonneg_right _ tpos.le
        rw [two_mul]
        exact (norm_sub_le _ _).trans
          (add_le_add (dualKernelTest_norm κ hz x (x+t • z)) (dualKernelTest_norm κ hz x x))
      · have b0 := (norm_nonneg _).trans (hz (x,(0:Y)))
        simp only [forwardKernelDQ,indicator_of_notMem hx,norm_zero]
        positivity
    have iA : Integrable (forwardKernelDQ Ω κ f t) (ν.prod (m.restrict Ω)) :=
      Integrable.of_bound (forwardKernelDQ_meas κ hΩ.measurableSet mf t).aestronglyMeasurable _ ab
    rw [integral_prod _ (iB t tpos),integral_prod _ iA]
    apply integral_congr_ae
    filter_upwards [bounded,radii,(iB t tpos).prod_right_ae] with z hz zr zi
    have mfz : Measurable (f z) := mf.comp measurable_prodMk_left
    have pl (x) (hx : x ∈ C) : x+t • z ∈ Ω := (inside x hx _ (by
      rw [norm_smul,Real.norm_of_nonneg tpos.le]
      exact ((mul_le_mul_of_nonneg_left zr tpos.le).trans rbound.le))).1
    have ibp := compact_dual_kernel_ibp (m:=m) hC hΩ.measurableSet κ (f z) mfz hz
      (support z) sub pl
    have dp : MeasurableSet ((fun x : X ↦ x+t • z) ⁻¹' Ω) :=
      (continuous_id.add continuous_const).measurable hΩ.measurableSet
    have eqA : (∫ x, forwardKernelDQ Ω κ f t (z,x) ∂m.restrict Ω) =
        (∫ x in Ω ∩ (fun x : X ↦ x+t • z) ⁻¹' Ω,
          (dualKernelTest κ (f z) x (x+t • z)-dualKernelTest κ (f z) x x) ∂m)/t := by
      have E : (fun x ↦ forwardKernelDQ Ω κ f t (z,x)) =
        ((fun x : X ↦ x+t • z) ⁻¹' Ω).indicator (fun x ↦
          (dualKernelTest κ (f z) x (x+t • z)-dualKernelTest κ (f z) x x)/t) := by
        funext x
        by_cases hx : x+t • z ∈ Ω
        · change _ = _; simp [forwardKernelDQ,hx]
        · change _ = _; simp [forwardKernelDQ,hx]
      rw [E,integral_indicator dp,Measure.restrict_restrict dp,inter_comm,integral_div]
    rw [eqA,ibp,Measure.integral_compProd zi,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun x ↦ by simp only [backwardKernelDQ,integral_div])

  exact Bd.congr' eq

#print axioms forwardKernelDQ_meas
#print axioms forwardKernelDQ_tendsto
end
end WassersteinHarmonicMapUniqueness
