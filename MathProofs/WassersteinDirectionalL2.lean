import MathProofs.WassersteinDirectionalFTC
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Strong L² convergence of spatial difference quotients, beginning with
the exact derivative on a C¹ extension. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem realLp_sq_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have hI : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (f x)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hr (x : X) : ‖f x‖ ^ (2 : ℝ) = f x ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    h2]
  simp_rw [hr]
  rw [← one_div, ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt hI]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.IsAddRightInvariant]

def directionalTranslate (a : E) : Lp ℝ 2 μ →+ Lp ℝ 2 μ :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right μ a)

def scalarDQLp (t : ℝ) (z : E) (F : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  t⁻¹ • (directionalTranslate (t • z) F - F)

theorem scalarDQLp_coe (t : ℝ) (z : E) (F : Lp ℝ 2 μ) :
    scalarDQLp t z F =ᵐ[μ] (fun x ↦ scalarDQ F t x z) := by
  unfold scalarDQLp
  have hT := Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right μ (t • z))
  filter_upwards [Lp.coeFn_smul t⁻¹ (directionalTranslate (t • z) F - F),
    Lp.coeFn_sub (directionalTranslate (t • z) F) F, hT] with x hs hb ha
  rw [Pi.smul_apply] at hs
  rw [Pi.sub_apply] at hb
  rw [hs, hb]
  change directionalTranslate (t • z) F x = F (x + t • z) at ha
  rw [ha, scalarDQ]
  exact (div_eq_inv_mul _ _).symm

theorem directionalTranslate_sub_tendsto (G : Lp ℝ 2 μ) (z : E) :
    Tendsto (fun s : ℝ ↦ directionalTranslate (s • z) G - G) (𝓝 0) (𝓝 0) := by
  have hann (s : ℝ) : MeasurePreserving (fun x : E ↦ x + s • z) μ μ :=
    measurePreserving_add_right μ (s • z)
  let T : ℝ → C(E,E) := fun s ↦ ⟨fun x ↦ x+s•z, continuous_id.add continuous_const⟩
  have hc : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × E ↦ p.2 + p.1•z)
    fun_prop
  have hx : directionalTranslate (μ := μ) ((0 : ℝ) • z) G = G := by
    apply Lp.ext
    change Lp.compMeasurePreserving (fun x : E ↦ x + (0 : ℝ) • z) (hann 0) G =ᵐ[μ] G
    exact (Lp.coeFn_compMeasurePreserving G (hann 0)).trans (Eventually.of_forall (by simp [Function.comp_def]))
  have h : Continuous (fun s : ℝ ↦ directionalTranslate (s • z) G) :=
    (continuous_const (y := G)).compMeasurePreservingLp hc hann (by norm_num)
  simpa only [hx, sub_self] using (h.continuousAt (x := (0 : ℝ))).tendsto.sub (tendsto_const_nhds (x := G))

theorem realLp_integral_translation_sq (G : Lp ℝ 2 μ) (a : E) :
    Integrable (fun x ↦ (G (x+a) - G x)^2) μ ∧
      (∫ x, (G (x+a) - G x)^2 ∂μ) = ‖directionalTranslate a G - G‖^2 := by
  have eq : directionalTranslate a G - G =ᵐ[μ] fun x : E ↦ G (x+a) - G x := by
    filter_upwards [Lp.coeFn_sub (directionalTranslate a G) G,
      Lp.coeFn_compMeasurePreserving G (measurePreserving_add_right μ a)] with x h q
    exact h.trans (congrArg (fun y ↦ y-G x) q)
  let F := directionalTranslate a G - G
  have m : MemLp (fun x : E ↦ G (x+a) - G x) 2 μ := (Lp.memLp F).ae_eq eq
  refine ⟨(memLp_two_iff_integrable_sq m.1).1 m, ?_⟩
  rw [← realLp_sq_norm m]
  have hh : m.toLp _ = F := Lp.ext ((MemLp.coeFn_toLp m).trans eq.symm)
  rw [hh]

theorem scalarDQLp_eq (t : ℝ) (z : E) {f : E → ℝ} (hf : MemLp f 2 μ) :
    scalarDQLp t z (hf.toLp f) =ᵐ[μ] (fun x ↦ scalarDQ f t x z) := by
  have hpres := measurePreserving_add_right μ (t • z)
  have he := (hf.coeFn_toLp).comp_tendsto hpres.quasiMeasurePreserving.tendsto_ae
  filter_upwards [scalarDQLp_coe t z (hf.toLp f), hf.coeFn_toLp, he] with x h h1 h2
  change (hf.toLp f) (x + t • z) = f (x + t • z) at h2
  simpa only [scalarDQ, h1, h2] using h

theorem scalarDQLp_smooth_bound
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (mf : MemLp f 2 μ) (z : E)
    (mg : MemLp (fun x ↦ fderiv ℝ f x z) 2 μ) (t : ℝ) (ht : t ≠ 0) :
    ‖scalarDQLp t z (mf.toLp f)‖ ≤ ‖mg.toLp _‖ := by
  have hs := scalarDQ_integral_sq_le hf z ht ((memLp_two_iff_integrable_sq mg.1).1 mg)
  let F := scalarDQLp t z (mf.toLp f)
  have dq := scalarDQLp_eq t z mf
  have he : (∫ x, (F x)^2 ∂μ) = ∫ x, (scalarDQ f t x z)^2 ∂μ :=
    integral_congr_ae (dq.fun_comp (fun r : ℝ ↦ r^2))
  have hm := realLp_sq_norm (Lp.memLp F)
  rw [Lp.toLp_coeFn] at hm
  have hmg := realLp_sq_norm mg
  have H : ‖F‖^2 ≤ ‖mg.toLp _‖^2 := by rw [hm, hmg, he]; exact hs.2
  nlinarith [norm_nonneg F, norm_nonneg (mg.toLp (fun x ↦ fderiv ℝ f x z))]

#print axioms realLp_sq_norm
#print axioms directionalTranslate_sub_tendsto
#print axioms realLp_integral_translation_sq
#print axioms scalarDQLp_smooth_bound
end
end WassersteinHarmonicMapUniqueness
