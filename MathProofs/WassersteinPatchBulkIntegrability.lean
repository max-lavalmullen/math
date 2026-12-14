import MathProofs.WassersteinLocalizedGreenRellichFields
import MathProofs.WassersteinWeightedL2Integrals
import MathProofs.WassersteinDistributionDQ

/-! Localized bulk fields are integrable using the actual Green L²
graph, even though Green has a pole and need not be smooth globally. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem sourceTraceDivergence_continuousOn {U : Set E} (oU : IsOpen U) {F : E → E}
    (Fs : ContDiffOn ℝ 1 F U) : ContinuousOn (sourceTraceDivergence F) U := by
  unfold sourceTraceDivergence
  refine continuousOn_finset_sum _ (fun j _ => ?_)
  exact ((Fs.continuousOn_fderiv_of_isOpen oU le_rfl).clm_apply continuousOn_const).inner
    continuousOn_const

theorem scalar_local_product_continuousOn {D K : Set E} (kc : IsClosed K)
    {u w : E → ℝ} (wc : Continuous w) (w0 : ∀ x ∉ K, w x = 0)
    (uc : ∀ x ∈ D ∩ K, ContinuousAt u x) :
    ContinuousOn (fun x => w x*u x) D := by
  intro x hx
  by_cases hk : x ∈ K
  · exact ((wc.continuousAt).mul (uc x ⟨hx,hk⟩)).continuousWithinAt
  · have ev : (fun x => w x*u x) =ᶠ[𝓝 x] (fun _ : E => (0:ℝ)) := by
      filter_upwards [kc.isOpen_compl.mem_nhds hk] with y hy
      rw [w0 y hy,zero_mul]
    exact (continuousAt_const.congr ev.symm).continuousWithinAt

theorem weak_rellich_bulk_integrable {D P : Set E} (oD : IsOpen D) (mP : MeasurableSet P)
    {u χ : E → ℝ} (cs : ContDiff ℝ 1 χ) (cc : HasCompactSupport χ)
    (us : ∀ x ∈ D ∩ tsupport χ, ContDiffAt ℝ 2 u x)
    (sub : D ∩ tsupport χ ⊆ P) (G : Lp E 2 ℒ)
    (agree : gradient u =ᵐ[(ℒ).restrict P] ⇑G) (b : E) :
    IntegrableOn (fun x => 3*‖b‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2) D ℒ := by
  let w (x : E) := 3*‖b‖*‖fderiv ℝ χ x‖
  let f (x : E) := w x*‖gradient u x‖^2
  have wc : Continuous w := continuous_const.mul (cs.continuous_fderiv le_rfl).norm
  have wz (x : E) (hx : x ∉ tsupport χ) : w x = 0 := by
    simp [w,fderiv_of_notMem_tsupport ℝ hx]
  have sm : ContinuousOn f D := scalar_local_product_continuousOn (isClosed_tsupport χ) wc wz
    (fun x hx => (gradient_contDiffAt_one_of_two (us x hx)).continuousAt.norm.pow 2)
  obtain ⟨M,bd⟩ := (cc.fderiv ℝ).exists_bound_of_continuous (cs.continuous_fderiv le_rfl)
  have A : Integrable (fun x => ‖G x‖^2) ℒ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have dom : Integrable (fun x => (3*‖b‖*M)*‖G x‖^2) ((ℒ).restrict D) :=
    (A.const_mul (3*‖b‖*M)).integrableOn
  apply dom.mono' (sm.aestronglyMeasurable oD.measurableSet)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bd 0)
  filter_upwards [ae_restrict_mem oD.measurableSet,
    ae_mono Measure.restrict_le_self ((ae_restrict_iff' mP).mp agree)] with x hx h
  by_cases K : x ∈ tsupport χ
  · change ‖w x*‖gradient u x‖^2‖ ≤ (3*‖b‖*M)*‖G x‖^2
    rw [h (sub ⟨hx,K⟩),Real.norm_of_nonneg (mul_nonneg (by dsimp [w]; positivity) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bd x) (by positivity)) (sq_nonneg _)
  · change ‖w x*‖gradient u x‖^2‖ ≤ (3*‖b‖*M)*‖G x‖^2
    rw [wz x K,zero_mul,norm_zero]
    positivity

theorem weak_green_bulk_integrable {D P : Set E} (oD : IsOpen D) (mP : MeasurableSet P)
    {u f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (us : ∀ x ∈ D ∩ tsupport f, ContinuousAt u x)
    (sub : D ∩ tsupport f ⊆ P) (v : Lp ℝ 2 ℒ)
    (agree : u =ᵐ[(ℒ).restrict P] ⇑v) :
    IntegrableOn (fun x => u x*Δ f x) D ℒ := by
  let w := Δ f
  have wC : Continuous w := by
    change Continuous (Δ f)
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finset_sum _ (fun _ _ =>
      (continuous_eval_const _).comp (((contDiff_infty.mp fs) 2).continuous_iteratedFDeriv le_rfl))
  have ws (x : E) (hx : x ∉ tsupport f) : w x = 0 := by
    rw [show w = Δ f from rfl,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hz : iteratedFDeriv ℝ 2 f x = 0 := by
      by_contra h
      exact hx (support_iteratedFDeriv_subset 2 h)
    simp [hz]
  have wK : HasCompactSupport w :=
    HasCompactSupport.intro' fc.isCompact (isClosed_tsupport f) ws
  have lw : MemLp w 2 ℒ := wC.memLp_of_hasCompactSupport wK
  have I : Integrable (fun x => v x*w x) ℒ := real_memLp_mul_integrable (Lp.memLp v) lw
  have he : (fun x => v x*w x) =ᵐ[(ℒ).restrict D] (fun x => u x*Δ f x) := by
    filter_upwards [ae_restrict_mem oD.measurableSet,
      ae_mono Measure.restrict_le_self ((ae_restrict_iff' mP).mp agree)] with x hx h
    by_cases tk : x ∈ tsupport f
    · rw [h (sub ⟨hx,tk⟩)]
    · simp [ws x tk,show Δ f x = w x from rfl]
  exact I.integrableOn.congr he

theorem weak_patch_cutoff_gradient_sq_integrable {D P : Set E}
    (oD : IsOpen D) (mP : MeasurableSet P)
    {u ψ : E → ℝ} (ps : Continuous ψ) (pc : HasCompactSupport ψ)
    (us : ∀ x ∈ D ∩ tsupport ψ, ContDiffAt ℝ 2 u x)
    (sub : D ∩ tsupport ψ ⊆ P) (G : Lp E 2 ℒ)
    (agree : gradient u =ᵐ[(ℒ).restrict P] ⇑G) :
    IntegrableOn (fun x => (ψ x)^2*‖gradient u x‖^2) D ℒ := by
  have sm : ContinuousOn (fun x => (ψ x)^2*‖gradient u x‖^2) D :=
    scalar_local_product_continuousOn (isClosed_tsupport ψ) (ps.pow 2)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      (fun x hx => (gradient_contDiffAt_one_of_two (us x hx)).continuousAt.norm.pow 2)
  obtain ⟨M,bM⟩ := pc.exists_bound_of_continuous ps
  have A : Integrable (fun x => ‖G x‖^2) ℒ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  apply (A.const_mul (M^2)).integrableOn.mono' (sm.aestronglyMeasurable oD.measurableSet)
  filter_upwards [ae_restrict_mem oD.measurableSet,
    ae_mono Measure.restrict_le_self ((ae_restrict_iff' mP).mp agree)] with x hx h
  by_cases K : x ∈ tsupport ψ
  · rw [h (sub ⟨hx,K⟩),Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have j := pow_le_pow_left₀ (norm_nonneg _) (bM x) 2
    rw [Real.norm_eq_abs,sq_abs] at j
    exact mul_le_mul_of_nonneg_right j (sq_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport K,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,norm_zero]
    positivity

#print axioms weak_rellich_bulk_integrable
#print axioms weak_green_bulk_integrable
end
end WassersteinHarmonicMapUniqueness
