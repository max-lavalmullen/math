import MathProofs.WassersteinWeakScalarChain

/-! Product rule for weakly differentiable bounded fields under the
same local Haar-mollification hypotheses as the scalar chain rule. -/
open ContinuousLinearMap Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem abs_le_of_mem_symmetric {a C : ℝ} (h : a ∈ Icc (-C) C) : |a| ≤ C :=
  abs_le.mpr h

theorem weakDirectionalDerivative_bounded_product {U : Set E} (hU : IsOpen U) (e : E)
    {f g f' g' : E → ℝ}
    (if0 : LocallyIntegrable f μ) (ig0 : LocallyIntegrable g μ)
    (if1 : Integrable f' μ) (ig1 : Integrable g' μ)
    (wf : weakDirectionalDerivative μ U e f f') (wg : weakDirectionalDerivative μ U e g g')
    {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ A) (hg : ∀ᵐ x ∂μ, |g x| ≤ B) :
    weakDirectionalDerivative μ U e (fun x ↦ f x*g x) (fun x ↦ f' x*g x+g' x*f x) := by
  intro ψ hψ hψC hψS
  obtain ⟨δ,hδ,hδU⟩ := hψC.isCompact.exists_cthickening_subset_open hU hψS
  let φ (n : ℕ) := sourceChainBump (E:=E) (δ/2) (half_pos hδ) n
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (δ/2)/((n:ℝ)+1)) atTop (𝓝 0)
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    exact (tendsto_const_nhds (x := δ/2)).div_atTop H
  have hφ' : ∀ᶠ n in atTop, (φ n).rOut ≤ (2:ℝ)*(φ n).rIn :=
    Eventually.of_forall (fun n ↦ by dsimp [φ,sourceChainBump]; linarith)
  have hφδ (n : ℕ) : (φ n).rOut < δ := by
    change (δ/2)/((n:ℝ)+1) < δ
    have L : 1 ≤ (n:ℝ)+1 := by linarith [show 0 ≤ (n:ℝ) by positivity]
    exact (div_le_self (by positivity) L).trans_lt (half_lt_self hδ)
  have hb (n : ℕ) {x : E} (hx : x ∈ tsupport ψ) : closedBall x (φ n).rOut ⊆ U := by
    intro y hy
    apply hδU
    exact thickening_subset_cthickening δ _ (mem_thickening_iff.mpr
      ⟨x,hx,(Metric.mem_closedBall.mp hy).trans_lt (hφδ n)⟩)
  let F (n : ℕ) := mollReal μ (φ n) f
  let G (n : ℕ) := mollReal μ (φ n) g
  let FR (n : ℕ) := mollReal μ (φ n) f'
  let GR (n : ℕ) := mollReal μ (φ n) g'
  have sm {u : E → ℝ} (iu : LocallyIntegrable u μ) (n : ℕ) :
      ContDiff ℝ ∞ (mollReal μ (φ n) u) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (lsmul ℝ ℝ) (φ n).contDiff_normed iu
  have sf (n : ℕ) : ContDiff ℝ ∞ (F n) := sm if0 n
  have sg (n : ℕ) : ContDiff ℝ ∞ (G n) := sm ig0 n
  have BF (n : ℕ) (x : E) : |F n x| ≤ A :=
    abs_le_of_mem_symmetric (mollReal_mem_Icc (φ n) if0 (hf.mono fun _ hx ↦ abs_le.mp hx) x)
  have BG (n : ℕ) (x : E) : |G n x| ≤ B :=
    abs_le_of_mem_symmetric (mollReal_mem_Icc (φ n) ig0 (hg.mono fun _ hx ↦ abs_le.mp hx) x)
  have EF : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hφ' if0
  have EG : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hφ' ig0
  have FD (n : ℕ) {x : E} (hx : x ∈ tsupport ψ) : fderiv ℝ (F n) x e = FR n x :=
    weakDirectionalDerivative_mollify e if0 wf (φ n) x (hb n hx)
  have GD (n : ℕ) {x : E} (hx : x ∈ tsupport ψ) : fderiv ℝ (G n) x e = GR n x :=
    weakDirectionalDerivative_mollify e ig0 wg (φ n) x (hb n hx)
  have FI (n : ℕ) : Integrable (FR n) μ := mollReal_integrable (φ n) if1
  have GI (n : ℕ) : Integrable (GR n) μ := mollReal_integrable (φ n) ig1
  let D (x : E) := fderiv ℝ ψ x e
  have DC : Continuous D := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
    (hψ.continuous_fderiv (by simp))
  have DK : HasCompactSupport D := hψC.fderiv_apply ℝ e
  have DI : Integrable D μ := DC.integrable_of_hasCompactSupport DK
  let L (n : ℕ) (x : E) := (F n x*G n x)*D x
  let R (n : ℕ) (x : E) := FR n x*(G n x*ψ x)
  let S (n : ℕ) (x : E) := GR n x*(F n x*ψ x)
  obtain ⟨P,hP⟩ := hψC.exists_bound_of_continuous hψ.continuous
  have normψ (x : E) : |ψ x| ≤ max P 0 := (show |ψ x| ≤ P by simpa only [Real.norm_eq_abs] using hP x).trans (le_max_left _ _)
  have BI {u a : E → ℝ} (iu : Integrable u μ) (ma : AEStronglyMeasurable a μ)
      {C : ℝ} (b : ∀ᵐ x ∂μ, |a x| ≤ C) : Integrable (fun x ↦ u x*a x) μ := by
    apply (iu.norm.const_mul C).mono' (iu.aestronglyMeasurable.mul ma)
    filter_upwards [b] with x hx
    change ‖u x*a x‖ ≤ C*‖u x‖
    rw [norm_mul, mul_comm C, Real.norm_eq_abs (a x)]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have mψ := hψ.continuous.aestronglyMeasurable (μ:=μ)
  have bCon {u : E → ℝ} {C : ℝ} (C0 : 0 ≤ C) (bu : ∀ᵐ x ∂μ, |u x| ≤ C) :
      ∀ᵐ x ∂μ, |u x*ψ x| ≤ C*max P 0 := by
    filter_upwards [bu] with x hx
    rw [abs_mul]
    exact mul_le_mul hx (normψ x) (abs_nonneg _) C0
  have IR (n : ℕ) : Integrable (R n) μ := BI (FI n)
    ((sg n).continuous.aestronglyMeasurable.mul mψ) (bCon B0 (Eventually.of_forall (BG n)))
  have IS (n : ℕ) : Integrable (S n) μ := BI (GI n)
    ((sf n).continuous.aestronglyMeasurable.mul mψ) (bCon A0 (Eventually.of_forall (BF n)))
  have Y (n : ℕ) : (∫ x,L n x ∂μ) = -((∫ x,R n x ∂μ)+(∫ x,S n x ∂μ)) := by
    let J (x : E) := F n x*G n x
    have JC : ContDiff ℝ ∞ J := (sf n).mul (sg n)
    let A1 (x : E) := fderiv ℝ J x e
    have C1 : Continuous A1 := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      (JC.continuous_fderiv (by simp))
    have IA1 : Integrable (fun x ↦ A1 x*ψ x) μ :=
      (C1.mul hψ.continuous).integrable_of_hasCompactSupport hψC.mul_left
    have IL : Integrable (L n) μ :=
      (JC.continuous.mul DC).integrable_of_hasCompactSupport DK.mul_left
    have IJ : Integrable (fun x ↦ J x*ψ x) μ :=
      (JC.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψC.mul_left
    have T := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ:=μ) IA1 IL IJ (JC.differentiable (by simp)) (hψ.differentiable (by simp))
    have eq (x : E) : A1 x*ψ x = R n x+S n x := by
      by_cases hx : x ∈ tsupport ψ
      · have S1 := ((sf n).differentiable (by simp) x).hasFDerivAt.mul
          ((sg n).differentiable (by simp) x).hasFDerivAt
        change (fderiv ℝ (F n * G n) x) e * ψ x = _
        rw [S1.fderiv]
        simp only [add_apply,smul_apply,smul_eq_mul,FD n hx,GD n hx,R,S]
        ring
      · simp [R,S,image_eq_zero_of_notMem_tsupport hx]
    change (∫ x,L n x ∂μ) = -(∫ x,A1 x*ψ x ∂μ) at T
    rw [integral_congr_ae (Eventually.of_forall eq)] at T
    have ES : (∫ x,R n x+S n x ∂μ) = (∫ x,R n x ∂μ)+(∫ x,S n x ∂μ) :=
      integral_add (IR n) (IS n)
    simpa only [ES] using T
  have LT : Tendsto (fun n ↦ ∫ x,L n x ∂μ) atTop (𝓝 (∫ x,(f x*g x)*D x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ (A*B)*‖D x‖)
      (fun n ↦ (((sf n).continuous.mul (sg n).continuous).mul DC).aestronglyMeasurable)
      (DI.norm.const_mul _)
    · intro n
      exact Eventually.of_forall fun x ↦ by
        simp only [L,norm_mul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (BF n x) (BG n x) (abs_nonneg _) A0) (abs_nonneg _)
    · filter_upwards [EF,EG] with x hx hy
      exact (hx.mul hy).mul tendsto_const_nhds
  have RT : Tendsto (fun n ↦ ∫ x,R n x ∂μ) atTop (𝓝 (∫ x,f' x*(g x*ψ x) ∂μ)) := by
    apply tendsto_integral_mul_of_L1_and_bounded_ae FI if1 (mollReal_L1 hφ ⟨2,hφ'⟩ if1)
      (fun n ↦ (sg n).continuous.aestronglyMeasurable.mul mψ)
      (ig0.aestronglyMeasurable.mul mψ) (C:=B*max P 0) (by positivity)
      (fun n ↦ bCon B0 (Eventually.of_forall (BG n))) (bCon B0 hg)
    filter_upwards [EG] with x hx
    exact hx.mul tendsto_const_nhds
  have ST : Tendsto (fun n ↦ ∫ x,S n x ∂μ) atTop (𝓝 (∫ x,g' x*(f x*ψ x) ∂μ)) := by
    apply tendsto_integral_mul_of_L1_and_bounded_ae GI ig1 (mollReal_L1 hφ ⟨2,hφ'⟩ ig1)
      (fun n ↦ (sf n).continuous.aestronglyMeasurable.mul mψ)
      (if0.aestronglyMeasurable.mul mψ) (C:=A*max P 0) (by positivity)
      (fun n ↦ bCon A0 (Eventually.of_forall (BF n))) (bCon A0 hf)
    filter_upwards [EF] with x hx
    exact hx.mul tendsto_const_nhds
  have W := tendsto_nhds_unique LT ((RT.add ST).neg.congr fun n ↦ (Y n).symm)
  change (∫ x,(f x*g x)*D x ∂μ) = _
  rw [W]
  congr 1
  have Q : (∫ x,f' x*(g x*ψ x)+g' x*(f x*ψ x) ∂μ) =
      (∫ x,f' x*(g x*ψ x) ∂μ)+(∫ x,g' x*(f x*ψ x) ∂μ) :=
    integral_add (BI if1 (ig0.aestronglyMeasurable.mul mψ) (bCon B0 hg))
      (BI ig1 (if0.aestronglyMeasurable.mul mψ) (bCon A0 hf))
  rw [← Q]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ ↦ by ring

#print axioms weakDirectionalDerivative_bounded_product
end
end WassersteinHarmonicMapUniqueness
