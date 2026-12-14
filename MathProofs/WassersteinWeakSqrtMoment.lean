import MathProofs.WassersteinWeakSqrtRegularization

/-! Remove square-root regularization, including zero second moments.
The Cauchy bound dominates the entire sequence at singular or vanishing fibers. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem rms_grad_pointwise_budget {m L W : ℝ} (hm : 0 ≤ m) (hW : 0 ≤ W)
    (h : L^2 ≤ m*W) {ε : ℝ} (hε : 0 ≤ ε) :
    (L/Real.sqrt (m+ε))^2 ≤ W := by
  by_cases H : m+ε=0
  · simp [H,hW]
  · have p : 0 < m+ε := lt_of_le_of_ne (by positivity) (Ne.symm H)
    rw [div_pow,Real.sq_sqrt p.le]
    apply (div_le_iff₀ p).mpr
    calc
      _ ≤ m*W := h
      _ ≤ W*(m+ε) := by rw [mul_comm W]; exact mul_le_mul_of_nonneg_right (by linarith) hW

theorem weakCoordinate_sqrt_moment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) (e : E) {m L W : E → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (im : LocallyIntegrable m μ) (mm : Measurable m) (mL : Measurable L)
    (iL : Integrable L μ) (iW : Integrable (fun x ↦ Real.sqrt (W x)) μ)
    (bm : ∀ x, m x ∈ Icc 0 R)
    (bw : ∀ᵐ x ∂μ, 0 ≤ W x ∧ (L x)^2 ≤ (m x)*(W x))
    (h : weakDirectionalDerivative μ U e m (fun x ↦ 2*L x)) :
    weakDirectionalDerivative μ U e (fun x ↦ Real.sqrt (m x)) (fun x ↦ L x/Real.sqrt (m x)) ∧
      (∀ᵐ x ∂μ, (L x/Real.sqrt (m x))^2 ≤ W x) := by
  refine ⟨?_,bw.mono fun x hx ↦ by
    simpa only [add_zero] using rms_grad_pointwise_budget (bm x).1 hx.1 hx.2 (ε:=0) le_rfl⟩
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ep (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have e1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact div_le_one (by positivity) |>.2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have e0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  intro ψ hψ hc hs
  let p (x : E) := fderiv ℝ ψ x e
  let φ (n : ℕ) (x : E) := Real.sqrt (m x+ε n)
  let D (n : ℕ) (x : E) := L x/φ n x
  have T (x : E) : Tendsto (fun n ↦ φ n x) atTop (𝓝 (Real.sqrt (m x))) := by
    have Z := tendsto_const_nhds (x:=m x) |>.add e0
    rw [add_zero] at Z
    exact Real.continuous_sqrt.continuousAt.tendsto.comp Z
  have dT : ∀ᵐ x ∂μ, Tendsto (fun n ↦ D n x) atTop (𝓝 (L x/Real.sqrt (m x))) := by
    filter_upwards [bw] with x hx
    by_cases hx0 : m x=0
    · have hxZ : (L x)^2 ≤ 0 := by simpa [hx0] using hx.2
      have hxL : L x=0 := by nlinarith only [hxZ, sq_nonneg (L x)]
      simp [D,hxL]
    · exact tendsto_const_nhds.div (T x)
        (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (bm x).1 (Ne.symm hx0)))
  have pC : Continuous p := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have pK : HasCompactSupport p :=
    (hc.fderiv ℝ).comp_left (g:=fun A : E →L[ℝ] ℝ ↦ A e) (by simp)
  have ip : Integrable p μ := pC.integrable_of_hasCompactSupport pK
  have mφ (n : ℕ) : Measurable (φ n) := (mm.add measurable_const).sqrt
  have mD (n : ℕ) : Measurable (D n) := mL.div (mφ n)
  have M : Integrable (fun x ↦ Real.sqrt (W x)*ψ x) μ := by
    obtain ⟨C,hC⟩ := hc.isCompact.bddAbove_image hψ.continuous.norm.continuousOn
    have B (x : E) : ‖ψ x‖ ≤ max C 0 := by
      by_cases hx : x∈tsupport ψ
      · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]; exact le_max_right _ _
    simpa only [mul_comm] using iW.bdd_mul hψ.continuous.aestronglyMeasurable ⟨max C 0,B⟩
  have tL : Tendsto (fun n ↦ ∫ x,φ n x*p x ∂μ) atTop
      (𝓝 (∫ x,Real.sqrt (m x)*p x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ Real.sqrt (R+1)*‖p x‖)
      (fun n ↦ ((mφ n).mul pC.measurable).aestronglyMeasurable) (ip.norm.const_mul _) ?_ ?_
    · intro n
      exact Eventually.of_forall fun x ↦ by
        rw [norm_mul,Real.norm_eq_abs (φ n x),abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add (bm x).2 (e1 n))) (norm_nonneg _)
    · exact Eventually.of_forall fun x ↦ (T x).mul tendsto_const_nhds
  have tR : Tendsto (fun n ↦ ∫ x,D n x*ψ x ∂μ) atTop
      (𝓝 (∫ x,(L x/Real.sqrt (m x))*ψ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖Real.sqrt (W x)*ψ x‖)
      (fun n ↦ ((mD n).mul hψ.continuous.measurable).aestronglyMeasurable) M.norm ?_ ?_
    · intro n
      filter_upwards [bw] with x hx
      rw [norm_mul,norm_mul,Real.norm_eq_abs (D n x),Real.norm_eq_abs (Real.sqrt (W x)),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.le_sqrt_of_sq_le (by
        simpa only [sq_abs] using (rms_grad_pointwise_budget (bm x).1 hx.1 hx.2 (ep n).le))
    · exact dT.mono fun x hx ↦ hx.mul tendsto_const_nhds
  have H (n : ℕ) : (∫ x,φ n x*p x ∂μ) = -(∫ x,D n x*ψ x ∂μ) :=
    weakCoordinate_sqrt_regularized hU e hR (ep n) im iL bm h ψ hψ hc hs
  have J := tR.neg.congr (fun n ↦ (H n).symm)
  exact tendsto_nhds_unique tL J

#print axioms rms_grad_pointwise_budget
#print axioms weakCoordinate_sqrt_moment
end
end WassersteinHarmonicMapUniqueness
