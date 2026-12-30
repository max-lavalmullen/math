import MathProofs.DecisionStoppingTimingMeasurePosteriorProcess
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter Finset
open scoped MeasureTheory ENNReal
noncomputable section
variable {X:Type*} [mX:MeasurableSpace X]

/-- Integration against a state measure is integration of its posterior
density against the total trajectory law. -/
theorem state_integral (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (g:X→ℝ):
    (∫ x,g x ∂a)=∫ x,g x*(a.rnDeriv (a+b) x).toReal ∂(a+b):=by
  conv_lhs => rw [←Measure.withDensity_rnDeriv_eq a (a+b)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) g]
  simp [smul_eq_mul,mul_comm]

theorem state_integral_other (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (g:X→ℝ):
    (∫ x,g x ∂b)=∫ x,g x*(b.rnDeriv (a+b) x).toReal ∂(a+b):=by
  conv_lhs => rw [←Measure.withDensity_rnDeriv_eq b (a+b)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) g]
  simp [smul_eq_mul,mul_comm]

theorem posterior_density_real_bounds (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]:
    (∀ᵐ x ∂(a+b),0≤(a.rnDeriv (a+b) x).toReal ∧ (a.rnDeriv (a+b) x).toReal≤1) ∧
    (∀ᵐ x ∂(a+b),0≤(b.rnDeriv (a+b) x).toReal ∧ (b.rnDeriv (a+b) x).toReal≤1):=by
  constructor
  · filter_upwards [posterior_pair_bounds a b] with x H
    exact ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono (by simp:(1:ℝ≥0∞)≠⊤) H.1⟩
  · filter_upwards [posterior_pair_bounds a b] with x H
    exact ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono (by simp:(1:ℝ≥0∞)≠⊤) H.2.1⟩

/-- Actual two-action reward at a stage, where u,v are the conditional-on-
history probabilities of stopping and choosing either of the two actions.
The stopping weights w=u+v inclusive of private survival randomness. -/
theorem stage_reward_upper (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (T:(a+b) univ=1) (F:Filtration ℕ mX) (k:ℕ)
    (u v:X→ℝ) (U:StronglyMeasurable[F k] u) (V:StronglyMeasurable[F k] v)
    (UI:Integrable u (a+b)) (VI:Integrable v (a+b))
    (B:∀ᵐ x ∂(a+b),0≤u x ∧ 0≤v x ∧ u x+v x≤1):
    2*((∫ x,u x ∂a)+(∫ x,v x ∂b))-(∫ x,(u x+v x) ∂(a+b))≤
      ∫ x,(u x+v x)*|(a+b)[posteriorSign a b|F k] x| ∂(a+b):=by
  let μ:=a+b
  let p:X→ℝ:=fun x=>(a.rnDeriv μ x).toReal
  let q:X→ℝ:=fun x=>(b.rnDeriv μ x).toReal
  let g:X→ℝ:=u-v
  let w:X→ℝ:=u+v
  let M:=μ[posteriorSign a b|F k]
  haveI : IsProbabilityMeasure μ:=⟨T⟩
  have P:Integrable p μ:=Measure.integrable_toReal_rnDeriv
  have Q:Integrable q μ:=Measure.integrable_toReal_rnDeriv
  have PB:= (posterior_density_real_bounds a b).1
  have QB:= (posterior_density_real_bounds a b).2
  have UB:∀ᵐ x ∂μ,0≤u x ∧ u x≤1:=B.mono fun x H=>⟨H.1,by linarith [H.2.1,H.2.2]⟩
  have VB:∀ᵐ x ∂μ,0≤v x ∧ v x≤1:=B.mono fun x H=>⟨H.2.1,by linarith [H.1,H.2.2]⟩
  have up:Integrable (u*p) μ:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ UI P UB PB
  have vq:Integrable (v*q) μ:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ VI Q VB QB
  have AB:∀ᵐ x ∂μ,p x+q x=1:=by
    filter_upwards [posterior_pair_bounds a b] with x H
    have A:(a.rnDeriv μ x)≠⊤:=ne_top_of_le_ne_top (by simp) H.1
    have C:(b.rnDeriv μ x)≠⊤:=ne_top_of_le_ne_top (by simp) H.2.1
    change (a.rnDeriv μ x).toReal+(b.rnDeriv μ x).toReal=1
    rw [←ENNReal.toReal_add A C,show a.rnDeriv μ x+b.rnDeriv μ x=1 from H.2.2,ENNReal.toReal_one]
  have G:StronglyMeasurable[F k] g:=U.sub V
  have W:Integrable w μ:=UI.add VI
  have GS:Integrable (g*posteriorSign a b) μ:=by
    apply Integrable.of_bound ((UI.sub VI).aestronglyMeasurable.mul (posteriorSign_integrable a b).aestronglyMeasurable) 1
    filter_upwards [B,posteriorCertainty_bounds a b] with x H C
    change ‖(u x-v x)*posteriorSign a b x‖≤1
    rw [Real.norm_eq_abs,abs_mul]
    have A:|u x-v x|≤1:=abs_le.mpr ⟨by linarith [H.1,H.2.1,H.2.2],by linarith [H.1,H.2.1,H.2.2]⟩
    exact (mul_le_mul_of_nonneg_right A (abs_nonneg _)).trans (by simpa [posteriorCertainty] using C.2)
  have EQ:2*((∫ x,u x ∂a)+(∫ x,v x ∂b))-(∫ x,w x ∂μ)=∫ x,g x*posteriorSign a b x ∂μ:=by
    rw [state_integral a b u,state_integral_other a b v]
    change 2*((∫ x,(u*p) x ∂μ)+(∫ x,(v*q) x ∂μ))-(∫ x,w x ∂μ)=_
    rw [←integral_add up vq,←integral_const_mul]
    have I:Integrable (fun x=>2*((u*p) x+(v*q) x)) μ:=by
      exact (up.add vq).const_mul _
    rw [←integral_sub I W]
    apply integral_congr_ae
    filter_upwards [AB] with x H
    change 2*(u x*p x+v x*q x)-(u x+v x)=(u x-v x)*(p x-q x)
    nlinarith only [congrArg (fun z:ℝ=>z*u x) H,congrArg (fun z:ℝ=>z*v x) H]
  have PE:(∫ x,g x*posteriorSign a b x ∂μ)=∫ x,g x*M x ∂μ:=by
    rw [←integral_condExp (F.le k)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left G GS (posteriorSign_integrable a b))
  have MB:∀ᵐ x ∂μ,|M x|≤1:=by
    have C:=posteriorCertainty_bounds a b
    have L:∀ᵐ x ∂μ,(-1:ℝ)≤posteriorSign a b x:=C.mono fun x H=>(abs_le.mp H.2).1
    have R:∀ᵐ x ∂μ,posteriorSign a b x≤1:=C.mono fun x H=>(abs_le.mp H.2).2
    have L':=condExp_mono (m:=F k) (integrable_const (-1:ℝ)) (posteriorSign_integrable a b) L
    have R':=condExp_mono (m:=F k) (posteriorSign_integrable a b) (integrable_const (1:ℝ)) R
    rw [condExp_const (F.le k)] at L' R'
    filter_upwards [L',R'] with x l r
    exact abs_le.mpr ⟨l,r⟩
  have GI:Integrable (g*M) μ:=by
    apply Integrable.of_bound ((UI.sub VI).aestronglyMeasurable.mul integrable_condExp.aestronglyMeasurable) 1
    filter_upwards [B,MB] with x H C
    change ‖(u x-v x)*M x‖≤1
    rw [Real.norm_eq_abs,abs_mul]
    have A:|u x-v x|≤1:=abs_le.mpr ⟨by linarith [H.1,H.2.1,H.2.2],by linarith [H.1,H.2.1,H.2.2]⟩
    exact (mul_le_mul_of_nonneg_right A (abs_nonneg _)).trans (by simpa using C)
  have WI:Integrable (fun x=>w x*|M x|) μ:=by
    apply Integrable.of_bound (W.aestronglyMeasurable.mul integrable_condExp.abs.aestronglyMeasurable) 1
    filter_upwards [B,MB] with x H C
    change ‖(u x+v x)*|M x|‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith [H.1,H.2.1]) (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_right H.2.2 (abs_nonneg _)).trans (by simpa using C)
  change 2*((∫ x,u x ∂a)+(∫ x,v x ∂b))-(∫ x,w x ∂μ)≤_
  rw [EQ,PE]
  apply integral_mono_ae GI WI
  filter_upwards [B] with x H
  change (u x-v x)*M x≤(u x+v x)*|M x|
  by_cases L:0≤M x
  · rw [abs_of_nonneg L];nlinarith only [mul_nonneg H.2.1 L]
  · rw [abs_of_nonpos (le_of_not_ge L)];nlinarith only [mul_nonpos_of_nonneg_of_nonpos H.1 (le_of_not_ge L)]

#print axioms stage_reward_upper
end
end DecisionStoppingTiming.MeasureCoupling
