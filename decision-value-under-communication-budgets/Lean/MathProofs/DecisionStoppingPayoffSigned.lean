import MathProofs.DecisionStoppingGeneralPayoffActual
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
open DecisionStoppingTiming.Horizon
variable {Ω A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
theorem stage_menu_reward_signed (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,r a x ≤ 1)
    (i:ℕ) (w:A→Ω→ℝ) (WI:∀ a,Integrable (w a) μ)
    (WA:∀ a,StronglyMeasurable[F i] (w a))
    (WB:∀ a,∀ᵐ x ∂μ,0 ≤ w a x  ∧  w a x ≤ 1):
    (∑ a∈s,∫ x,w a x*r a x ∂μ)  ≤ 
    ∑ a∈s,∫ x,w a x*menuProcess (μ:=μ) F s r i x ∂μ:=by
  have HZ:=menu_unit_bounds F s r RI RB i
  apply sum_le_sum
  intro a ha
  have I:Integrable (fun x=>w a x*r a x) μ:=by
    apply (RI a).bdd_mul' (WI a).aestronglyMeasurable
    filter_upwards [WB a] with x H
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have EQ:(∫ x,w a x*r a x ∂μ)=∫ x,w a x*μ[r a|F i] x ∂μ:=by
    rw [←integral_condExp (F.le i)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (WA a) I (RI a))
  rw [EQ]
  have I1:Integrable (fun x=>w a x*μ[r a|F i] x) μ:=by
    apply integrable_condExp.bdd_mul' (WI a).aestronglyMeasurable
    filter_upwards [WB a] with x H
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
  have I2:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (WI a) ((menu_submartingale F s r).integrable i) (WB a) HZ
  apply integral_mono_ae I1 I2
  filter_upwards [WB a] with x H
  exact mul_le_mul_of_nonneg_left (le_menu s (fun b=>μ[r b|F i] x) a ha) H.1

theorem menu_net_upper_signed (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,r a x ≤ 1)
    (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a))
    (WB:∀ i a,∀ᵐ x ∂μ,0 ≤ W i a x  ∧  W i a x ≤ 1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a∈s,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i,∀ᵐ x ∂μ,0 ≤ w i x  ∧  w i x ≤ 1)
    (wS:∀ i,∀ᵐ x ∂μ,(∑ j∈range (i+1),w j x) ≤ 1)
    (d:ℕ→ℝ) (D:∀ k,0 ≤ d k) (DM:∀ k,d k ≤ d (k+1)) (n:ℕ):
    menuNet (μ:=μ) s r W w d n  ≤ 
    meanProfileBound (fun i=>∫ x,menuProcess (μ:=μ) F s r i x ∂μ) d n:=by
  let Z:=menuProcess (μ:=μ) F s r
  have S:=menu_submartingale (μ:=μ) F s r
  have ZB:=menu_unit_bounds F s r RI RB
  have ZI:=S.integrable
  have I(i:ℕ)(a:A):Integrable (fun x=>W i a x*Z i x) μ:=
    DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (WI i a) (ZI i) (WB i a) (ZB i)
  have B(i:ℕ):(∑ a∈s,∫ x,W i a x*r a x ∂μ) ≤ ∫ x,w i x*Z i x ∂μ:=by
    have L:=stage_menu_reward_signed F s r RI RB i (W i) (WI i) (WA i) (WB i)
    rw [←integral_finset_sum _ (fun a _=>I i a)] at L
    apply L.trans_eq
    apply integral_congr_ae
    filter_upwards [EW i] with x E
    rw [E,sum_mul]
  have G(i:ℕ):Integrable (fun x=>w i x*(Z i x-d i)) μ:=by
    have L:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (wI i) (ZI i) (wB i) (ZB i)
    convert L.sub ((wI i).mul_const (d i)) using 1
    ext x;simp [Pi.sub_apply, Pi.mul_apply];ring
  have L:menuNet (μ:=μ) s r W w d n ≤ ∫ x,∑ i∈range (n+1),w i x*(Z i x-d i) ∂μ:=by
    unfold menuNet
    rw [integral_finset_sum _ (fun i _=>G i)]
    apply sum_le_sum
    intro i _
    have J:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (wI i) (ZI i) (wB i) (ZB i)
    simp_rw [mul_sub]
    simp only [Pi.mul_apply] at J
    rw [show (∫ x,w i x*Z i x-w i x*d i ∂μ)=(∫ x,w i x*Z i x ∂μ)-(∫ x,w i x*d i ∂μ) from integral_sub J ((wI i).mul_const (d i)),integral_mul_const]
    linarith only [B i]
  exact L.trans (DecisionStoppingTiming.Measure.measure_mean_profile_upper F Z w S ZB wI wB wA wS n d D DM)

theorem menu_net_weighted_upper_signed (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,r a x ≤ 1)
    (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a))
    (WB:∀ i a,∀ᵐ x ∂μ,0 ≤ W i a x  ∧  W i a x ≤ 1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a∈s,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i,∀ᵐ x ∂μ,0 ≤ w i x  ∧  w i x ≤ 1)
    (wS:∀ i,∀ᵐ x ∂μ,(∑ j∈range (i+1),w j x) ≤ 1)
    (d:ℕ→ℝ) (D:∀ k,0 ≤ d k) (DM:∀ k,d k ≤ d (k+1)) (n:ℕ):
    menuNet (μ:=μ) s r W w d n ≤ ∑ i∈range (n+1),dateWeight d n i*(∫ x,menuProcess (μ:=μ) F s r i x ∂μ):=by
  rw [←weighted_profile]
  exact menu_net_upper_signed F s r RI RB W WI WA WB w EW wI wA wB wS d D DM n

theorem affine_menu_net_signed [Fintype A] (offset:Ω→ℝ) (OI:Integrable offset μ)
    (L:ℝ) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ)
    (s:Finset A) (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WB:∀ i a,∀ᵐ x ∂μ,0≤W i a x ∧ W i a x≤1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a∈s,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wB:∀ i,∀ᵐ x ∂μ,0≤w i x ∧ w i x≤1)
    (n:ℕ) (Total:∀ᵐ x ∂μ,∑ i∈range (n+1),w i x=1) (d:ℕ→ℝ):
    menuNet (μ:=μ) s (affineReward offset L r) W w (fun i=>L*d i) n=
      (∫ x,offset x ∂μ)+L*menuNet (μ:=μ) s r W w d n:=by
  have mulI (f g:Ω→ℝ) (FI:Integrable f μ) (GI:Integrable g μ)
      (FB:∀ᵐ x ∂μ,0≤f x ∧ f x≤1):
      Integrable (fun x=>f x*g x) μ:=by
    apply GI.bdd_mul' FI.aestronglyMeasurable
    filter_upwards [FB] with x F
    simpa [Real.norm_eq_abs,abs_of_nonneg F.1] using F.2
  have E (i:ℕ) (a:A):(∫ x,W i a x*affineReward offset L r a x ∂μ)=
      (∫ x,W i a x*offset x ∂μ)+L*(∫ x,W i a x*r a x ∂μ):=by
    have H: (fun x=>W i a x*affineReward offset L r a x)=
        (fun x=>W i a x*offset x)+(fun x=>L*(W i a x*r a x)):=by
      funext x;simp [affineReward];ring
    rw [show (∫ x,W i a x*affineReward offset L r a x ∂μ)=∫ x,((fun x=>W i a x*offset x)+(fun x=>L*(W i a x*r a x))) x ∂μ from congrArg (fun f=>∫ x,f x ∂μ) H]
    change (∫ x, W i a x*offset x+L*(W i a x*r a x) ∂μ)=_
    have T:=integral_add (mulI _ _ (WI i a) OI (WB i a)) ((mulI _ _ (WI i a) (RI a) (WB i a)).const_mul L)
    simpa only [Pi.add_apply,Pi.mul_apply,integral_const_mul] using T
  have G (i:ℕ):(∑ a∈s,∫ x,W i a x*offset x ∂μ)=∫ x,w i x*offset x ∂μ:=by
    rw [←integral_finset_sum _ (fun a _=>mulI _ _ (WI i a) OI (WB i a))]
    apply integral_congr_ae
    filter_upwards [EW i] with x H
    rw [H,sum_mul]
  have H:(∑ i∈range (n+1),∫ x,w i x*offset x ∂μ)=∫ x,offset x ∂μ:=by
    rw [←integral_finset_sum _ (fun i _=>mulI _ _ (wI i) OI (wB i))]
    apply integral_congr_ae
    filter_upwards [Total] with x T
    rw [←sum_mul,T,one_mul]
  unfold menuNet
  simp_rw [E,sum_add_distrib,←mul_sum,G]
  have J:(∑ i∈range (n+1),((∫ x,w i x*offset x ∂μ)+L*(∑ a∈s,∫ x,W i a x*r a x ∂μ)-L*d i*(∫ x,w i x ∂μ)))=
      ∑ i∈range (n+1),((∫ x,w i x*offset x ∂μ)+L*((∑ a∈s,∫ x,W i a x*r a x ∂μ)-d i*(∫ x,w i x ∂μ))):=by
    apply sum_congr rfl;intro i _;ring
  rw [J,sum_add_distrib,←mul_sum,H]

theorem affine_net_weighted_upper_signed [Fintype A] (F:Filtration ℕ m₀) (s:Finset A)
    (offset:Ω→ℝ) (OI:Integrable offset μ)
    (L:ℝ) (HL:0<L) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,r a x≤1)
    (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a)) (WB:∀ i a,∀ᵐ x ∂μ,0≤W i a x ∧ W i a x≤1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a∈s,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i,∀ᵐ x ∂μ,0≤w i x ∧ w i x≤1)
    (wS:∀ i,∀ᵐ x ∂μ,∑ j∈range (i+1),w j x≤1)
    (c:ℕ→ℝ) (C0:c 0=0) (CN:∀ i,0≤c i) (CM:∀ i,c i≤c (i+1))
    (n:ℕ) (Total:∀ᵐ x ∂μ,∑ i∈range (n+1),w i x=1):
    menuNet (μ:=μ) s (affineReward offset L r) W w c n≤
      ∑ i∈range (n+1),compatibilityWeight c L n i*affinePrefix (μ:=μ) F s offset L r i:=by
  let d (i:ℕ):ℝ:=c i/L
  have E:(fun i=>L*d i)=c:=by funext i;dsimp [d];field_simp
  have U:=affine_menu_net_signed offset OI L r RI s W WI WB w EW wI wB n Total d
  rw [E] at U
  rw [U]
  have H:=menu_net_weighted_upper_signed F s r RI RB W WI WA WB w EW wI wA wB wS d
    (fun i=>div_nonneg (CN i) HL.le) (fun i=>div_le_div_of_nonneg_right (CM i) HL.le) n
  apply (add_le_add_left (mul_le_mul_of_nonneg_left H HL.le) _).trans_eq
  unfold affinePrefix compatibilityWeight
  have T:=dateWeight_sum d n (by simp [d,C0])
  simp_rw [mul_add,sum_add_distrib,←sum_mul]
  rw [show (∑ i∈range (n+1),dateWeight (fun j=>c j/L) n i)=1 from T,one_mul]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring


#print axioms affine_net_weighted_upper_signed
end
end DecisionStoppingGeneralPayoff
