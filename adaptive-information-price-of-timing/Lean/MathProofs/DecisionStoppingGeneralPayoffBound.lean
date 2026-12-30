import MathProofs.DecisionStoppingGeneralPayoff
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
open DecisionStoppingTiming.Horizon
variable {Ω A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]

def menuNet (s:Finset A) (r:A→Ω→ℝ) (W:ℕ→A→Ω→ℝ) (w:ℕ→Ω→ℝ) (d:ℕ→ℝ) (n:ℕ):ℝ :=
  ∑ i∈range (n+1),((∑ a∈s, ∫ x,W i a x*r a x ∂μ)-d i*(∫ x,w i x ∂μ))

theorem menu_net_upper (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,|r a x| ≤ 1)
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
  have ZB:=menu_unit_bounds F s r RI (fun a=>(RB a).mono fun x H=>(le_abs_self _).trans H)
  have ZI:=S.integrable
  have I(i:ℕ)(a:A):Integrable (fun x=>W i a x*Z i x) μ:=
    DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (WI i a) (ZI i) (WB i a) (ZB i)
  have B(i:ℕ):(∑ a∈s,∫ x,W i a x*r a x ∂μ) ≤ ∫ x,w i x*Z i x ∂μ:=by
    have L:=stage_menu_reward F s r RI RB i (W i) (WI i) (WA i) (WB i)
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

/-- The mean-profile bound as a weighted sum of fixed-date values. -/
def dateWeight (d:ℕ→ℝ) (n i:ℕ):ℝ:=
  max 0 (1-d i)-(if i<n then max 0 (1-d (i+1)) else 0)

theorem dateWeight_nonneg (d:ℕ→ℝ) (DM:∀ k,d k ≤ d (k+1)) (n i:ℕ):
    0 ≤ dateWeight d n i:=by
  unfold dateWeight
  split_ifs
  · apply sub_nonneg.mpr;apply max_le_max le_rfl;linarith [DM i]
  · simp

theorem weighted_profile (v d:ℕ→ℝ) (n:ℕ):
    meanProfileBound v d n=∑ i∈range (n+1),dateWeight d n i*v i:=by
  induction n with
  |zero=>simp [meanProfileBound,dateWeight,revealTimeMass]
  |succ n ih=>
    unfold meanProfileBound at ih ⊢
    rw [sum_range_succ,ih]
    conv_rhs => rw [sum_range_succ]
    have E:(∑ i∈range (n+1),dateWeight d (n+1) i*v i)=
        (∑ i∈range (n+1),dateWeight d n i*v i)-max 0 (1-d (n+1))*v n:=by
      rw [sum_range_succ]
      conv_rhs => rw [sum_range_succ]
      have J:(∑ i∈range n,dateWeight d (n+1) i*v i)=∑ i∈range n,dateWeight d n i*v i:=by
        apply sum_congr rfl;intro i hi
        have U:=mem_range.mp hi
        simp [dateWeight,U,show i<n+1 by omega]
      rw [J]
      simp [dateWeight]
      ring
    rw [E]
    simp [dateWeight,revealTimeMass]
    ring

theorem dateWeight_sum (d:ℕ→ℝ) (n:ℕ) (D0:d 0=0):
    ∑ i∈range (n+1),dateWeight d n i=1:=by
  have H:=weighted_profile (fun _=>1) d n
  simp only [mul_one] at H
  unfold meanProfileBound at H
  rw [sum_range_succ'] at H
  simp [revealTimeMass,D0] at H
  exact H.symm

theorem menu_net_weighted_upper (F:Filtration ℕ m₀) (s:Finset A) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,|r a x| ≤ 1)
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
  exact menu_net_upper F s r RI RB W WI WA WB w EW wI wA wB wS d D DM n

#print axioms menu_net_upper
#print axioms weighted_profile
#print axioms dateWeight_nonneg
#print axioms dateWeight_sum
#print axioms menu_net_weighted_upper
end
end DecisionStoppingGeneralPayoff
