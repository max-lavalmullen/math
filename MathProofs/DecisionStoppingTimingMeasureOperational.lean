import MathProofs.DecisionStoppingTimingMeasurePolicy
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Filter Finset
open scoped MeasureTheory ENNReal
noncomputable section
variable {X:Type*} [mX:MeasurableSpace X]
open DecisionStoppingTiming.Horizon

def actualNet (a b:Measure X) (u v:ℕ→X→ℝ) (c:ℕ→ℝ) (n:ℕ):ℝ :=
  ∑ k ∈ range (n+1),((∫ x,u k x ∂a)+(∫ x,v k x ∂b)-c k*(∫ x,(u k x+v k x) ∂(a+b)))

/-- End-to-end interpretation of the certainty upper bound in terms of
the two state-weighted actual action payoffs and actual delay costs. -/
theorem actual_policy_upper (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (T:(a+b) Set.univ=1)
    (F:Filtration ℕ mX) (Z:ℕ→X→ℝ) (S:Submartingale Z F (a+b))
    (ZB:∀ k,∀ᵐ x ∂(a+b),0≤Z k x ∧ Z k x≤1)
    (ZE:∀ k,Z k=ᵐ[a+b] (fun x=>|(a+b)[posteriorSign a b|F k] x|))
    (u v:ℕ→X→ℝ)
    (UA:∀ k,StronglyMeasurable[F k] (u k)) (VA:∀ k,StronglyMeasurable[F k] (v k))
    (UI:∀ k,Integrable (u k) (a+b)) (VI:∀ k,Integrable (v k) (a+b))
    (B:∀ k,∀ᵐ x ∂(a+b),0≤u k x ∧ 0≤v k x ∧ u k x+v k x≤1)
    (WS:∀ k,∀ᵐ x ∂(a+b),(∑ i ∈ range (k+1),(u i x+v i x))≤1)
    (n:ℕ) (WT:∀ᵐ x ∂(a+b),(∑ i ∈ range (n+1),(u i x+v i x))=1)
    (c:ℕ→ℝ) (C:∀ k,0≤c k) (C0:c 0=0) (CM:∀ k,c k≤c (k+1))
    (bval:ℝ) (BV:∀ k,(∫ x,Z k x ∂(a+b))≤2*bval-1+2*c k):
    actualNet a b u v c n-bval≤costVectorBound (fun k=>2*c k) n/2:=by
  let μ:=a+b
  let w:ℕ→X→ℝ:=fun k=>u k+v k
  haveI : IsProbabilityMeasure μ:=⟨T⟩
  have WI:∀ k,Integrable (w k) μ:=fun k=>(UI k).add (VI k)
  have WA:∀ k,StronglyMeasurable[F k] (w k):=fun k=>(UA k).add (VA k)
  have WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1:=fun k=>(B k).mono fun x H=>⟨add_nonneg H.1 H.2.1,H.2.2⟩
  have H:=DecisionStoppingTiming.Measure.measure_cost_vector_upper F Z w S ZB WI WB WA WS n
    (fun k=>2*c k) (fun k=>mul_nonneg (by norm_num) (C k)) (by simp [C0])
    (fun k=>by dsimp;linarith only [CM k]) (2*bval-1) BV
  have Total:(∑ k ∈ range (n+1),∫ x,w k x ∂μ)=1:=by
    rw [←integral_finset_sum _ (fun k _=>WI k)]
    change (∫ x,∑ i ∈ range (n+1),(u i x+v i x) ∂(a+b))=1
    rw [integral_congr_ae WT]
    change (∫ _x:X,(1:ℝ) ∂μ)=1
    simp
  have Stage (k:ℕ):2*((∫ x,u k x ∂a)+(∫ x,v k x ∂b))-(∫ x,w k x ∂μ)≤
    ∫ x,w k x*Z k x ∂μ:=by
    have I:=stage_reward_upper a b T F k (u k) (v k)
      (UA k) (VA k) (UI k) (VI k) (B k)
    have Q:(∫ x,w k x*Z k x ∂μ)=(∫ x,w k x*|μ[posteriorSign a b|F k] x| ∂μ):=by
      apply integral_congr_ae
      filter_upwards [ZE k] with x H
      rw [H]
    exact I.trans_eq Q.symm
  have L (i:ℕ):Integrable (fun x=>w i x*(Z i x-2*c i)) μ:=by
    have A:=DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (WI i) (S.integrable i) (WB i) (ZB i)
    have E:Integrable (fun x=>w i x*(2*c i)) μ:=(WI i).mul_const _
    convert A.sub E using 1
    ext x;simp [Pi.sub_apply,Pi.mul_apply];ring
  have R (i:ℕ):(∫ x,w i x*(Z i x-2*c i) ∂μ)=
       (∫ x,w i x*Z i x ∂μ)-2*c i*(∫ x,w i x ∂μ):=by
    simp_rw [mul_sub]
    have A:Integrable (fun x=>w i x*Z i x) μ:=
      DecisionStoppingDefect.MeasureDensity.unit_mul_integrable _ _ (WI i) (S.integrable i) (WB i) (ZB i)
    have E:Integrable (fun x=>w i x*(2*c i)) μ:=(WI i).mul_const _
    rw [integral_sub A E,integral_mul_const]
    ring
  have Bound:(∑ i ∈ range (n+1),(2*((∫ x,u i x ∂a)+(∫ x,v i x ∂b))-(∫ x,w i x ∂μ)-2*c i*(∫ x,w i x ∂μ)))≤
      ∫ x,∑ i ∈ range (n+1),w i x*(Z i x-2*c i) ∂μ:=by
    rw [integral_finset_sum _ (fun i _=>L i)]
    apply sum_le_sum
    intro i _
    rw [R]
    linarith only [Stage i]
  have EQ:(∑ k ∈ range (n+1),(2*((∫ x,u k x ∂a)+(∫ x,v k x ∂b))-(∫ x,w k x ∂μ)-2*c k*(∫ x,w k x ∂μ)))=
      2*actualNet a b u v c n-1:=by
    unfold actualNet
    rw [mul_sum,←Total,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    change _ = 2*((∫ x,u i x ∂a)+(∫ x,v i x ∂b)-c i*(∫ x,w i x ∂μ))-(∫ x,w i x ∂μ)
    ring
  rw [EQ] at Bound
  linarith only [Bound,H]

#print axioms actual_policy_upper
end
end DecisionStoppingTiming.MeasureCoupling
