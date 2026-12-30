import MathProofs.DecisionStoppingTimingMeasureRobust
import MathProofs.DecisionStoppingTimingMeasureFinal
namespace DecisionStoppingTiming.MeasureCoupling
open MeasureTheory Set Filter Finset
open scoped MeasureTheory ENNReal
noncomputable section
universe u
variable {X:Type u} [mX:MeasurableSpace X]
open DecisionStoppingTiming.Horizon
theorem actual_policy_fixed_baseline_upper (a b:Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (T:(a+b) Set.univ=1)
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
    (bval:ℝ) (BC:1/2≤bval ∧ bval≤1) (BV:∀ k,(∫ x,Z k x ∂(a+b))≤2*bval-1+2*c k):
    actualNet a b u v c n-bval≤fixedBaselineBound (fun k=>2*c k) (2*bval-1) n/2:=by
  let μ:=a+b
  let w:ℕ→X→ℝ:=fun k=>u k+v k
  haveI : IsProbabilityMeasure μ:=⟨T⟩
  have WI:∀ k,Integrable (w k) μ:=fun k=>(UI k).add (VI k)
  have WA:∀ k,StronglyMeasurable[F k] (w k):=fun k=>(UA k).add (VA k)
  have WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1:=fun k=>(B k).mono fun x H=>⟨add_nonneg H.1 H.2.1,H.2.2⟩
  have H:=DecisionStoppingTiming.Measure.measure_fixed_baseline_upper F Z w S ZB WI WB WA WS n
    (fun k=>2*c k) (fun k=>mul_nonneg (by norm_num) (C k)) (by simp [C0])
    (fun k=>by dsimp;linarith only [CM k]) (2*bval-1) BV (by constructor <;> linarith [BC.1,BC.2])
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


variable {A:ℕ→Type u} [∀ k,MeasurableSpace (A k)]
theorem measurable_robust_fixed_baseline_upper (a₀ a₁:∀ k,Measure (A k)) (p₀ p₁:ℝ≥0∞)
    (P₀:p₀≠⊤) (P₁:p₁≠⊤) (E₀:∀ k,a₀ k Set.univ=p₀) (E₁:∀ k,a₁ k Set.univ=p₁)
    (T:p₀+p₁=1) (n:ℕ) (c:ℕ→ℝ) (C:∀ k,0≤c k) (C0:c 0=0)
    (CM:∀ k,c k≤c (k+1)) (bval:ℝ) (BC:1/2≤bval ∧ bval≤1)
    (B:∀ k,1-(overlap (a₀ k) (a₁ k)).toReal-c k≤bval):
    ∃ j₀ j₁:∀ k,Measure (History A k),j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (j₀ (k+1))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (j₁ (k+1))) ∧
      (∀ k,j₀ k Set.univ=p₀) ∧ (∀ k,j₁ k Set.univ=p₁) ∧
      ∀ u v:ℕ→History A n→ℝ,
        (∀ k,StronglyMeasurable[(prefixFiltration (A:=A) n) k] (u k)) →
        (∀ k,StronglyMeasurable[(prefixFiltration (A:=A) n) k] (v k)) →
        (∀ k,Integrable (u k) (j₀ n+j₁ n)) → (∀ k,Integrable (v k) (j₀ n+j₁ n)) →
        (∀ k,∀ᵐ x ∂(j₀ n+j₁ n),0≤u k x ∧ 0≤v k x ∧ u k x+v k x≤1) →
        (∀ k,∀ᵐ x ∂(j₀ n+j₁ n),(∑ i ∈ range (k+1),(u i x+v i x))≤1) →
        (∀ᵐ x ∂(j₀ n+j₁ n),(∑ i ∈ range (n+1),(u i x+v i x))=1) →
        actualNet (j₀ n) (j₁ n) u v c n-bval≤fixedBaselineBound (fun k=>2*c k) (2*bval-1) n/2:=by
  obtain ⟨j₀,j₁,I₀,I₁,J₀,J₁,M₀,M₁,V⟩:=coherent_measurable_family a₀ a₁ p₀ p₁ P₀ P₁ E₀ E₁
  haveI : IsFiniteMeasure (j₀ n):=⟨by rw [M₀];exact lt_top_iff_ne_top.mpr P₀⟩
  haveI : IsFiniteMeasure (j₁ n):=⟨by rw [M₁];exact lt_top_iff_ne_top.mpr P₁⟩
  have MT:(j₀ n+j₁ n) Set.univ=1:=by rw [Measure.add_apply,M₀,M₁,T]
  let F:=prefixFiltration (A:=A) n
  let f:∀ k,History A n→History A (min k n):=fun k=>finiteProjection n k
  have FM:∀ k,Measurable (f k):=fun k=>project_measurable n (min k n) (min_le_right k n)
  have FE:∀ k,F k=MeasurableSpace.comap (f k) inferInstance:=fun k=>rfl
  obtain ⟨Z,S,ZB,ZE,ZM⟩:=posterior_process (j₀ n) (j₁ n) MT f FM F FE
  have EP(k:ℕ):Z k=ᵐ[j₀ n+j₁ n] (fun x=>|(j₀ n+j₁ n)[posteriorSign (j₀ n) (j₁ n)|F k] x|):=by
    have A:=posteriorSign_projection (j₀ n) (j₁ n) (f k) (FM k)
    rw [←FE k] at A
    filter_upwards [ZE k,A] with x H Q
    exact H.trans (congrArg abs Q)
  have BV (k:ℕ):(∫ x,Z k x ∂(j₀ n+j₁ n))≤2*bval-1+2*c k:=by
    rw [ZM k]
    have Q₀:(j₀ n).map (f k)=j₀ (min k n):=project_preserves j₀ a₀ J₀ n (min k n) (min_le_right k n)
    have Q₁:(j₁ n).map (f k)=j₁ (min k n):=project_preserves j₁ a₁ J₁ n (min k n) (min_le_right k n)
    rw [Q₀,Q₁,V]
    have L:=measurable_prefix_benchmark a₀ a₁ p₀ P₀ E₀ c CM bval B (min k n)
    have MON:Monotone c:=monotone_nat_of_le_succ CM
    linarith only [L,MON (min_le_left k n)]
  refine ⟨j₀,j₁,I₀,I₁,J₀,J₁,M₀,M₁,?_⟩
  intro u v UA VA UI VI UB WS WT
  exact actual_policy_fixed_baseline_upper (j₀ n) (j₁ n) MT F Z S ZB EP u v UA VA UI VI UB WS n WT c C C0 CM bval BC BV


#print axioms actual_policy_fixed_baseline_upper
#print axioms measurable_robust_fixed_baseline_upper
end
end DecisionStoppingTiming.MeasureCoupling
