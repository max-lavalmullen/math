import MathProofs.DecisionStoppingGeneralPayoffPosterior
import MathProofs.DecisionStoppingCompatibility
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
variable {Ω S A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]

theorem menu_attained (s:Finset A) (f:A→ℝ) (h:∃ a∈s,0≤f a):
    ∃ a∈s,menu s f=f a:=by
  classical
  obtain ⟨a,ha,HA⟩:=h
  obtain ⟨b,hb,HB⟩:=exists_max_image s f ⟨a,ha⟩
  exact ⟨b,hb,le_antisymm (menu_le s f _ (HA.trans (HB a ha)) HB) (le_menu s f b hb)⟩

theorem normalized_reward_integrable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (loss:S→A→ℝ) (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ) (a:A):
    Integrable (normalizedReward loss basis a) μ:=by
  unfold normalizedReward
  exact integrable_finset_sum _ (fun s _=>(BI s).mul_const _)

theorem normalized_reward_bound [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (loss:S→A→ℝ) (basis:S→Ω→ℝ)
    (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x) (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (L:∀ s a,0≤loss s a ∧ loss s a≤1) (Oracle:∀ s,∃ a,loss s a=0)
    (HC:2≤Fintype.card S) (a:A):∀ᵐ x ∂μ,|normalizedReward loss basis a x|≤1:=by
  have N:∀ᵐ x ∂μ,∀ s,0≤basis s x:=ae_all_iff.mpr BN
  filter_upwards [N,BT] with x n t
  obtain ⟨H,_,_⟩:=posterior_normalized_menu (fun s=>basis s x) loss n t L Oracle HC
  unfold normalizedReward
  calc
    |∑ s,basis s x*(1-loss s a/(1-1/(Fintype.card S:ℝ)))| ≤
        ∑ s,|basis s x*(1-loss s a/(1-1/(Fintype.card S:ℝ)))|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s,basis s x:=by
      apply sum_le_sum
      intro s _
      rw [abs_mul,abs_of_nonneg (n s)]
      simpa using mul_le_mul_of_nonneg_left (H s a) (n s)
    _=1:=t

theorem normalized_menu_attained [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (loss:S→A→ℝ) (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ)
    (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x) (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (L:∀ s a,0≤loss s a ∧ loss s a≤1) (Oracle:∀ s,∃ a,loss s a=0)
    (HC:2≤Fintype.card S) (F:Filtration ℕ m₀) (i:ℕ):
    ∀ᵐ x ∂μ,∃ a:A,menuProcess (μ:=μ) F univ (normalizedReward loss basis) i x=
      μ[normalizedReward loss basis a|F i] x:=by
  filter_upwards [normalized_process_real_menu loss basis BI BN BT L Oracle HC F i] with x H
  obtain ⟨a,_,E⟩:=menu_attained (univ:Finset A) (fun a=>μ[normalizedReward loss basis a|F i] x)
    (by obtain ⟨a,ha⟩:=H;exact ⟨a,mem_univ _,ha⟩)
  exact ⟨a,E⟩

/-- The actual affine payoff before normalization. The offset is random
but independent of the chosen action and date. -/
def affineReward (offset:Ω→ℝ) (L:ℝ) (r:A→Ω→ℝ) (a:A) (x:Ω):ℝ := offset x+L*r a x

theorem affine_menu_net [Fintype A] (offset:Ω→ℝ) (OI:Integrable offset μ)
    (OB:∀ᵐ x ∂μ,|offset x|≤1) (L:ℝ) (r:A→Ω→ℝ)
    (RI:∀ a,Integrable (r a) μ) (RB:∀ a,∀ᵐ x ∂μ,|r a x|≤1)
    (s:Finset A) (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WB:∀ i a,∀ᵐ x ∂μ,0≤W i a x ∧ W i a x≤1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a∈s,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wB:∀ i,∀ᵐ x ∂μ,0≤w i x ∧ w i x≤1)
    (n:ℕ) (Total:∀ᵐ x ∂μ,∑ i∈range (n+1),w i x=1) (d:ℕ→ℝ):
    menuNet (μ:=μ) s (affineReward offset L r) W w (fun i=>L*d i) n=
      (∫ x,offset x ∂μ)+L*menuNet (μ:=μ) s r W w d n:=by
  have mulI (f g:Ω→ℝ) (FI:Integrable f μ) (GI:Integrable g μ)
      (FB:∀ᵐ x ∂μ,0≤f x ∧ f x≤1) (GB:∀ᵐ x ∂μ,|g x|≤1):
      Integrable (fun x=>f x*g x) μ:=by
    apply Integrable.of_bound (FI.aestronglyMeasurable.mul GI.aestronglyMeasurable) 1
    filter_upwards [FB,GB] with x F G
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg F.1]
    exact (mul_le_mul_of_nonneg_right F.2 (abs_nonneg _)).trans (by simpa using G)
  have E (i:ℕ) (a:A):(∫ x,W i a x*affineReward offset L r a x ∂μ)=
      (∫ x,W i a x*offset x ∂μ)+L*(∫ x,W i a x*r a x ∂μ):=by
    have H: (fun x=>W i a x*affineReward offset L r a x)=
        (fun x=>W i a x*offset x)+(fun x=>L*(W i a x*r a x)):=by
      funext x;simp [affineReward];ring
    rw [show (∫ x,W i a x*affineReward offset L r a x ∂μ)=∫ x,((fun x=>W i a x*offset x)+(fun x=>L*(W i a x*r a x))) x ∂μ from congrArg (fun f=>∫ x,f x ∂μ) H]
    change (∫ x, W i a x*offset x+L*(W i a x*r a x) ∂μ)=_
    have T:=integral_add (mulI _ _ (WI i a) OI (WB i a) OB) ((mulI _ _ (WI i a) (RI a) (WB i a) (RB a)).const_mul L)
    simpa only [Pi.add_apply,Pi.mul_apply,integral_const_mul] using T
  have G (i:ℕ):(∑ a∈s,∫ x,W i a x*offset x ∂μ)=∫ x,w i x*offset x ∂μ:=by
    rw [←integral_finset_sum _ (fun a _=>mulI _ _ (WI i a) OI (WB i a) OB)]
    apply integral_congr_ae
    filter_upwards [EW i] with x H
    rw [H,sum_mul]
  have H:(∑ i∈range (n+1),∫ x,w i x*offset x ∂μ)=∫ x,offset x ∂μ:=by
    rw [←integral_finset_sum _ (fun i _=>mulI _ _ (wI i) OI (wB i) OB)]
    apply integral_congr_ae
    filter_upwards [Total] with x T
    rw [←sum_mul,T,one_mul]
  unfold menuNet
  simp_rw [E,sum_add_distrib,←mul_sum,G]
  have J:(∑ i∈range (n+1),((∫ x,w i x*offset x ∂μ)+L*(∑ a∈s,∫ x,W i a x*r a x ∂μ)-L*d i*(∫ x,w i x ∂μ)))=
      ∑ i∈range (n+1),((∫ x,w i x*offset x ∂μ)+L*((∑ a∈s,∫ x,W i a x*r a x ∂μ)-d i*(∫ x,w i x ∂μ))):=by
    apply sum_congr rfl;intro i _;ring
  rw [J,sum_add_distrib,←mul_sum,H]

#print axioms normalized_menu_attained
#print axioms normalized_reward_integrable
#print axioms normalized_reward_bound
#print axioms affine_menu_net
end
end DecisionStoppingGeneralPayoff
