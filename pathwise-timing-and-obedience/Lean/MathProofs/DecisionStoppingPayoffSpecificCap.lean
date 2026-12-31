import MathProofs.DecisionStoppingPayoffSigned
import MathProofs.DecisionStoppingGeneralPayoffState
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
variable {Ω S A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
def capReward (L:ℝ) (loss:S→A→ℝ) (basis:S→Ω→ℝ) (a:A) (x:Ω):ℝ:=
  ∑ s,basis s x*(1-loss s a/L)

theorem cap_reward_posterior (L:ℝ) (loss:S→A→ℝ) (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ)
    (F:Filtration ℕ m₀) (i:ℕ) (a:A):
    μ[capReward L loss basis a|F i]=ᵐ[μ]
      fun x=>∑ s,μ[basis s|F i] x*(1-loss s a/L) :=by
  let k (s:S):ℝ:=1-loss s a/L
  have E:=condExp_finset_sum (μ:=μ) (s:=univ) (f:=fun s=>k s • basis s)
    (fun s _=>(BI s).const_mul (k s)) (F i)
  have Q:∀ᵐ x ∂μ,∀ s,μ[k s • basis s|F i] x=k s*μ[basis s|F i] x:=by
    apply ae_all_iff.mpr
    intro s
    exact condExp_smul (k s) (basis s) (F i)
  have R:(capReward L loss basis a)=(∑ s,k s • basis s):=by
    funext x;unfold capReward
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,k]
    apply sum_congr rfl;intro s _;ring
  rw [R]
  filter_upwards [E,Q] with x e q
  rw [e]
  simp only [Finset.sum_apply]
  apply sum_congr rfl;intro s _
  rw [q s];unfold k;ring


theorem cap_reward_integrable (L:ℝ) (loss:S→A→ℝ) (basis:S→Ω→ℝ)
    (BI:∀ s,Integrable (basis s) μ) (a:A):Integrable (capReward L loss basis a) μ:=by
  unfold capReward
  exact integrable_finset_sum _ (fun s _=>(BI s).mul_const _)

theorem cap_reward_upper (L:ℝ) (HL:0<L) (loss:S→A→ℝ) (basis:S→Ω→ℝ)
    (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x) (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (LN:∀ s a,0≤loss s a) (a:A):∀ᵐ x ∂μ,capReward L loss basis a x≤1:=by
  filter_upwards [ae_all_iff.mpr BN,BT] with x n t
  unfold capReward
  conv_rhs => rw [←t]
  apply sum_le_sum
  intro s _
  calc
    basis s x*(1-loss s a/L) ≤ basis s x*1 :=
      mul_le_mul_of_nonneg_left (by linarith [div_nonneg (LN s a) HL.le]) (n s)
    _ = basis s x := mul_one _

/-- A decision-specific cap holds whenever every posterior permits
an action whose expected oracle regret is at most the cap. -/
theorem cap_menu_attained (L:ℝ) (HL:0<L) (loss:S→A→ℝ) (basis:S→Ω→ℝ)
    (BI:∀ s,Integrable (basis s) μ) (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x)
    (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (Cap:∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*loss s a≤L)
    (F:Filtration ℕ m₀) (i:ℕ):
    ∀ᵐ x ∂μ,∃ a:A,menuProcess (μ:=μ) F univ (capReward L loss basis) i x=
      μ[capReward L loss basis a|F i] x:=by
  have E:∀ᵐ x ∂μ,∀ a,μ[capReward L loss basis a|F i] x=
      ∑ s,μ[basis s|F i] x*(1-loss s a/L):=ae_all_iff.mpr (cap_reward_posterior L loss basis BI F i)
  filter_upwards [basis_posterior basis BI BN BT F i,E] with x b e
  obtain ⟨a,ha⟩:=Cap _ b.1 b.2
  have N:0≤μ[capReward L loss basis a|F i] x:=by
    rw [e a]
    simp_rw [mul_sub,mul_one,sum_sub_distrib,←mul_div_assoc,←sum_div,b.2]
    linarith [(div_le_iff₀ HL).2 (show _≤1*L by simpa using ha)]
  obtain ⟨a,_,h⟩:=menu_attained (univ:Finset A) (fun a=>μ[capReward L loss basis a|F i] x)
    ⟨a,mem_univ a,N⟩
  exact ⟨a,h⟩
theorem cap_state_reward_affine (L:ℝ) (CP:0<L) (M:S→ℝ) (u:S→A→ℝ) (basis:S→Ω→ℝ)
    (BT:∀ᵐ x ∂μ,∑ s,basis s x=1) (a:A):
    stateReward u basis a=ᵐ[μ] affineReward ((fun x=>∑ s,basis s x*M s-L)) L
      (capReward L (fun s a=>M s-u s a) basis) a:=by
  filter_upwards [BT] with x t
  unfold affineReward stateReward capReward
  change _= (∑ s,basis s x*M s)-L+L*(∑ s,basis s x*(1-(M s-u s a)/L))
  rw [mul_sum]
  have E:(∑ s,L*(basis s x*(1-(M s-u s a)/L)))=
      ∑ s,(L*basis s x-basis s x*M s+basis s x*u s a):=by
    apply sum_congr rfl;intro s _
    field_simp [ne_of_gt CP];ring
  rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,t,mul_one]
  ring

theorem cap_state_net_weighted_upper (L:ℝ) (P:0<L) (F:Filtration ℕ m₀) (M:S→ℝ) (u:S→A→ℝ)
    (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ)
    (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x) (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a)) (WB:∀ i a,∀ᵐ x ∂μ,0≤W i a x ∧ W i a x≤1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i,∀ᵐ x ∂μ,0≤w i x ∧ w i x≤1)
    (wS:∀ i,∀ᵐ x ∂μ,∑ j∈range (i+1),w j x≤1)
    (c:ℕ→ℝ) (C0:c 0=0) (CN:∀ i,0≤c i) (CM:∀ i,c i≤c (i+1))
    (n:ℕ) (Total:∀ᵐ x ∂μ,∑ i∈range (n+1),w i x=1):
    menuNet (μ:=μ) univ (stateReward u basis) W w c n≤
      ∑ i∈range (n+1),compatibilityWeight c L n i*
        affinePrefix (μ:=μ) F univ ((fun x=>∑ s,basis s x*M s-L)) L
          (capReward L (fun s a=>M s-u s a) basis) i:=by
  let r:=capReward L (fun s a=>M s-u s a) basis
  let O:=(fun x=>∑ s,basis s x*M s-L)
  have E:menuNet (μ:=μ) univ (stateReward u basis) W w c n=
      menuNet (μ:=μ) univ (affineReward O L r) W w c n:=by
    unfold menuNet
    apply sum_congr rfl;intro i _
    congr 1
    apply sum_congr rfl;intro a _
    apply integral_congr_ae
    filter_upwards [cap_state_reward_affine L P M u basis BT a] with x h
    rw [h]
  rw [E]
  exact affine_net_weighted_upper_signed F univ O
    ((integrable_finset_sum _ (fun s _=>(BI s).mul_const (M s))).sub (integrable_const L)) L P r
    (cap_reward_integrable L _ basis BI)
    (cap_reward_upper L P _ basis BN BT (fun s a=>(Loss s a).1))
    W WI WA WB w EW wI wA wB wS c C0 CN CM n Total


#print axioms cap_menu_attained
#print axioms cap_state_net_weighted_upper
end
end DecisionStoppingGeneralPayoff
