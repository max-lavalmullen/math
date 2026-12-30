import MathProofs.DecisionStoppingGeneralPayoffActual
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
variable {Ω S A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

def stateCap (S:Type*) [Fintype S]:ℝ:=1-1/(Fintype.card S:ℝ)
def stateReward (u:S→A→ℝ) (basis:S→Ω→ℝ) (a:A) (x:Ω):ℝ:=∑ s,basis s x*u s a
def stateOffset (M:S→ℝ) (basis:S→Ω→ℝ) (x:Ω):ℝ:=∑ s,basis s x*M s-stateCap S

theorem stateCap_bounds (HC:2≤Fintype.card S):0<stateCap S ∧ stateCap S≤1:=by
  have H:(2:ℝ)≤Fintype.card S:=by exact_mod_cast HC
  have P:0<(Fintype.card S:ℝ):=by linarith
  have Q:1/(Fintype.card S:ℝ)≤1/2:=(div_le_iff₀ P).2 (by linarith)
  unfold stateCap
  constructor <;> linarith [div_nonneg (show (0:ℝ)≤1 by norm_num) P.le]

theorem state_offset_integrable (M:S→ℝ) (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ):
    Integrable (stateOffset M basis) μ:=by
  unfold stateOffset
  exact (integrable_finset_sum _ (fun s _=>(BI s).mul_const _)).sub (integrable_const _)

theorem state_offset_bound (M:S→ℝ) (basis:S→Ω→ℝ)
    (MN:∀ s,0≤M s ∧ M s≤1) (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x)
    (BT:∀ᵐ x ∂μ,∑ s,basis s x=1) (HC:2≤Fintype.card S):
    ∀ᵐ x ∂μ,|stateOffset M basis x|≤1:=by
  have N:∀ᵐ x ∂μ,∀ s,0≤basis s x:=ae_all_iff.mpr BN
  obtain ⟨CP,CU⟩:=stateCap_bounds (S:=S) HC
  filter_upwards [N,BT] with x n t
  have lo:0≤∑ s,basis s x*M s:=sum_nonneg fun s _=>mul_nonneg (n s) (MN s).1
  have hi:(∑ s,basis s x*M s)≤1:=by
    rw [←t]
    exact sum_le_sum fun s _=>by simpa using mul_le_mul_of_nonneg_left (MN s).2 (n s)
  unfold stateOffset
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem state_reward_affine (M:S→ℝ) (u:S→A→ℝ) (basis:S→Ω→ℝ)
    (BT:∀ᵐ x ∂μ,∑ s,basis s x=1) (HC:2≤Fintype.card S) (a:A):
    stateReward u basis a=ᵐ[μ] affineReward (stateOffset M basis) (stateCap S)
      (normalizedReward (fun s a=>M s-u s a) basis) a:=by
  obtain ⟨CP,_⟩:=stateCap_bounds (S:=S) HC
  filter_upwards [BT] with x t
  unfold affineReward stateOffset stateReward normalizedReward
  change _= (∑ s,basis s x*M s)-stateCap S+stateCap S*(∑ s,basis s x*(1-(M s-u s a)/stateCap S))
  rw [mul_sum]
  have E:(∑ s,stateCap S*(basis s x*(1-(M s-u s a)/stateCap S)))=
      ∑ s,(stateCap S*basis s x-basis s x*M s+basis s x*u s a):=by
    apply sum_congr rfl;intro s _
    field_simp [ne_of_gt CP];ring
  rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,t,mul_one]
  ring

/-- Actual original-payoff fixed-date value, without adding an artificial
zero-reward action. -/
theorem state_prefix_real_max (M:S→ℝ) (u:S→A→ℝ) (basis:S→Ω→ℝ)
    (BI:∀ s,Integrable (basis s) μ) (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x)
    (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (Oracle:∀ s,∃ a,M s-u s a=0) (HC:2≤Fintype.card S)
    (F:Filtration ℕ m₀) (i:ℕ):
    let r:=normalizedReward (fun s a=>M s-u s a) basis
    let O:=stateOffset M basis
    ∀ᵐ x ∂μ,
      (∀ a,μ[stateReward u basis a|F i] x≤μ[O|F i] x+stateCap S*menuProcess (μ:=μ) F univ r i x) ∧
      (∃ a,μ[stateReward u basis a|F i] x=μ[O|F i] x+stateCap S*menuProcess (μ:=μ) F univ r i x):=by
  dsimp
  let r:=normalizedReward (fun s a=>M s-u s a) basis
  let O:=stateOffset M basis
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  have H:=normalized_menu_attained (fun s a=>M s-u s a) basis BI BN BT Loss Oracle HC F i
  have J:∀ᵐ x ∂μ,∃ a∈(univ:Finset A),menuProcess (μ:=μ) F univ r i x=μ[r a|F i] x:=by
    filter_upwards [H] with x h
    obtain ⟨a,ha⟩:=h
    exact ⟨a,mem_univ _,ha⟩
  have K:=affine_prefix_attained F univ O (state_offset_integrable M basis BI) (stateCap S) P r
    (normalized_reward_integrable _ basis BI) i J
  have E:∀ᵐ x ∂μ,∀ a,μ[stateReward u basis a|F i] x=μ[affineReward O (stateCap S) r a|F i] x:=
    ae_all_iff.mpr (fun a=>condExp_congr_ae (m:=F i) (state_reward_affine M u basis BT HC a))
  filter_upwards [K,E] with x k e
  constructor
  · intro a
    rw [e a];exact k.1 a (mem_univ _)
  · obtain ⟨a,_,ha⟩:=k.2
    exact ⟨a,(e a).trans ha⟩

theorem state_net_weighted_upper (F:Filtration ℕ m₀) (M:S→ℝ) (u:S→A→ℝ)
    (basis:S→Ω→ℝ) (BI:∀ s,Integrable (basis s) μ)
    (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x) (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (Oracle:∀ s,∃ a,M s-u s a=0) (HC:2≤Fintype.card S)
    (W:ℕ→A→Ω→ℝ) (WI:∀ i a,Integrable (W i a) μ)
    (WA:∀ i a,StronglyMeasurable[F i] (W i a)) (WB:∀ i a,∀ᵐ x ∂μ,0≤W i a x ∧ W i a x≤1)
    (w:ℕ→Ω→ℝ) (EW:∀ i,∀ᵐ x ∂μ,w i x=∑ a,W i a x)
    (wI:∀ i,Integrable (w i) μ) (wA:∀ i,StronglyMeasurable[F i] (w i))
    (wB:∀ i,∀ᵐ x ∂μ,0≤w i x ∧ w i x≤1)
    (wS:∀ i,∀ᵐ x ∂μ,∑ j∈range (i+1),w j x≤1)
    (c:ℕ→ℝ) (C0:c 0=0) (CN:∀ i,0≤c i) (CM:∀ i,c i≤c (i+1))
    (n:ℕ) (Total:∀ᵐ x ∂μ,∑ i∈range (n+1),w i x=1):
    menuNet (μ:=μ) univ (stateReward u basis) W w c n≤
      ∑ i∈range (n+1),compatibilityWeight c (stateCap S) n i*
        affinePrefix (μ:=μ) F univ (stateOffset M basis) (stateCap S)
          (normalizedReward (fun s a=>M s-u s a) basis) i:=by
  let r:=normalizedReward (fun s a=>M s-u s a) basis
  let O:=stateOffset M basis
  obtain ⟨P,_⟩:=stateCap_bounds (S:=S) HC
  have E:menuNet (μ:=μ) univ (stateReward u basis) W w c n=
      menuNet (μ:=μ) univ (affineReward O (stateCap S) r) W w c n:=by
    unfold menuNet
    apply sum_congr rfl;intro i _
    congr 1
    apply sum_congr rfl;intro a _
    apply integral_congr_ae
    filter_upwards [state_reward_affine M u basis BT HC a] with x h
    rw [h]
  rw [E]
  exact affine_net_weighted_upper F univ O (state_offset_integrable M basis BI)
    (state_offset_bound M basis MN BN BT HC) (stateCap S) P r
    (normalized_reward_integrable _ basis BI)
    (normalized_reward_bound _ basis BN BT Loss Oracle HC)
    W WI WA WB w EW wI wA wB wS c C0 CN CM n Total

#print axioms state_net_weighted_upper

#print axioms stateCap_bounds
#print axioms state_reward_affine
#print axioms state_offset_integrable
#print axioms state_offset_bound
#print axioms state_prefix_real_max
end
end DecisionStoppingGeneralPayoff
