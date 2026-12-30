import MathProofs.DecisionStoppingPayoffSpecificCap
namespace DecisionStoppingGeneralPayoff
noncomputable section
open MeasureTheory Filter Finset
open scoped MeasureTheory
variable {Ω S A:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
theorem cap_state_prefix_real_max (L:ℝ) (P:0<L) (M:S→ℝ) (u:S→A→ℝ) (basis:S→Ω→ℝ)
    (BI:∀ s,Integrable (basis s) μ) (BN:∀ s,∀ᵐ x ∂μ,0≤basis s x)
    (BT:∀ᵐ x ∂μ,∑ s,basis s x=1)
    (MN:∀ s,0≤M s ∧ M s≤1)
    (Loss:∀ s a,0≤M s-u s a ∧ M s-u s a≤1)
    (Cap:∀ p:S→ℝ,(∀ s,0≤p s)→(∑ s,p s)=1→∃ a,∑ s,p s*(M s-u s a)≤L)
    (F:Filtration ℕ m₀) (i:ℕ):
    let r:=capReward L (fun s a=>M s-u s a) basis
    let O:=(fun x=>∑ s,basis s x*M s-L)
    ∀ᵐ x ∂μ,
      (∀ a,μ[stateReward u basis a|F i] x≤μ[O|F i] x+L*menuProcess (μ:=μ) F univ r i x) ∧
      (∃ a,μ[stateReward u basis a|F i] x=μ[O|F i] x+L*menuProcess (μ:=μ) F univ r i x):=by
  dsimp
  let r:=capReward L (fun s a=>M s-u s a) basis
  let O:=(fun x=>∑ s,basis s x*M s-L)
  have H:=cap_menu_attained L P (fun s a=>M s-u s a) basis BI BN BT Cap F i
  have J:∀ᵐ x ∂μ,∃ a∈(univ:Finset A),menuProcess (μ:=μ) F univ r i x=μ[r a|F i] x:=by
    filter_upwards [H] with x h
    obtain ⟨a,ha⟩:=h
    exact ⟨a,mem_univ _,ha⟩
  have K:=affine_prefix_attained F univ O ((integrable_finset_sum _ (fun s _=>(BI s).mul_const (M s))).sub (integrable_const L)) L P r
    (cap_reward_integrable L _ basis BI) i J
  have E:∀ᵐ x ∂μ,∀ a,μ[stateReward u basis a|F i] x=μ[affineReward O L r a|F i] x:=
    ae_all_iff.mpr (fun a=>condExp_congr_ae (m:=F i) (cap_state_reward_affine L P M u basis BT a))
  filter_upwards [K,E] with x k e
  constructor
  · intro a
    rw [e a];exact k.1 a (mem_univ _)
  · obtain ⟨a,_,ha⟩:=k.2
    exact ⟨a,(e a).trans ha⟩


#print axioms cap_state_prefix_real_max
end
end DecisionStoppingGeneralPayoff
