import MathProofs.DecisionStoppingPriorErasureSharp
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset
variable {S A:Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
/-- Every finite payoff table has a maximizing prior, a best blind action,
and a common blind randomized rule with exactly the same regret bound. -/
theorem payoff_cap_witness (u:S→A→ℝ) (M:S→ℝ) (U:∀ s a,u s a≤M s):
    ∃ (L:ℝ) (p:S→ℝ) (a0:A) (w:A→ℝ),
      0≤L ∧ (∀ s,0≤p s) ∧ (∑ s,p s)=1 ∧
      (∀ a,∑ s,p s*u s a≤(∑ s,p s*M s)-L) ∧
      (∑ s,p s*u s a0)=(∑ s,p s*M s)-L ∧
      (∀ a,0≤w a) ∧ (∑ a,w a)=1 ∧
      (∀ s,∑ a,w a*(M s-u s a)≤L) ∧
      (∀ q:S→ℝ,(∀ s,0≤q s)→(∑ s,q s)=1→∃ a,∑ s,q s*(M s-u s a)≤L):=by
  obtain ⟨L,p,a0,PN,PT,B,E,H⟩:=posterior_cap_attained (fun s a=>M s-u s a)
  obtain ⟨w,WN,WT,W⟩:=(posterior_cap_iff_blind (fun s a=>M s-u s a) L).1 H
  have LP:0≤L:=by
    rw [←E]
    exact sum_nonneg fun s _=>mul_nonneg (PN s) (sub_nonneg.mpr (U s a0))
  simp_rw [mul_sub,sum_sub_distrib] at B E
  exact ⟨L,p,a0,w,LP,PN,PT,fun a=>by linarith [B a],by linarith,WN,WT,W,H⟩
/-- Any independent date lottery over rules already bounded at each
date shares the same benchmark bound under one common adverse law. -/
theorem independent_date_upper {I D:Type*} [Fintype I] [Fintype D]
    (α:I→ℝ) (w:D→ℝ) (v:I→D→ℝ) (B:ℝ)
    (AN:∀ i,0≤α i) (AT:∑ i,α i=1)
    (WN:∀ d,0≤w d) (WT:∑ d,w d=1) (U:∀ i d,v i d≤B):
    ∑ d,w d*(∑ i,α i*v i d)≤B:=by
  calc
    _≤∑ d,w d*B:=by
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (WN d)
      calc
        _≤∑ i,α i*B:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (U i d) (AN i)
        _=B:=by rw [←sum_mul,AT,one_mul]
    _=B:=by rw [←sum_mul,WT,one_mul]
#print axioms independent_date_upper
#print axioms payoff_cap_witness
end
end DecisionStoppingGeneralPayoff
