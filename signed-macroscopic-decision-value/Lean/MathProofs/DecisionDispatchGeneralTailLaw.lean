import MathProofs.DecisionDispatchGeneralResidualLaw
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
def generalTailNode (s n:ℕ) (θ:I→ℝ):(Fin s⊕Fin (s+1))⊕I→ℝ:=
  Sum.elim (fun i=>residualNode (mixedNode s i) n) (fun i=>tailNode (θ i) n)
theorem general_tail_normalized_identity (s j n:ℕ) (hn:0<n) (hj:j≤s) (w θ:I→ℝ):
    (∑ i,(w i/(n:ℝ)^s)*((tailNode (θ i) n)^2/(n:ℝ))^j)=
    mixtureMoment w θ (2*j) n*(1/(n:ℝ))^(s-j):=by
  unfold mixtureMoment
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  have N:(n:ℝ)≠0:=by positivity
  rw [show s=j+(s-j) by omega,pow_add]
  -- Avoid rewriting the subtraction inside the right hand exponent.
  rw [show j+(s-j)-j=s-j by omega]
  simp only [div_pow,←pow_mul]
  rw [pow_mul (n:ℝ) 2 j]
  simp only [one_pow,pow_two (n:ℝ),mul_pow]
  field_simp [N]
  <;> ring <;> simp
theorem general_tail_exact_normalized (s:ℕ) (hs:0<s) (w θ:I→ℝ) (wn:∀ i,0≤w i)
    (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (hb:0<∑ i,w i*(θ i)^(2*s)) (hb1:∑ i,w i*(θ i)^(2*s)<(s.factorial:ℝ)):
    ∀ᶠ n:ℕ in atTop,∃ p:((Fin s⊕Fin (s+1))⊕I)→ℝ,
      (∀ i,0≤p i)∧(∀ i,p (Sum.inr i)=w i/(n:ℝ)^s)∧
      (∀ j:Fin (s+1),∑ i,p i*((generalTailNode s n θ i)^2/(n:ℝ))^(j:ℕ)=normalizedIIDMoment n (j:ℕ)):=by
  obtain ⟨v,V⟩:=general_residual_law s hs w θ hθ hθ1 hb hb1
  have T:=(general_tail_mass_zero s hs w).eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  filter_upwards [V,T,eventually_gt_atTop (0:ℕ)] with n hv ht hn
  let p:((Fin s⊕Fin (s+1))⊕I)→ℝ:=Sum.elim
    (fun i=>(1-generalTailMass s w n)*v n i) (fun i=>w i/(n:ℝ)^s)
  refine ⟨p,?_,fun _=>rfl,?_⟩
  · intro i
    cases i with
    | inl i=>exact mul_nonneg (by linarith) (hv.1 i).le
    | inr i=>exact div_nonneg (wn i) (by positivity)
  · intro j
    rw [Fintype.sum_sum_type]
    simp only [p,generalTailNode,Sum.elim_inl,Sum.elim_inr,mul_assoc,←mul_sum,hv.2 j]
    rw [general_tail_normalized_identity s (j:ℕ) n hn (by omega)]
    unfold generalResidualTarget
    field_simp [show 1-generalTailMass s w n≠0 by linarith]
    <;> ring
#print axioms general_tail_normalized_identity
#print axioms general_tail_exact_normalized
end
end DecisionDispatch
