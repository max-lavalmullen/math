import MathProofs.DecisionDispatchGeneralTailLaw
import MathProofs.DecisionDispatchTailOperationalRegion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
theorem normalized_iid_even_raw (n j:ℕ):
    normalizedIIDMoment n j=iidMagnitudeMoment (2*j) (Fin n)/(n:ℝ)^j:=by
  unfold normalizedIIDMoment iidMagnitudeMoment normalizedFact factMagnitude
  rw [sum_div]
  apply sum_congr rfl;intro x _
  have H:Even (2*j):=⟨j,by omega⟩
  rw [H.pow_abs,div_pow,pow_mul (Real.sqrt (n:ℝ)),Real.sq_sqrt (by positivity)]
  ring
theorem general_tail_exact_moments (s:ℕ) (hs:0<s) (w θ:I→ℝ) (wn:∀ i,0≤w i)
    (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (hb:0<∑ i,w i*(θ i)^(2*s)) (hb1:∑ i,w i*(θ i)^(2*s)<(s.factorial:ℝ)):
    ∀ᶠ n:ℕ in atTop,∃ p:((Fin s⊕Fin (s+1))⊕I)→ℝ,
      (∀ i,0≤p i)∧(∑ i,p i=1)∧(∀ i,p (Sum.inr i)=w i/(n:ℝ)^s)∧
      (∀ j:ℕ,j≤s→∑ i,p i*(generalTailNode s n θ i)^(2*j)=iidMagnitudeMoment (2*j) (Fin n)):=by
  filter_upwards [general_tail_exact_normalized s hs w θ wn hθ hθ1 hb hb1,eventually_gt_atTop (0:ℕ)] with n H hn
  obtain ⟨p,pn,pt,hm⟩:=H
  have P(j:ℕ)(hj:j≤s):∑ i,p i*(generalTailNode s n θ i)^(2*j)=iidMagnitudeMoment (2*j) (Fin n):=by
    have E:=hm ⟨j,by omega⟩
    simp only [Fin.val_mk,normalized_iid_even_raw,div_pow,←pow_mul] at E
    have Q:(∑ i,p i*(generalTailNode s n θ i)^(2*j))/(n:ℝ)^j=
        iidMagnitudeMoment (2*j) (Fin n)/(n:ℝ)^j:=by
      rw [sum_div]
      convert E using 1
      apply sum_congr rfl;intro i _;ring
    exact (div_left_inj' (by positivity : (n:ℝ)^j≠0)).mp Q
  have mass:=P 0 (by omega)
  simp only [mul_zero,pow_zero,mul_one,iidMagnitudeMoment,uniform_facts_sum] at mass
  exact ⟨p,pn,mass,pt,P⟩
#print axioms normalized_iid_even_raw
#print axioms general_tail_exact_moments
end
end DecisionDispatch
