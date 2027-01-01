import MathProofs.DecisionDispatchMomentSynthesis
import MathProofs.DecisionDispatchFourierCriterion
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω U:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω] [Fintype U]
/-- The last two incomplete orders of uniform marginals, for an even number
of facts, have exactly the parity envelope (for arbitrary latent labels and
any finite shared and independent randomization). -/
theorem even_high_order_marginal_upper (m k:ℕ) (r d:ℝ) (n:Fintype.card J=2*m)
    (hm:1 ≤ m) (hk:2*m-2 ≤ k) (kpos:1 ≤ k) (mass:d+(Fintype.card J:ℝ)*r=1)
    (μ:Ω→ℝ) (F:Ω→J→Bool) (pn:∀ x,0 ≤ μ x) (ps:∑ x,μ x=1)
    (pm:marginalUniform μ F k)
    (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0 ≤ w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u)) ≤ (1+iidSlice (J:=J) r d+|walshCoeff (factScore (J:=J) r d) univ|)/2 := by
  have M: momentsUniform μ F k:=(marginal_moment_equivalence μ F k ps).mp pm
  have hpos:0<Fintype.card J:=by omega
  have fair(i:J):∑ ω,μ ω*bitSign (F ω i)=0:=by
    have Z:=M {i} (singleton_nonempty i) (by simp [kpos])
    simpa [walsh] using Z
  have mom(S:Finset J) (hS:S.Nonempty) (hU:S≠univ) (ev:Even S.card):
      ∑ ω,μ ω*walsh S (F ω)=0:=by
    have B:S.card<Fintype.card J:=by
      have H:=card_lt_card (ssubset_univ_iff.mpr hU)
      simpa using H
    obtain ⟨j,E⟩:=ev
    exact M S hS (by omega)
  exact known_shared_upper μ _ _ F t w wn ws _ (fun e dec=>high_order_dispatch_upper μ F r d hpos mass pn ps fair mom e dec)
theorem even_high_order_marginal_attained (m k:ℕ) (r d:ℝ) (n:Fintype.card J=2*m)
    (hm:1 ≤ m) (hk:k<2*m) (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ p:(J→Bool)→ℝ,(∀ x,0 ≤ p x)∧(∑ x,p x=1)∧
      marginalUniform p (fun x i=>x i) k∧
      ∃ e dec,dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec=
        (1+iidSlice (J:=J) r d+|walshCoeff (factScore (J:=J) r d) univ|)/2 := by
  obtain ⟨c,_,pn,ps,M,e,dec,E⟩:=high_order_dispatch_attained (J:=J) r d (by omega) mass
  refine ⟨parityLaw c,pn,ps,?_,e,dec,E⟩
  apply (marginal_moment_equivalence (parityLaw c) (fun x i=>x i) k ps).mpr
  intro S hs hk'
  exact M S hs (by intro H;rw [H,card_univ,n] at hk';omega)
#print axioms even_high_order_marginal_upper
#print axioms even_high_order_marginal_attained
end
end DecisionDispatch
