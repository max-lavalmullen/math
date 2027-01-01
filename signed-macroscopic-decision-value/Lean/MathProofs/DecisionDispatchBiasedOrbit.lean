import MathProofs.DecisionDispatchBiasedPolynomial
import MathProofs.DecisionDispatchOrbitMoments
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
def biasedOrbitMass (μ:Ω→ℝ) (w:Ω×Equiv.Perm J):ℝ:=μ w.1/(Fintype.card (Equiv.Perm J):ℝ)
def biasedOrbitFact (F:Ω→J→Bool) (w:Ω×Equiv.Perm J) (i:J):Bool:=F w.1 (w.2 i)
theorem biased_orbit_payoff (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (f:ℝ→ℝ):
    ∑ w:Ω×Equiv.Perm J,biasedOrbitMass μ w*f (centeredSum p (biasedOrbitFact F w))=
      ∑ ω,μ ω*f (centeredSum p (F ω)):=by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro ω _
  have H(σ:Equiv.Perm J):centeredSum p (biasedOrbitFact F (ω,σ))=centeredSum p (F ω):=by
    unfold centeredSum biasedOrbitFact
    exact Equiv.sum_comp σ (fun i=>centeredBit p (F ω i))
  simp_rw [H,biasedOrbitMass]
  rw [sum_const,card_univ,nsmul_eq_mul]
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  field_simp
theorem biased_orbit_invariance (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (S T:Finset J) (h:S.card=T.card):
    (∑ w:Ω×Equiv.Perm J,biasedOrbitMass μ w*centeredProduct p S (biasedOrbitFact F w))=
      ∑ w:Ω×Equiv.Perm J,biasedOrbitMass μ w*centeredProduct p T (biasedOrbitFact F w):=by
  obtain ⟨τ,E⟩:=subset_permutation S T h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl;intro ω _
  rw [←Equiv.sum_comp (Equiv.mulRight τ) (fun σ:Equiv.Perm J=>
      biasedOrbitMass μ (ω,σ)*centeredProduct p S (biasedOrbitFact F (ω,σ)))]
  apply sum_congr rfl;intro σ _
  have H:centeredProduct p S (biasedOrbitFact F (ω,σ*τ))=centeredProduct p T (biasedOrbitFact F (ω,σ)):=by
    rw [←E];unfold centeredProduct
    rw [prod_image (fun i _ j _ h=>τ.injective h)]
    apply prod_congr rfl;intro i _
    simp [biasedOrbitFact,Equiv.Perm.mul_apply]
  change biasedOrbitMass μ (ω,σ*τ)*centeredProduct p S (biasedOrbitFact F (ω,σ*τ))=_
  rw [H];rfl
#print axioms biased_orbit_payoff
#print axioms biased_orbit_invariance
end
end DecisionDispatch
