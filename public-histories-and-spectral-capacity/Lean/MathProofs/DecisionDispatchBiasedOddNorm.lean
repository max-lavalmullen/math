import MathProofs.DecisionDispatchBiasedNorm
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem biased_level_cross_zero (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s t:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (h:s+t≤k) (hne:s≠t):
    ∑ ω,μ ω*centeredLevel p s (F ω)*centeredLevel p t (F ω)=0:=by
  let A:Finset (Finset J):=(univ:Finset J).powersetCard s
  let B:Finset (Finset J):=(univ:Finset J).powersetCard t
  calc
    _=∑ ω,∑ S∈A,∑ T∈B,μ ω*centeredProduct p S (F ω)*centeredProduct p T (F ω):=by
      apply sum_congr rfl;intro ω _
      unfold centeredLevel
      change μ ω*(∑ S∈A,centeredProduct p S (F ω))*(∑ T∈B,centeredProduct p T (F ω))=_
      rw [show μ ω*(∑ S∈A,centeredProduct p S (F ω))=∑ S∈A,μ ω*centeredProduct p S (F ω) by rw [mul_sum],sum_mul]
      apply sum_congr rfl;intro S _
      rw [mul_sum]
    _=∑ S∈A,∑ T∈B,∑ ω,μ ω*centeredProduct p S (F ω)*centeredProduct p T (F ω):=by
      rw [sum_comm];apply sum_congr rfl;intro S _;rw [sum_comm]
    _=_:=by
      apply sum_eq_zero;intro S hs
      apply sum_eq_zero;intro T ht
      have X:S.card=s:=(mem_powersetCard.mp hs).2
      have Y:T.card=t:=(mem_powersetCard.mp ht).2
      have E:S≠T:=by intro e;subst T;omega
      rw [biased_product_orthogonal p μ F k ps M S T (by omega),if_neg E]
/-- Exact odd-order tilted-square expectation; the diagonal recurrence
term is the only surviving contribution. This is the finite certificate
for asymmetry of the signed macroscopic budget. -/
theorem biased_odd_level_moment (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k)
    (hk:2*(s+1)+1≤k) (hs:s≤Fintype.card J):
    (∑ ω,μ ω*(∑ i:J,centeredBit p (F ω i))*(centeredLevel p (s+1) (F ω))^2)=
      (1-2*p)*(s+1:ℕ)*(Nat.choose (Fintype.card J) (s+1):ℝ)*(p*(1-p))^(s+1):=by
  let L(j:ℕ)(ω:Ω):ℝ:=centeredLevel p j (F ω)
  have H(ω:Ω):μ ω*(∑ i:J,centeredBit p (F ω i))*(L (s+1) ω)^2=
      (s+2:ℕ)*(μ ω*L (s+1) ω*L (s+2) ω)+
      (1-2*p)*(s+1:ℕ)*(μ ω*(L (s+1) ω)^2)+
      p*(1-p)*((Fintype.card J:ℝ)-(s:ℝ))*(μ ω*L s ω*L (s+1) ω):=by
    have R:=centered_level_recurrence p s (F ω) hs
    change (∑ i:J,centeredBit p (F ω i))*L (s+1) ω=_ at R
    calc
      _=(μ ω*L (s+1) ω)*((∑ i:J,centeredBit p (F ω i))*L (s+1) ω):=by ring
      _=_:=by rw [R];change _=_;ring
  change (∑ ω,μ ω*(∑ i:J,centeredBit p (F ω i))*(L (s+1) ω)^2)=_
  simp_rw [H,sum_add_distrib,←mul_sum]
  have U:=biased_level_cross_zero p μ F k (s+1) (s+2) ps M (by omega) (by omega)
  have V:=biased_level_cross_zero p μ F k s (s+1) ps M (by omega) (by omega)
  have W:=biased_level_norm p μ F k (s+1) ps M (by omega)
  change (∑ ω,μ ω*L (s+1) ω*L (s+2) ω)=0 at U
  change (∑ ω,μ ω*L s ω*L (s+1) ω)=0 at V
  change (∑ ω,μ ω*(L (s+1) ω)^2)=_ at W
  rw [U,V,W]
  ring
#print axioms biased_level_cross_zero
#print axioms biased_odd_level_moment
end
end DecisionDispatch
