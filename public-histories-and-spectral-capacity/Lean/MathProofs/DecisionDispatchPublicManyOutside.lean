import MathProofs.DecisionDispatchPublicManyEvenOutward
import MathProofs.DecisionDispatchPublicManyOutwardLower
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J Ω:Type} [Fintype P] [DecidableEq P] [Fintype J] [Fintype Ω]
theorem public_many_pool_second (p:ℝ) (hp:0<p) (hp1:p<1) (n k:ℕ) (hn:0<n) (hk:2≤k)
    (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
    (mn:∀ b i,0≤μ b i) (ms:∀ b,∑ i,μ b i=1)
    (M:biasedMarginal p (publicManyMass p μ) (publicManyFact F) k):
    (∑ b:(P→Bool),publicManyProb p b*(∑ i,μ b i*(centeredFraction p (F b i))^2))=p*(1-p)/(n:ℝ):=by
  have N:(n:ℝ)≠0:=by positivity
  have W:∑ v:(P→Bool)×Ω,publicManyMass p μ v=1:=by
    simp only [publicManyMass,Fintype.sum_prod_type,←mul_sum,ms,mul_one]
    exact public_many_prior_sum p
  have Q:=biased_marginal_implies_moments p (publicManyMass p μ) (fun v:(P→Bool)×Ω=>F v.1 v.2) k (public_many_marginal_pool p _ _ _ M)
  have E:=biased_monic_norm p (publicManyMass p μ) (fun v:(P→Bool)×Ω=>F v.1 v.2) k 1 W Q (by omega)
  simp only [centered_monic_one,Nat.factorial_one,Nat.cast_one,one_pow,one_mul,Fintype.card_fin,Nat.choose_one_right] at E
  have T:(∑ b:(P→Bool),publicManyProb p b*(∑ i,μ b i*(centeredFraction p (F b i))^2))=
      (∑ v:(P→Bool)×Ω,publicManyMass p μ v*(centeredSum p (F v.1 v.2))^2)/(n:ℝ)^2:=by
    rw [Fintype.sum_prod_type,sum_div]
    apply sum_congr rfl;intro b _
    rw [mul_sum,sum_div]
    apply sum_congr rfl;intro i _
    simp [publicManyMass,centeredFraction,div_pow];ring
  rw [T];unfold centeredSum;rw [E];field_simp [N]
  <;> ring
theorem remainder_mean_strict (r t:Ω→ℝ) (rn:∀ i,0≤r i) (R:0<∑ i,r i)
    (a:ℝ) (ap:0<a) (Q:(∑ i,r i*(t i)^2)<a^2*(∑ i,r i)):
    |(∑ i,r i*t i)/(∑ i,r i)|<a:=by
  have H:(∑ i,r i*|t i|)≤∑ i,r i*((a^2+(t i)^2)/(2*a)):=by
    apply sum_le_sum;intro i _
    apply mul_le_mul_of_nonneg_left _ (rn i)
    apply (le_div_iff₀ (by positivity : 0<2*a)).mpr
    nlinarith [sq_nonneg (|t i|-a),sq_abs (t i)]
  have E:(∑ i,r i*((a^2+(t i)^2)/(2*a)))=(a^2*(∑ i,r i)+(∑ i,r i*(t i)^2))/(2*a):=by
    calc
      _=∑ i,(r i*(a^2+(t i)^2))/(2*a):=by apply sum_congr rfl;intro i _;ring
      _=_:=by rw [←sum_div];congr 1;rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
  rw [E] at H
  have A:|(∑ i,r i*t i)|≤∑ i,r i*|t i|:=by
    simpa [abs_mul,abs_of_nonneg (rn _)] using (Finset.abs_sum_le_sum_abs (f:=fun i=>r i*t i) univ)
  have U:(a^2*(∑ i,r i)+(∑ i,r i*(t i)^2))/(2*a)<a*(∑ i,r i):=by
    apply (div_lt_iff₀ (by positivity : 0<2*a)).mpr
    linarith
  rw [abs_div,abs_of_pos R]
  exact (div_lt_iff₀ R).mpr ((A.trans H).trans_lt U)
#print axioms public_many_pool_second
#print axioms remainder_mean_strict
end
end DecisionDispatch
