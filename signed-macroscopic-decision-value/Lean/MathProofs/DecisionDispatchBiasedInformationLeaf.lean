import MathProofs.DecisionDispatchBiasedOperationalUpper
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- Conditioning on fewer than k inspected Bernoulli facts leaves the
conditional mean of every uninspected fact exactly p, even under arbitrary
k-wise independent dependence. No division by a probability is required. -/
theorem biased_unseen_centered_leaf (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (M:biasedMarginal p μ F k) (S:Finset J) (hs:S.card<k) (y:J→Bool) (i:J) (hi:i∉S):
    ∑ ω,μ ω*marginalMatch S (F ω) y*centeredBit p (F ω i)=0:=by
  let y1:=Function.update y i true
  let y0:=Function.update y i false
  have E(x:J→Bool) (b:Bool):marginalMatch (insert i S) x (Function.update y i b)=
      (if x i=b then 1 else 0)*marginalMatch S x y:=by
    unfold marginalMatch
    rw [prod_insert hi,Function.update_self]
    congr 1
    apply prod_congr rfl;intro j hj
    have hji:j≠i:=fun e=>hi (e ▸ hj)
    rw [Function.update_of_ne hji]
  have E1(x:J→Bool):marginalMatch S x y*centeredBit p (x i)=
    (1-p)*marginalMatch (insert i S) x y1-p*marginalMatch (insert i S) x y0:=by
    unfold y1 y0
    rw [E,E]
    cases h:x i <;> simp [centeredBit,bernBit,h] <;> ring
  have P(b:Bool): (∏ j∈insert i S,bernProb p (Function.update y i b j))=
      bernProb p b*(∏ j∈S,bernProb p (y j)):=by
    rw [prod_insert hi,Function.update_self]
    congr 1
    apply prod_congr rfl;intro j hj
    have hji:j≠i:=fun e=>hi (e ▸ hj)
    rw [Function.update_of_ne hji]
  have H:(insert i S).card≤k:=by rw [card_insert_of_notMem hi];omega
  calc
    _=∑ ω,μ ω*((1-p)*marginalMatch (insert i S) (F ω) y1-p*marginalMatch (insert i S) (F ω) y0):=by
      apply sum_congr rfl;intro ω _
      rw [mul_assoc,E1]
    _=(1-p)*(∑ ω,μ ω*marginalMatch (insert i S) (F ω) y1)-
        p*(∑ ω,μ ω*marginalMatch (insert i S) (F ω) y0):=by
      rw [mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl;intro ω _;ring
    _=0:=by rw [M _ H y1,M _ H y0,P,P];simp [bernProb];ring
theorem biased_seen_centered_leaf (p:ℝ) (S:Finset J) (x y:J→Bool) (i:J) (hi:i∈S):
    marginalMatch S x y*centeredBit p (x i)=marginalMatch S x y*centeredBit p (y i):=by
  rw [marginal_match_indicator]
  split_ifs with h
  · rw [h i hi]
  · simp
theorem biased_leaf_centered_sum (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (M:biasedMarginal p μ F k) (S:Finset J) (hs:S.card<k) (y:J→Bool):
    (∑ ω,μ ω*marginalMatch S (F ω) y*centeredSum p (F ω))=
      (∑ ω,μ ω*marginalMatch S (F ω) y)*(∑ i∈S,centeredBit p (y i)):=by
  unfold centeredSum
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  have E(i:J):(∑ ω,μ ω*marginalMatch S (F ω) y*centeredBit p (F ω i))=
      if i∈S then (∑ ω,μ ω*marginalMatch S (F ω) y)*centeredBit p (y i) else 0:=by
    split_ifs with h
    · rw [sum_mul]
      apply sum_congr rfl;intro ω _
      simp only [mul_assoc,biased_seen_centered_leaf p S _ y i h]
    · exact biased_unseen_centered_leaf p μ F k M S hs y i h
  simp_rw [E]
  rw [←sum_filter]; simp
/-- A terminal decision after fewer than k queries cannot have positive
expected surplus on any leaf if the threshold exceeds the maximum
possible contribution of all inspected facts. This applies to adaptive
deterministic query trees leafwise, and mixtures by linearity. -/
theorem biased_leaf_no_positive_surplus (p a:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (M:biasedMarginal p μ F k) (mn:∀ ω,0≤μ ω)
    (S:Finset J) (hs:S.card<k) (y:J→Bool)
    (h:(S.card:ℝ)*(1-p)≤(Fintype.card J:ℝ)*a):
    ∑ ω,μ ω*marginalMatch S (F ω) y*(centeredSum p (F ω)-(Fintype.card J:ℝ)*a)≤0:=by
  let m:=∑ ω,μ ω*marginalMatch S (F ω) y
  have hmnonneg : (0 : ℝ) ≤ m := by
    apply sum_nonneg;intro ω _
    apply mul_nonneg (mn ω)
    rw [marginal_match_indicator];split_ifs <;> positivity
  have U:(∑ i∈S,centeredBit p (y i))≤(S.card:ℝ)*(1-p):=by
    calc
      _≤∑ _i∈S,(1-p):=by
        apply sum_le_sum;intro i _
        cases h:y i <;> simp [centeredBit,bernBit,h] <;> linarith
      _=_:=by rw [sum_const,nsmul_eq_mul]
  calc
    _=(∑ ω,μ ω*marginalMatch S (F ω) y*centeredSum p (F ω))-
        m*((Fintype.card J:ℝ)*a):=by
      unfold m
      rw [sum_mul,←sum_sub_distrib]
      apply sum_congr rfl;intro ω _;ring
    _=m*((∑ i∈S,centeredBit p (y i))-(Fintype.card J:ℝ)*a):=by
      rw [biased_leaf_centered_sum p μ F k M S hs y];unfold m;ring
    _≤0:=mul_nonpos_of_nonneg_of_nonpos hmnonneg (sub_nonpos.mpr (U.trans h))
#print axioms biased_unseen_centered_leaf
#print axioms biased_seen_centered_leaf
#print axioms biased_leaf_centered_sum
#print axioms biased_leaf_no_positive_surplus
end
end DecisionDispatch
