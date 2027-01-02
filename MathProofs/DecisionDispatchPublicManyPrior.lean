import MathProofs.DecisionDispatchPublicManyCapacity
namespace DecisionDispatch
open Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
theorem public_many_prob_pos (p:ℝ) (hp:0<p) (hp1:p<1) (z:P→Bool):0<publicManyProb p z:=by
  unfold publicManyProb;apply prod_pos;intro i _;cases z i <;> simp [bernProb,hp,sub_pos.mpr hp1]
theorem public_many_pattern_mass (p:ℝ) (S:Finset P) (y:P→Bool):
    (∑ z:P→Bool,publicManyProb p z*marginalMatch S z y)=∏ i∈S,bernProb p (y i):=by
  let g(i:P)(a:Bool):ℝ:=bernProb p a*(if i∈S then if a=y i then 1 else 0 else 1)
  have Z(z:P→Bool):publicManyProb p z*marginalMatch S z y=∏ i,g i (z i):=by
    unfold publicManyProb marginalMatch g
    rw [prod_mul_distrib]
    congr 1
    calc
      _ = ∏ i∈S,(if i∈S then (if z i=y i then (1:ℝ) else 0) else 1) := by
        apply prod_congr rfl;intro i hi;simp [hi]
      _ = _ := prod_subset (subset_univ S) (fun i _ hi=>by simp [hi])
  simp_rw [Z,←Fintype.prod_sum]
  have H(i:P):∑ a:Bool,g i a=if i∈S then bernProb p (y i) else 1:=by
    by_cases h:i∈S
    · cases hy:y i <;> simp [g,h,hy,Fintype.sum_bool]
    · simp [g,h,Fintype.sum_bool,bernProb]
  simp_rw [H]
  calc
    _ = ∏ i∈S,(if i∈S then bernProb p (y i) else 1):=(prod_subset (subset_univ S) (fun i _ hi=>if_neg hi)).symm
    _ = _ := by apply prod_congr rfl;intro i hi;simp [hi]
theorem public_many_prior_sum (p:ℝ):∑ z:P→Bool,publicManyProb p z=1:=by
  simpa [marginalMatch] using public_many_pattern_mass (P:=P) p ∅ (fun _=>false)
theorem public_many_prior_slice (p:ℝ) (i:P) (b:Bool):
    (∑ z:P→Bool,if z i=b then publicManyProb p z else 0)=bernProb p b:=by
  simpa [marginalMatch,mul_ite,mul_zero] using public_many_pattern_mass p {i} (fun _=>b)
#print axioms public_many_prob_pos
#print axioms public_many_pattern_mass
#print axioms public_many_prior_sum
#print axioms public_many_prior_slice
end
end DecisionDispatch
