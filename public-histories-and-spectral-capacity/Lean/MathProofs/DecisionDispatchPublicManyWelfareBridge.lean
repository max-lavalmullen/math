import MathProofs.DecisionDispatchPublicManyWelfare
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P] [Nonempty P]
def publicManyAdoptionValue (v m:(P→Bool)→ℝ):ℝ:=∑ z,publicManyProb (1/2) z*m z*v z
def publicManyAdoptionFeasible (S:Set (P→Bool)) (B:ℝ) (s:ℕ) (a m:(P→Bool)→ℝ):Prop:=
  (∀ z,0 ≤ m z)∧(∀ z,z∉S→m z=0)∧
  ∃ x:(P→Bool)→ℝ×ℝ,(∀ z,x z∈persuasionJoint (1/2) (1-1/2) (2*s)
    (publicManyBalancedMass m z) (publicManyBalancedMean (a z) z))∧publicManyRegionClosed (1/2) B true x
theorem public_many_adoption_welfare (S:Set (P→Bool)) (H:S.Nonempty) (B:ℝ) (Bn:0≤B)
    (s:ℕ) (a v:(P→Bool)→ℝ) (ap:∀ z,0<a z) (au:∀ z,a z≤1/2) (vn:∀ z,0≤v z):
    ∃ d∈publicManyDistribution S,
      let c:=fun z=>v z/(a z)^(2*s)
      (∀ e∈publicManyDistribution S,publicManyWelfareRatio c e≤publicManyWelfareRatio c d)∧
      (∀ m,publicManyAdoptionFeasible S B s a m→publicManyAdoptionValue v m≤B*publicManyWelfareRatio c d)∧
      ∃ m,publicManyAdoptionFeasible S B s a m∧publicManyAdoptionValue v m=B*publicManyWelfareRatio c d:=by
  let c(z:P→Bool):=v z/(a z)^(2*s)
  have pp(z:P→Bool):0<publicManyProb (1/2) z:=public_many_prob_pos _ (by norm_num) (by norm_num) z
  obtain ⟨d,hd,max,opt,w,hw,eq⟩:=public_many_welfare_optimum S H c (fun z=>div_nonneg (vn z) (pow_nonneg (ap z).le _)) B Bn
  have conv (m:(P→Bool)→ℝ):publicManyAdoptionValue v m=publicManyPayoff c (fun z=>publicManyProb (1/2) z*m z*(a z)^(2*s)):=by
    unfold publicManyAdoptionValue publicManyPayoff c
    apply sum_congr rfl;intro z _;field_simp [(ap z).ne'] <;> ring
  refine ⟨d,hd,max,?_,?_⟩
  · intro m hm
    have pack:publicManyPacking (1/2) B true (fun z=>publicManyProb (1/2) z*m z*(a z)^(2*s)):=
      (public_many_varying_packing (1/2) B s true a m hm.1 (fun z=>(ap z).le) au (fun z=>by linarith [au z])).mp hm.2.2
    rw [conv]
    exact opt _ ⟨fun z=>mul_nonneg (mul_nonneg (pp z).le (hm.1 z)) (pow_nonneg (ap z).le _),
      fun z h=>by simp [hm.2.1 z h],pack⟩
  · let m(z:P→Bool):=w z/(publicManyProb (1/2) z*(a z)^(2*s))
    have mn:∀ z,0 ≤ m z:=fun z=>div_nonneg (hw.1 z) (mul_nonneg (pp z).le (pow_nonneg (ap z).le _))
    have E:(fun z=>publicManyProb (1/2) z*m z*(a z)^(2*s))=w:=by
      funext z;unfold m;field_simp [(pp z).ne',(ap z).ne'] <;> ring
    refine ⟨m,⟨mn,fun z h=>by simp [m,hw.2.1 z h],?_⟩,?_⟩
    · apply (public_many_varying_packing (1/2) B s true a m mn (fun z=>(ap z).le) au (fun z=>by linarith [au z])).mpr
      rw [E];exact hw.2.2
    · rw [conv,E];exact eq
#print axioms public_many_adoption_welfare
end
end DecisionDispatch
