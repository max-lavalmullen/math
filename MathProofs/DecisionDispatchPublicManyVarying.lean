import MathProofs.DecisionDispatchPublicManyPackingOpt
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
theorem public_many_varying_cost (p:ℝ) (a:(P→Bool)→ℝ) (s:ℕ) (m:(P→Bool)→ℝ)
    (mn:∀ z,0 ≤ m z) (ap:∀ z,0≤a z) (al:∀ z,a z≤p) (au:∀ z,a z≤1-p) (B:ℝ) (odd:Bool):
    (∃ x:(P→Bool)→ℝ×ℝ,(∀ z,x z∈persuasionJoint p (1-p) (2*s)
      (publicManyBalancedMass m z) (publicManyBalancedMean (a z) z))∧
      publicManyRegionClosed p B odd x) ↔
    publicManyRegionClosed p B odd (fun z=>(0,m z*(a z)^(2*s))):=by
  have powE(z:P→Bool):(-a z)^(2*s)=(a z)^(2*s):=(show Even (2*s) from ⟨s,by omega⟩).neg_pow _
  have powO(z:P→Bool):(-a z)^(2*s+1)= -((a z)^(2*s+1)):=by rw [pow_succ,powE,pow_succ];ring
  have E(z:P→Bool):(∑ j:Bool,publicManyBalancedMass m z j*(publicManyBalancedMean (a z) z j)^(2*s))=m z*(a z)^(2*s):=by
    simp [Fintype.sum_bool,publicManyBalancedMass,publicManyBalancedMean,powE];ring
  have G(z:P→Bool):(0,m z*(a z)^(2*s))∈persuasionJoint p (1-p) (2*s)
      (publicManyBalancedMass m z) (publicManyBalancedMean (a z) z):=by
    refine ⟨fun j=>((publicManyBalancedMean (a z) z j)^(2*s+1),(publicManyBalancedMean (a z) z j)^(2*s)),fun j=>?_,?_⟩
    · apply subset_convexHull _ _
      refine ⟨publicManyBalancedMean (a z) z j,?_,rfl⟩
      cases j <;> simp [publicManyBalancedMean] <;> constructor <;> linarith [ap z,al z,au z]
    · ext <;> simp [Fintype.sum_bool,publicManyBalancedMass,publicManyBalancedMean,powE,powO,smul_eq_mul] <;> ring
  refine ⟨?_,fun h=>⟨_,G,h⟩⟩
  rintro ⟨x,hx,H⟩
  have L(z:P→Bool):m z*(a z)^(2*s)≤(x z).2:=by
    rw [←E]
    exact persuasion_joint_even_lower p (1-p) s _ _ (fun _=>div_nonneg (mn z) (by norm_num)) _ (hx z)
  have T:publicManySelectedEven p (fun z=>(0,m z*(a z)^(2*s)))≤publicManySelectedEven p x:=
    sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (L z) (by
      unfold publicManyProb;apply prod_nonneg;intro i _;cases z i <;> simp [bernProb] <;> linarith [ap (fun _=>false),al (fun _=>false),au (fun _=>false)])
  have S:publicManySelectedOdd p (fun z=>(0,m z*(a z)^(2*s)))=0:=by simp [publicManySelectedOdd]
  cases odd
  · exact T.trans H
  · change (∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(x z).2)≤B*bernProb p v)∧
      publicManySelectedEven p x+max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p))≤B at H
    refine ⟨?_,?_⟩
    · intro i v
      apply le_trans _ (H.1 i v)
      unfold publicManySlice
      apply sum_le_sum;intro z _
      split <;> simp_all
      exact mul_le_mul_of_nonneg_left (L z) (by
        unfold publicManyProb;apply prod_nonneg;intro i _;cases z i <;> simp [bernProb] <;> linarith [ap (fun _=>false),al (fun _=>false),au (fun _=>false)])
    · rw [S];simp only [zero_div,neg_zero,max_self,add_zero]
      have R:0 ≤ max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p)):=by
        by_cases h:0≤publicManySelectedOdd p x
        · exact (div_nonneg h (by linarith [ap (fun _=>false),al (fun _=>false),au (fun _=>false)])).trans (le_max_left _ _)
        · exact (div_nonneg (by linarith) (by linarith [ap (fun _=>false),al (fun _=>false),au (fun _=>false)])).trans (le_max_right _ _)
      linarith [H.2]

theorem public_many_varying_packing (p B:ℝ) (s:ℕ) (odd:Bool) (a m:(P→Bool)→ℝ)
    (mn:∀ z,0 ≤ m z) (ap:∀ z,0≤a z) (al:∀ z,a z≤p) (au:∀ z,a z≤1-p):
    (∃ x:(P→Bool)→ℝ×ℝ,(∀ z,x z∈persuasionJoint p (1-p) (2*s)
      (publicManyBalancedMass m z) (publicManyBalancedMean (a z) z))∧
      publicManyRegionClosed p B odd x) ↔
    publicManyPacking p B odd (fun z=>publicManyProb p z*m z*(a z)^(2*s)):=by
  rw [public_many_varying_cost p a s m mn ap al au B odd,public_many_weighted_packing]
  simp only [mul_assoc]
#print axioms public_many_varying_cost
#print axioms public_many_varying_packing
end
end DecisionDispatch
