import MathProofs.DecisionDispatchPublicManyEvenUpper
import MathProofs.DecisionDispatchPublicManyBoundary
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J]
theorem persuasion_slice_even_lower (p q:ℝ) (s:ℕ) (y:ℝ) (x:ℝ×ℝ)
    (hx:x∈persuasionSlice p q (2*s) y):y^(2*s)≤x.2:=by
  obtain ⟨I,inst,w,t,wn,tl,tu,ws,wy,wo,we⟩:=persuasion_slice_finite p q (2*s) y x hx
  letI:Fintype I:=inst
  have H:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (persuasion_even_tangent s (t i) y) (wn i))
  rw [we] at H
  have E:(∑ i,w i*(((2*s:ℕ):ℝ)*y^(2*s-1)*(t i-y)+y^(2*s)))=y^(2*s):=by
    calc
      _=(((2*s:ℕ):ℝ)*y^(2*s-1))*((∑ i,w i*t i)-y*(∑ i,w i))+y^(2*s)*(∑ i,w i):=by
        simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
        apply sum_congr rfl;intro i _;ring
      _=_:=by rw [wy,ws];ring
  rwa [E] at H
theorem persuasion_joint_even_lower (p q:ℝ) (s:ℕ) (mass y:J→ℝ)
    (bn:∀ j,0 ≤ mass j) (x:ℝ×ℝ) (hx:x∈persuasionJoint p q (2*s) mass y):
    (∑ j,mass j*(y j)^(2*s))≤x.2:=by
  obtain ⟨a,ha,rfl⟩:=hx
  simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul]
  exact sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (persuasion_slice_even_lower p q s _ _ (ha j)) (bn j)
def publicManyBalancedMass (m:(P→Bool)→ℝ) (z:P→Bool) (_:Bool):ℝ:=m z/2
def publicManyBalancedMean (a:ℝ) (_:P→Bool) (b:Bool):ℝ:=if b then a else -a
theorem public_many_balanced_cost (p a:ℝ) (s:ℕ) (m:(P→Bool)→ℝ)
    (mn:∀ z,0 ≤ m z) (ap:0≤a) (al:a≤p) (au:a≤1-p) (B:ℝ) (odd:Bool):
    (∃ x:(P→Bool)→ℝ×ℝ,(∀ z,x z∈persuasionJoint p (1-p) (2*s)
      (publicManyBalancedMass m z) (publicManyBalancedMean a z))∧
      publicManyRegionClosed p B odd x) ↔
    publicManyRegionClosed p B odd (fun z=>(0,m z*a^(2*s))):=by
  have powE:(-a)^(2*s)=a^(2*s):=(show Even (2*s) from ⟨s,by omega⟩).neg_pow _
  have powO:(-a)^(2*s+1)= -(a^(2*s+1)):=by rw [pow_succ,powE,pow_succ];ring
  have E(z:P→Bool):(∑ j:Bool,publicManyBalancedMass m z j*(publicManyBalancedMean a z j)^(2*s))=m z*a^(2*s):=by
    simp [Fintype.sum_bool,publicManyBalancedMass,publicManyBalancedMean,powE];ring
  have G(z:P→Bool):(0,m z*a^(2*s))∈persuasionJoint p (1-p) (2*s)
      (publicManyBalancedMass m z) (publicManyBalancedMean a z):=by
    refine ⟨fun j=>((publicManyBalancedMean a z j)^(2*s+1),(publicManyBalancedMean a z j)^(2*s)),fun j=>?_,?_⟩
    · apply subset_convexHull _ _
      refine ⟨publicManyBalancedMean a z j,?_,rfl⟩
      cases j <;> simp [publicManyBalancedMean] <;> constructor <;> linarith
    · ext <;> simp [Fintype.sum_bool,publicManyBalancedMass,publicManyBalancedMean,powE,powO,smul_eq_mul] <;> ring
  refine ⟨?_,fun h=>⟨_,G,h⟩⟩
  rintro ⟨x,hx,H⟩
  have L(z:P→Bool):m z*a^(2*s)≤(x z).2:=by
    rw [←E]
    exact persuasion_joint_even_lower p (1-p) s _ _ (fun _=>div_nonneg (mn z) (by norm_num)) _ (hx z)
  have T:publicManySelectedEven p (fun z=>(0,m z*a^(2*s)))≤publicManySelectedEven p x:=
    sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (L z) (by
      unfold publicManyProb;apply prod_nonneg;intro i _;cases z i <;> simp [bernProb] <;> linarith)
  have S:publicManySelectedOdd p (fun z=>(0,m z*a^(2*s)))=0:=by simp [publicManySelectedOdd]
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
        unfold publicManyProb;apply prod_nonneg;intro i _;cases z i <;> simp [bernProb] <;> linarith)
    · rw [S];simp only [zero_div,neg_zero,max_self,add_zero]
      have R:0 ≤ max (publicManySelectedOdd p x/p) (-publicManySelectedOdd p x/(1-p)):=by
        by_cases h:0≤publicManySelectedOdd p x
        · exact (div_nonneg h (by linarith)).trans (le_max_left _ _)
        · exact (div_nonneg (by linarith) (by linarith)).trans (le_max_right _ _)
      linarith [H.2]
#print axioms persuasion_slice_even_lower
#print axioms persuasion_joint_even_lower
#print axioms public_many_balanced_cost
end
end DecisionDispatch
