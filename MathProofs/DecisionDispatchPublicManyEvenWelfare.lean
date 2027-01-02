import MathProofs.DecisionDispatchPublicManyWelfareBridge
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
def publicManyEvenAdoptionFeasible (p B:ℝ) (S:Set (P→Bool)) (s:ℕ) (a m:(P→Bool)→ℝ):Prop:=
  (∀ z : P→Bool, 0 ≤ m z)∧(∀ z : P→Bool, z ∉ S → m z = 0)∧
  ∃ x:(P→Bool)→ℝ×ℝ,(∀ z,x z∈persuasionJoint p (1-p) (2*s)
    (publicManyBalancedMass m z) (publicManyBalancedMean (a z) z))∧publicManyRegionClosed p B false x
theorem public_many_even_adoption_welfare (p B:ℝ) (hp:0<p) (hp1:p<1) (Bn:0≤B)
    (S:Set (P→Bool)) (H:S.Nonempty) (s:ℕ) (a v:(P→Bool)→ℝ)
    (ap:∀ z,0<a z) (al:∀ z,a z≤p) (au:∀ z,a z≤1-p) (vn:∀ z,0≤v z):
    ∃ z₀∈S,
      let c:=fun z=>v z/(a z)^(2*s)
      (∀ z∈S,c z≤c z₀)∧
      (∀ m,publicManyEvenAdoptionFeasible p B S s a m→
        (∑ z,publicManyProb p z*m z*v z)≤B*c z₀)∧
      ∃ m,publicManyEvenAdoptionFeasible p B S s a m∧(∑ z,publicManyProb p z*m z*v z)=B*c z₀:=by
  classical
  let c(z:P→Bool):=v z/(a z)^(2*s)
  have cN (z:P→Bool) : 0≤c z:=div_nonneg (vn z) (pow_nonneg (ap z).le _)
  obtain ⟨z₀,hz,max⟩:=Finset.exists_max_image S.toFinset c (by simpa using H)
  have hzS:z₀∈S:=by simpa using hz
  have CC (z : P→Bool) (hz : z ∈ S) : c z≤c z₀:=max z (by simpa using hz)
  have pp (z:P→Bool) : 0<publicManyProb p z:=public_many_prob_pos p hp hp1 z
  have conv (m:(P→Bool)→ℝ):(∑ z,publicManyProb p z*m z*v z)=
      ∑ z,c z*(publicManyProb p z*m z*(a z)^(2*s)):=by
    apply sum_congr rfl;intro z _;unfold c;field_simp [(ap z).ne'] <;> ring
  refine ⟨z₀,hzS,CC,?_,?_⟩
  · intro m hm
    let w(z:P→Bool):=publicManyProb p z*m z*(a z)^(2*s)
    have N (z:P→Bool) : 0≤w z:=by exact mul_nonneg (mul_nonneg (pp z).le (hm.1 z)) (pow_nonneg (ap z).le _)
    have pack:publicManyPacking p B false w:=
      (public_many_varying_packing p B s false a m hm.1 (fun z=>(ap z).le) al au).mp hm.2.2
    rw [conv]
    change (∑ z,c z*w z)≤B*c z₀
    calc
      _≤∑ z,c z₀*w z:=by
        apply sum_le_sum;intro z _
        by_cases h:z∈S
        · exact mul_le_mul_of_nonneg_right (CC z h) (N z)
        · simp [w,hm.2.1 z h]
      _=c z₀*(∑ z,w z):=(mul_sum _ _ _).symm
      _≤c z₀*B:=mul_le_mul_of_nonneg_left pack.1 (cN z₀)
      _=B*c z₀:=mul_comm _ _
  · let w(z:P→Bool):=if z=z₀ then B else 0
    let m(z:P→Bool):=w z/(publicManyProb p z*(a z)^(2*s))
    have wn (z:P→Bool) : 0≤w z:=by unfold w;split <;> simp_all
    have mn:∀ z : P→Bool, 0 ≤ m z:=fun z=>div_nonneg (wn z) (mul_nonneg (pp z).le (pow_nonneg (ap z).le _))
    have E:(fun z=>publicManyProb p z*m z*(a z)^(2*s))=w:=by
      funext z;unfold m;field_simp [(pp z).ne',(ap z).ne'] <;> ring
    refine ⟨m,⟨mn,fun z h=>by have ne:z≠z₀:=fun e=>h (e ▸ hzS);simp [m,w,ne],?_⟩,?_⟩
    · apply (public_many_varying_packing p B s false a m mn (fun z=>(ap z).le) al au).mpr
      rw [E];simp [publicManyPacking,w]
    · rw [conv]
      change (∑ z,c z*(fun z=>publicManyProb p z*m z*(a z)^(2*s)) z)=B*c z₀
      rw [E];simp [w,mul_ite,mul_comm]
#print axioms public_many_even_adoption_welfare
end
end DecisionDispatch
