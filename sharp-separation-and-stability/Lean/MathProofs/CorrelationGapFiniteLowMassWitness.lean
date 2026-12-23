import MathProofs.CorrelationGapFiniteLowMassProduct

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def pointMix (x : I → ℝ) : Law I := fun S => ∑ i,x i*dirac (single i) S

theorem expect_pointMix (x : I → ℝ) (f : Bundle I → ℝ) :
    expect (pointMix x) f = ∑ i,x i*f (single i) := by
  unfold expect pointMix
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  exact congrArg (fun u => x i*u) (expect_dirac (single i) f)

theorem pointMix_marginal (x : I → ℝ) (i : I) : marginal (pointMix x) i=x i := by
  rw [marginal,expect_pointMix,Finset.sum_eq_single i]
  · simp [bit,single]
  · intro j _ h
    simp [bit,single,Ne.symm h]
  · simp

theorem pointMix_pair (x : I → ℝ) (i j : I) (hij : i≠j) : pairMoment (pointMix x) i j=0 := by
  rw [pairMoment,expect_pointMix]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i=k
  · subst k
    simp [single,bit,hij.symm]
  · simp [single,bit,hk]

theorem pointMix_hit (x : I → ℝ) (A : Finset I) :
    expect (pointMix x) (hit A)=∑ i∈A,x i := by
  have h (i : I) : hit A (single i) = if i∈A then 1 else 0 := by
    have eq : (∃ j∈A, (single i) j=true) ↔ i∈A := by
      simp [single]
    simp only [hit,eq]
  rw [expect_pointMix]
  simp only [h,mul_ite,mul_one,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- Activate the independent block with mass t², allocate singleton mass
(1-t)xᵢ, and put the rest on the empty event. -/
def maxDilutedLaw (x : I → ℝ) (t : ℝ) : Law I :=
  fun S => t^2*productLaw (fun i => x i/t) S+(1-t)*pointMix x S+
    (1-t)*(1-(∑ i,x i)+t)*dirac empty S

theorem expect_maxDiluted (x : I → ℝ) (t : ℝ) (f : Bundle I → ℝ) :
    expect (maxDilutedLaw x t) f = t^2*expect (productLaw (fun i => x i/t)) f+
      (1-t)*expect (pointMix x) f+(1-t)*(1-(∑ i,x i)+t)*f empty := by
  unfold maxDilutedLaw
  rw [expect_add,expect_add,expect_scale,expect_scale,expect_scale,expect_dirac]

theorem maxDiluted_pi (x : I → ℝ) {t : ℝ} (ht : 0<t) (ht1 : t≤1)
    (hx : ∀ i,0≤x i ∧ x i≤t) (hs : (∑ i,x i)≤1+t) :
    IsPI (maxDilutedLaw x t) x := by
  have hsub := sub_nonneg.mpr ht1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro S
    unfold maxDilutedLaw
    have P := productLaw_nonneg (fun i => x i/t) (fun i =>
      ⟨div_nonneg (hx i).1 ht.le,(div_le_one ht).mpr (hx i).2⟩) S
    have M : 0≤pointMix x S := Finset.sum_nonneg (fun i _ => mul_nonneg (hx i).1 (dirac_nonneg _ _))
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) P) (mul_nonneg hsub M))
      (mul_nonneg (mul_nonneg hsub (by linarith only [hs])) (dirac_nonneg _ _))
  · rw [← expect_const_one,expect_maxDiluted,expect_pointMix,expect_const_one,productLaw_mass]
    simp only [mul_one]
    ring
  · intro i
    rw [marginal,expect_maxDiluted]
    change t^2*marginal (productLaw (fun i=>x i/t)) i+(1-t)*marginal (pointMix x) i+
      (1-t)*(1-(∑ i,x i)+t)*bit (empty i)=x i
    rw [productLaw_marginal,pointMix_marginal]
    simp only [empty,bit,Bool.false_eq_true,if_false,mul_zero,add_zero]
    field_simp [ht.ne']
    <;> ring
  · intro i j h
    rw [pairMoment,expect_maxDiluted]
    change t^2*pairMoment (productLaw (fun i=>x i/t)) i j+(1-t)*pairMoment (pointMix x) i j+
      (1-t)*(1-(∑ i,x i)+t)*bit (empty i && empty j)=x i*x j
    rw [productLaw_pair _ _ _ h,pointMix_pair _ _ _ h]
    simp only [empty,bit,Bool.false_and,Bool.false_eq_true,if_false,mul_zero,add_zero]
    field_simp [ht.ne']
    <;> ring

theorem maxDiluted_hit (x : I → ℝ) (t : ℝ) (A : Finset I) :
    expect (maxDilutedLaw x t) (hit A) =
      t^2*(1-∏ i∈A,(1-x i/t))+(1-t)*(∑ i∈A,x i) := by
  rw [expect_maxDiluted,pointMix_hit,productLaw_hit]
  simp [hit,empty]

/-- Elementary reciprocal product lower bound for a union of independent
Bernoulli events. No approximate estimates or external numeric oracle. -/
theorem product_failure_times_one_add_sum (y : I → ℝ) (hy : ∀ i, 0≤y i ∧ y i≤1)
    (A : Finset I) :
    (∏ i∈A,(1-y i))*(1+∑ i∈A,y i) ≤ 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    let P : ℝ := ∏ j∈A,(1-y j)
    let B : ℝ := ∑ j∈A,y j
    have hP : 0≤P := Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hy j).2)
    have hB : 0≤B := Finset.sum_nonneg (fun j _ => (hy j).1)
    have aux : (1-y i)*(1+(y i+B))≤1+B := by
      nlinarith only [sq_nonneg (y i),mul_nonneg (hy i).1 hB]
    calc
      _ = P*((1-y i)*(1+(y i+B))) := by change (1-y i)*P*(1+(y i+B))=_; ring
      _ ≤ P*(1+B) := mul_le_mul_of_nonneg_left aux hP
      _ ≤ 1 := ih

theorem product_union_lower (y : I → ℝ) (hy : ∀ i, 0≤y i ∧ y i≤1) (A : Finset I) :
    (∑ i∈A,y i)/(1+∑ i∈A,y i) ≤ 1-∏ i∈A,(1-y i) := by
  have b : 0≤∑ i∈A,y i := Finset.sum_nonneg (fun i _ => (hy i).1)
  rw [div_le_iff₀ (by linarith only [b])]
  nlinarith only [product_failure_times_one_add_sum y hy A]

#print axioms maxDiluted_pi
#print axioms maxDiluted_hit
#print axioms product_union_lower
end
end MathProofs.CorrelationGapFinite
