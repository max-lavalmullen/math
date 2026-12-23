import MathProofs.CorrelationGapFiniteLowMassStability

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Removing a specified element strengthens the elementary product bound:
if `a` is the total, `a / (1 + a - y j)` is a lower bound on the hit. -/
theorem product_union_lower_with_coordinate (y : I → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤1) (A : Finset I) {j : I} (hj : j∈A) :
    (∑ i∈A,y i)/(1+∑ i∈A.erase j,y i) ≤ 1-∏ i∈A,(1-y i) := by
  let b : ℝ := ∑ i∈A.erase j,y i
  let P : ℝ := ∏ i∈A.erase j,(1-y i)
  have hb : 0≤b := Finset.sum_nonneg (fun i _ => (hy i).1)
  have b1 : 0<1+b := by linarith only [hb]
  have sq : (∑ i∈A,y i)=b+y j := (Finset.sum_erase_add A y hj).symm
  have qp : (∏ i∈A,(1-y i))=(1-y j)*P :=
    (Finset.mul_prod_erase A (fun v => 1-y v) hj).symm
  have h := product_failure_times_one_add_sum y hy (A.erase j)
  change P*(1+b)≤1 at h
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hy j).2)
  rw [sq,qp,div_le_iff₀ b1]
  nlinarith only [h']

/-- A closed-form positive bonus for hitting any set that includes `j`
but excludes `i`, if these coordinates have positive probabilities. -/
theorem maxDiluted_hit_margin (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (s0 : 0<total x) (A : Finset I) {i j : I} (hi : i∉A) (hj : j∈A) :
    retained (total x) t*(∑ l∈A,x l)+
      min (t^2*x i/total x) (t^2*(x j)^2/(total x)^2) ≤
      expect (maxDilutedLaw x t) (hit A) := by
  let a : ℝ := ∑ l∈A,x l
  let s := total x
  let y : I → ℝ := fun l=>x l/t
  have ha : 0≤a := Finset.sum_nonneg (fun l _ => (hx l).1)
  have hax : x j≤a := Finset.single_le_sum (fun l _ => (hx l).1) hj
  have his : x i+a≤s := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert i A))
      (fun l _ _ => (hx l).1)
    rwa [Finset.sum_insert hi] at hh
  change retained s t*a+min (t^2*x i/s) (t^2*(x j)^2/s^2)≤_
  rw [maxDiluted_hit]
  change retained s t*a+min (t^2*x i/s) (t^2*(x j)^2/s^2)≤
    t^2*(1-∏ l∈A,(1-y l))+(1-t)*a
  have ident : retained s t*a=t^2*(a/s)+(1-t)*a := by unfold retained; ring
  rw [ident]
  by_cases hitK : k∈A
  · have hyk : y k=1 := by dsimp [y]; rw [hk,div_self ht.ne']
    have pe : (∏ l∈A,(1-y l))=0 := Finset.prod_eq_zero hitK (by rw [hyk,sub_self])
    rw [pe,sub_zero,mul_one]
    have he := mul_le_mul_of_nonneg_left ((div_le_one s0).mpr his) (sq_nonneg t)
    change t^2*((x i+a)/s)≤t^2*1 at he
    rw [add_div,mul_add,mul_one] at he
    have hp := min_le_left (t^2*x i/s) (t^2*(x j)^2/s^2)
    have e : t^2*x i/s=t^2*(x i/s) := by ring
    rw [e] at ⊢ hp
    linarith only [he,hp]
  · have hAs : t+a≤s := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert k A))
        (fun l _ _ => (hx l).1)
      rwa [Finset.sum_insert hitK,hk] at h
    have hy (l : I) : 0≤y l ∧ y l≤1 := ⟨div_nonneg (hx l).1 ht.le,(div_le_one ht).mpr (hx l).2⟩
    have hsum : (∑ l∈A,y l)=a/t := by simp only [y,a,div_eq_mul_inv,Finset.sum_mul]
    let b : ℝ := ∑ l∈A.erase j,x l
    have hb : 0≤b := Finset.sum_nonneg (fun l _ => (hx l).1)
    have hab : b+x j=a := Finset.sum_erase_add A x hj
    have hsum' : (∑ l∈A.erase j,y l)=b/t := by simp only [y,b,div_eq_mul_inv,Finset.sum_mul]
    have hu := product_union_lower_with_coordinate y hy A hj
    rw [hsum,hsum'] at hu
    have hta : 0<t+b := add_pos_of_pos_of_nonneg ht hb
    have eq : (a/t)/(1+b/t)=a/(t+b) := by
      have h : 1+b/t=(t+b)/t := by field_simp [ht.ne']
      rw [h]
      field_simp [ht.ne',hta.ne']
    rw [eq] at hu
    have hb' : t+b≤s := by linarith only [hab,hAs,(hx j).1]
    have dz : 0<(t+b)*s := mul_pos hta s0
    have e1 : a/(t+b)-a/s = a*(s-(t+b))/((t+b)*s) := by
      field_simp [hta.ne',s0.ne'] <;> ring
    have e2 : (x j)^2/s^2≤a*(s-(t+b))/((t+b)*s) := by
      have hj0 := (hx j).1
      have hsx : x j≤s-(t+b) := by linarith only [hab,hAs]
      have hn1 := mul_le_mul_of_nonneg_right hax hj0
      have hn2 := mul_le_mul_of_nonneg_left hsx ha
      have hd : (t+b)*s≤s^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hb' s0.le
      calc
        _ ≤ (x j)^2/((t+b)*s) := div_le_div_of_nonneg_left (sq_nonneg _) dz hd
        _ ≤ _ := by apply div_le_div_of_nonneg_right _ dz.le; nlinarith only [hn1,hn2]
    rw [← e1] at e2
    have sum_lb : a/s+(x j)^2/s^2≤1-∏ l∈A,(1-y l) := by linarith only [e2,hu]
    have w := mul_le_mul_of_nonneg_left sum_lb (sq_nonneg t)
    rw [mul_add] at w
    have hp := min_le_right (t^2*x i/s) (t^2*(x j)^2/s^2)
    have e : t^2*(x j)^2/s^2=t^2*((x j)^2/s^2) := by ring
    rw [e] at ⊢ hp
    linarith only [w,hp]

theorem sharp_witness_stability (x : I → ℝ) (k : I) {t : ℝ}
    (ht : 0<t) (hk : x k=t) (hx : ∀ l,0≤x l ∧ x l≤t)
    (ts : t<total x) (s1 : total x≤1)
    {p : Law I} (hp : HasMarginals p x) {f : Bundle I → ℝ} (hf : Admissible f)
    {i j : I} (lt : f (single i)<f (single j)) :
    (1-retained (total x) t)*f empty+
      min (t^2*x i/total x) (t^2*(x j)^2/(total x)^2)*(f (single j)-f (single i))
    ≤ expect (maxDilutedLaw x t) f-retained (total x) t*expect p f := by
  let s := total x
  let r := retained s t
  let q := maxDilutedLaw x t
  let d := min (t^2*x i/s) (t^2*(x j)^2/s^2)
  let g (S : Bundle I) := f S-f empty
  have s0 : 0<s := ht.trans ts
  have t1 : t≤1 := ts.le.trans s1
  have hq := (fixed_marginal_uniform_witness x k ht hk hx s0 s1).1
  have r0 : 0≤r := add_nonneg (sub_nonneg.mpr t1) (div_nonneg (sq_nonneg _) s0.le)
  have gn : Admissible g := normalized_admissible hf
  have gz : g empty=0 := sub_self _
  have H := singleton_stability_of_hit_bonus x k ht hk hx s0 s1 gn
    (show g (single i)<g (single j) from sub_lt_sub_right lt _)
    (fun A hi hj => maxDiluted_hit_margin x k ht hk hx s0 A hi hj)
  have U := mul_le_mul_of_nonneg_left (normalized_expect_upper gn gz hp) r0
  change r*expect p g ≤ r*(∑ l,x l*g (single l)) at U
  change r*(∑ l,x l*g (single l))+d*(g (single j)-g (single i))≤expect q g at H
  have hpg : expect p g=expect p f-f empty := expect_shift _ _ hp _ _
  have hqg : expect q g=expect q f-f empty := expect_shift _ _ hq.toHasMarginals _ _
  rw [hpg] at U
  rw [hqg] at H
  change (1-r)*f empty+d*(f (single j)-f (single i))≤expect q f-r*expect p f
  dsimp [g] at H U
  linarith only [H,U]

#print axioms product_union_lower_with_coordinate
#print axioms maxDiluted_hit_margin
#print axioms sharp_witness_stability
end
end MathProofs.CorrelationGapFinite
