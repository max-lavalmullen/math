import MathProofs.EqualMeansFrontier.EqualMeansRatioEscape
namespace OrderValue
noncomputable section

def lawTest {n : ℕ} (X : Law n) (f : ℝ → ℝ) : ℝ := ∑ i, X.p i*f (X.x i)

theorem unit_abs_deviation {n : ℕ} (X : Law n) (mx : mu X=1) :
    lawTest X (fun x => |x-1|)=2*(stop X 1-1) := by
  have P (x : ℝ) : |x-1|=2*max x 1-x-1 := by
    rcases le_total x 1 with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]; ring
  unfold lawTest
  simp only [P,mul_sub,mul_one,Finset.sum_sub_distrib,mul_left_comm (X.p _),←Finset.mul_sum,X.mass]
  change 2*stop X 1-mu X-1=_
  rw [mx]
  ring

theorem law_test_difference {n : ℕ} (X : Law n) (f g : ℝ → ℝ) (err : ℝ → ℝ)
    (h : ∀ x, 0≤x → |f x-g x|≤err x) :
    |lawTest X f-lawTest X g|≤lawTest X err := by
  unfold lawTest
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |X.p i*f (X.x i)-X.p i*g (X.x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_of_nonneg (X.pp i)]
      exact mul_le_mul_of_nonneg_left (h _ (X.xp i)) (X.pp i)

theorem law_test_shoulder {n : ℕ} (Z : Law n) (mz : mu Z=1) {m u : ℝ}
    (hm : 1≤m) (hu : m≤u) (f : ℝ → ℝ)
    (hf : ∀ x y, |f x-f y|≤|x-y|) (bounded : ∀ x, |f x|≤1) :
    |lawTest Z f-((stop Z 1-1)*f 0+(2-stop Z 1)*f m)| ≤
      3*coldMean Z+shoulderShortfall Z m+boundedShoulderOvershoot Z m u+2*tailProbability Z u := by
  let g := fun x : ℝ => if x≤1 then f 0 else f m
  let e := fun x : ℝ => (if x≤1 then x else 0)+(if 1<x then max 0 (m-x) else 0)+
      max 0 (min x u-m)+2*(if u<x then 1 else 0)
  have P (x : ℝ) (x0 : 0≤x) : |f x-g x|≤e x := by
    by_cases h : x≤1
    · have H := hf x 0
      rw [sub_zero,abs_of_nonneg x0] at H
      simp only [g,e,h,if_true,not_lt_of_ge h,if_false,not_lt_of_ge (h.trans (hm.trans hu)),mul_zero,add_zero]
      exact H.trans (le_add_of_nonneg_right (le_max_left _ _))
    · have h1 := lt_of_not_ge h
      by_cases w : u<x
      · have H := abs_sub_le (f x) (0:ℝ) (f m)
        rw [sub_zero,zero_sub,abs_neg] at H
        simp only [g,e,h,h1,w,if_true,if_false,zero_add,mul_one]
        linarith only [H,bounded x,bounded m,le_max_left 0 (m-x),le_max_left 0 (min x u-m)]
      · have xu := le_of_not_gt w
        have H := hf x m
        simp only [g,e,h,h1,w,if_true,if_false,zero_add,mul_zero,add_zero,min_eq_left xu]
        rcases le_total x m with t|t
        · rw [abs_of_nonpos (sub_nonpos.mpr t)] at H
          rw [max_eq_right (sub_nonneg.mpr t),max_eq_left (sub_nonpos.mpr t),add_zero]
          linarith only [H]
        · rw [abs_of_nonneg (sub_nonneg.mpr t)] at H
          rw [max_eq_left (sub_nonpos.mpr t),max_eq_right (sub_nonneg.mpr t),zero_add]
          exact H
  have E := law_test_difference Z f g e P
  have esum : lawTest Z e=coldMean Z+shoulderShortfall Z m+boundedShoulderOvershoot Z m u+2*tailProbability Z u := by
    unfold lawTest e coldMean shoulderShortfall boundedShoulderOvershoot tailProbability
    simp only [mul_add,mul_left_comm (Z.p _),Finset.sum_add_distrib,←Finset.mul_sum]
  rw [esum] at E
  have gsum : lawTest Z g=f 0+(f m-f 0)*tailProbability Z 1 := by
    have H (x : ℝ) : g x=f 0+(f m-f 0)*(if 1<x then 1 else 0) := by
      by_cases h : 1<x <;> simp [g,h,not_le_of_gt,le_of_not_gt] <;> ring
    unfold lawTest
    simp only [H,mul_add,mul_left_comm (Z.p _),Finset.sum_add_distrib,←Finset.mul_sum,tailProbability]
    rw [←Finset.sum_mul,Z.mass,one_mul]
  have Q := unit_tail_one_cold Z mz
  have G : lawTest Z g-((stop Z 1-1)*f 0+(2-stop Z 1)*f m)=(f 0-f m)*coldMean Z := by
    rw [gsum,show tailProbability Z 1=2-stop Z 1-coldMean Z by linarith only [Q]]
    ring
  have J : |f 0-f m|≤2 := by
    have H := abs_sub_le (f 0) (0:ℝ) (f m)
    rw [sub_zero,zero_sub,abs_neg] at H
    linarith only [H,bounded 0,bounded m]
  calc
    _ = |(lawTest Z f-lawTest Z g)+(lawTest Z g-((stop Z 1-1)*f 0+(2-stop Z 1)*f m))| := by congr 1 <;> ring
    _ ≤ |lawTest Z f-lawTest Z g|+|lawTest Z g-((stop Z 1-1)*f 0+(2-stop Z 1)*f m)| := abs_add_le _ _
    _ ≤ _ := by
      rw [G,abs_mul,abs_of_nonneg (coldMean_nonneg Z)]
      linarith only [E,mul_le_mul_of_nonneg_right J (coldMean_nonneg Z)]

#print axioms unit_abs_deviation
#print axioms law_test_difference
#print axioms law_test_shoulder
end
end OrderValue
