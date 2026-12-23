import MathProofs.EqualMeansFrontier.EqualMeansShoulderOvershoot
namespace OrderValue
noncomputable section

def coldMean {n : ℕ} (X : Law n) : ℝ :=
  ∑ i,X.p i*(if X.x i≤1 then X.x i else 0)

def shoulderShortfall {n : ℕ} (X : Law n) (m : ℝ) : ℝ :=
  ∑ i,X.p i*(if 1<X.x i then max 0 (m-X.x i) else 0)

theorem coldMean_nonneg {n : ℕ} (X : Law n) : 0≤coldMean X := by
  unfold coldMean
  exact Finset.sum_nonneg fun i _ => mul_nonneg (X.pp i) (by split <;> simp [X.xp i])

theorem shoulderShortfall_nonneg {n : ℕ} (X : Law n) (m : ℝ) : 0≤shoulderShortfall X m := by
  unfold shoulderShortfall
  exact Finset.sum_nonneg fun i _ => mul_nonneg (X.pp i) (by split <;> simp)

theorem stage_unit_equal_mean_second_low_cold {n : ℕ} (X : Law n) (hx : mu X=1) {l u K : ℝ}
    (hl : 1≤l) (hlu : l≤u) (hK : 0≤K) :
    (l+u)/2+(stop X 1-1)-((l+u)/2-1+K*((u-l)/4))*(2-stop X 1)+((l+u)/2-1+K*((u-l)/4))*coldMean X+shoulderShortfall X ((l+u)/2) ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  let m := (l+u)/2
  let c := m-1+K*((u-l)/4)
  have hm : 1≤m := by dsimp [m]; linarith
  have hc : 0≤c := add_nonneg (sub_nonneg.mpr hm)
    (mul_nonneg hK (div_nonneg (sub_nonneg.mpr hlu) (by norm_num)))
  let V (x : ℝ) : ℝ := if 1<x then max 0 (m-x) else 0
  let T (x : ℝ) : ℝ := if 1<x then 1 else 0
  have point (x : ℝ) : m+(max x 1-1)-c*T x+V x ≤ max x m-K*jensenHinge x l u := by
    by_cases h : 1<x
    · simp only [T,V,h,if_true,max_eq_left h.le,c]
      have D := mul_le_mul_of_nonneg_left (jensenHinge_cap x l u hlu) hK
      have E : x+max 0 (m-x)=max x m := by rw [add_max,add_zero,show x+(m-x)=m by ring]
      linarith only [D,E]
    · have h1 : x≤1 := le_of_not_gt h
      have h2 : x≤l := h1.trans hl
      have h3 : x≤u := h2.trans hlu
      have h4 : x≤m := h1.trans hm
      simp only [T,V,h,if_false,max_eq_right h1,max_eq_right h2,max_eq_right h3,
        max_eq_right h4,jensenHinge,add_zero]
      rw [max_eq_right (show x≤(l+u)/2 from h4)]
      change m+(1-1)-c*0≤m-K*(m-m)
      ring_nf
      exact le_rfl
  have q (x : ℝ) : T x+(if x≤1 then x else 0)=x+1-max x 1 := by
    by_cases h : 1<x
    · simp only [T,h,if_true,if_neg (not_le_of_gt h),max_eq_left h.le]
      ring
    · have w := le_of_not_gt h
      simp only [T,h,if_false,if_pos w,max_eq_right w]
      ring
  have Q : (∑ i,X.p i*T (X.x i))+coldMean X=2-stop X 1 := by
    have H := Finset.sum_congr (show (Finset.univ : Finset (Fin n))=Finset.univ from rfl) (fun i _ =>
      congrArg (fun y : ℝ => X.p i*y) (q (X.x i)))
    simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,X.mass] at H
    change (∑ i,X.p i*T (X.x i))+coldMean X=mu X+1-stop X 1 at H
    rw [hx] at H
    linarith only [H]
  have E : ∑ i,X.p i*jensenHinge (X.x i) l u =
      (stop X l+stop X u)/2 - stop X m := by
    simp only [jensenHinge,div_eq_mul_inv,mul_sub,←mul_assoc,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,stop,m]
  have P := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (point (X.x i)) (X.pp i))
  simp only [mul_sub,mul_add,mul_left_comm (X.p _),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,X.mass,one_mul,E] at P
  have P' : m+(stop X 1-1)-c*(∑ i,X.p i*T (X.x i))+
      shoulderShortfall X m ≤
      stop X m-K*((stop X l+stop X u)/2-stop X m) := by
    simpa only [stop,mul_sub,shoulderShortfall,V] using P
  change m+(stop X 1-1)-c*(2-stop X 1)+c*coldMean X+shoulderShortfall X m ≤ _
  rw [←Q]
  convert P' using 1 <;> ring


#print axioms stage_unit_equal_mean_second_low_cold
end
end OrderValue
