import MathProofs.OrderValueEqualMeansScalar
namespace OrderValue
noncomputable section

def tailProbability {n : ℕ} (X : Law n) (u : ℝ) : ℝ :=
  ∑ i, X.p i * (if u < X.x i then 1 else 0)

theorem tailProbability_nonneg {n : ℕ} (X : Law n) (u : ℝ) :
    0 ≤ tailProbability X u := by
  unfold tailProbability
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (X.pp i) (by split <;> norm_num)

theorem stage_unit_equal_mean_second_tail {n : ℕ} (X : Law n) (hx : mu X=1) {l u K : ℝ}
    (hl : 1≤l) (hlu : l≤u) (hK : 0≤K) :
    (l+u)/2+(stop X 1-1)-((l+u)/2-1+K*((u-l)/4))*(2-stop X 1)+K*((u-l)/4)*tailProbability X u ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  let m := (l+u)/2
  let c := m-1+K*((u-l)/4)
  have hm : 1≤m := by dsimp [m]; linarith
  have hc : 0≤c := add_nonneg (sub_nonneg.mpr hm)
    (mul_nonneg hK (div_nonneg (sub_nonneg.mpr hlu) (by norm_num)))
  let V (x : ℝ) : ℝ := if u<x then 1 else 0
  let T (x : ℝ) : ℝ := if 1<x then 1 else 0
  have point (x : ℝ) : m+(max x 1-1)-c*T x+K*((u-l)/4)*V x ≤ max x m-K*jensenHinge x l u := by
    by_cases tail : u<x
    · have h1 : 1<x := (hl.trans hlu).trans_lt tail
      have h2 : l≤x := hlu.trans tail.le
      have hm' : m≤x := by dsimp [m]; linarith
      simp only [T,V,tail,h1,if_true,max_eq_left h1.le,max_eq_left h2,max_eq_left tail.le,
        max_eq_left hm',c,jensenHinge]
      rw [max_eq_left (show (l+u)/2≤x from hm')]
      ring_nf
      exact le_rfl
    simp only [V,if_neg tail,mul_zero,add_zero]
    by_cases h : 1<x
    · simp only [T,h,if_true,max_eq_left h.le,c]
      have D := mul_le_mul_of_nonneg_left (jensenHinge_cap x l u hlu) hK
      linarith [le_max_left x m]
    · have h1 : x≤1 := le_of_not_gt h
      have h2 : x≤l := h1.trans hl
      have h3 : x≤u := h2.trans hlu
      have h4 : x≤m := h1.trans hm
      simp only [T,h,if_false,max_eq_right h1,max_eq_right h2,max_eq_right h3,
        max_eq_right h4,jensenHinge]
      rw [max_eq_right (show x≤(l+u)/2 from h4)]
      change m+(1-1)-c*0≤m-K*(m-m)
      ring_nf
      exact le_rfl
  have q (x : ℝ) (px : 0≤x) : T x≤x+1-max x 1 := by
    by_cases h : 1<x
    · simp only [T,h,if_true,max_eq_left h.le]
      linarith
    · simp only [T,h,if_false,max_eq_right (le_of_not_gt h)]
      linarith
  have Q : (∑ i,X.p i*T (X.x i))≤2-stop X 1 := by
    have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (q (X.x i) (X.xp i)) (X.pp i))
    simp only [mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,X.mass] at S
    change (∑ i,X.p i*T (X.x i))≤mu X+1-stop X 1 at S
    simpa [hx,show (1:ℝ)+1=2 by norm_num] using S
  have E : ∑ i,X.p i*jensenHinge (X.x i) l u =
      (stop X l+stop X u)/2 - stop X m := by
    simp only [jensenHinge,div_eq_mul_inv,mul_sub,←mul_assoc,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,stop,m]
  have P := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (point (X.x i)) (X.pp i))
  simp only [mul_sub,mul_add,mul_left_comm (X.p _),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,X.mass,one_mul,E] at P
  have P' : m+(stop X 1-1)-c*(∑ i,X.p i*T (X.x i))+
      K*((u-l)/4)*tailProbability X u ≤
      stop X m-K*((stop X l+stop X u)/2-stop X m) := by
    simpa only [stop,mul_sub,tailProbability,V] using P
  change m+(stop X 1-1)-c*(2-stop X 1)+K*((u-l)/4)*tailProbability X u ≤ _
  linarith [mul_le_mul_of_nonneg_left Q hc]


#print axioms stage_unit_equal_mean_second_tail
end
end OrderValue
