import MathProofs.EqualMeansFrontier.EqualMeansTailMargin
namespace OrderValue
noncomputable section

def boundedShoulderOvershoot {n : ℕ} (X : Law n) (m u : ℝ) : ℝ :=
  ∑ i, X.p i * max 0 (min (X.x i) u-m)

theorem boundedShoulderOvershoot_nonneg {n : ℕ} (X : Law n) (m u : ℝ) :
    0≤boundedShoulderOvershoot X m u := by
  unfold boundedShoulderOvershoot
  exact Finset.sum_nonneg fun i _ => mul_nonneg (X.pp i) (le_max_left _ _)

theorem stage_unit_equal_mean_second_overshoot {n : ℕ} (X : Law n) (hx : mu X=1) {l u K : ℝ}
    (hl : 1≤l) (hlu : l≤u) (hK : 0≤K) :
    (l+u)/2+(stop X 1-1)-((l+u)/2-1+K*((u-l)/4))*(2-stop X 1)+K/2*boundedShoulderOvershoot X ((l+u)/2) u ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  let m := (l+u)/2
  let c := m-1+K*((u-l)/4)
  have hm : 1≤m := by dsimp [m]; linarith
  have hc : 0≤c := add_nonneg (sub_nonneg.mpr hm)
    (mul_nonneg hK (div_nonneg (sub_nonneg.mpr hlu) (by norm_num)))
  let V (x : ℝ) : ℝ := max 0 (min x u-m)
  let T (x : ℝ) : ℝ := if 1<x then 1 else 0
  have point (x : ℝ) : m+(max x 1-1)-c*T x+K/2*V x ≤ max x m-K*jensenHinge x l u := by
    by_cases tail : u<x
    · have h1 : 1<x := (hl.trans hlu).trans_lt tail
      have h2 : l≤x := hlu.trans tail.le
      have hm' : m≤x := by dsimp [m]; linarith
      have mu : m≤u := by dsimp [m]; linarith
      simp only [T,V,h1,if_true,max_eq_left h1.le,max_eq_left h2,max_eq_left tail.le,
        max_eq_left hm',c,jensenHinge,min_eq_right tail.le,max_eq_right (sub_nonneg.mpr mu)]
      rw [max_eq_left (show (l+u)/2≤x from hm')]
      dsimp [m]
      ring_nf <;> try exact le_rfl
    by_cases high : m<x
    · have xu : x≤u := le_of_not_gt tail
      have h1 : 1<x := hm.trans_lt high
      have h2 : l≤x := by dsimp [m] at high; linarith
      simp only [T,V,h1,if_true,max_eq_left h1.le,max_eq_left h2,max_eq_right xu,
        max_eq_left high.le,c,jensenHinge,min_eq_left xu,max_eq_right (sub_nonneg.mpr high.le)]
      rw [max_eq_left (show (l+u)/2≤x from high.le)]
      dsimp [m]
      ring_nf <;> try exact le_rfl
    have low : x≤m := le_of_not_gt high
    rw [show V x=0 by
      unfold V
      exact max_eq_left (sub_nonpos.mpr ((min_le_left x u).trans low)),mul_zero,add_zero]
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
      K/2*boundedShoulderOvershoot X ((l+u)/2) u ≤
      stop X m-K*((stop X l+stop X u)/2-stop X m) := by
    simpa only [stop,mul_sub,boundedShoulderOvershoot,V,m] using P
  change m+(stop X 1-1)-c*(2-stop X 1)+K/2*boundedShoulderOvershoot X ((l+u)/2) u ≤ _
  linarith [mul_le_mul_of_nonneg_left Q hc]



#print axioms stage_unit_equal_mean_second_overshoot
end
end OrderValue
