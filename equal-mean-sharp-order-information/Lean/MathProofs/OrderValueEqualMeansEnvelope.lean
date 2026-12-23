import MathProofs.OrderValueLimit

namespace OrderValue
noncomputable section

def jensenHinge (x l u : ℝ) :=
  (max x l + max x u)/2-max x ((l+u)/2)

theorem jensenHinge_cap (x l u : ℝ) (h : l≤u) :
    jensenHinge x l u ≤ (u-l)/4 := by
  simp only [jensenHinge,max_def]
  split_ifs <;> linarith

theorem jensenHinge_mean_cap (x l u : ℝ) (hl : 1≤l) (h : l≤u)
    (hm : 1<(l+u)/2) :
    jensenHinge x l u ≤ (u-l)/(4*((l+u)/2-1))*(max x 1-1) := by
  have hd : 0<4*((l+u)/2-1) := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  by_cases HX : (l+u)/2≤x
  · have h1 : 1≤x := by linarith
    rw [max_eq_left h1]
    have A := mul_le_mul_of_nonneg_right (jensenHinge_cap x l u h) hd.le
    have B := mul_le_mul_of_nonneg_left (show (l+u)/2-1≤x-1 by linarith) (sub_nonneg.mpr h)
    nlinarith [A,B]
  · have Hm : x≤(l+u)/2 := le_of_lt (lt_of_not_ge HX)
    rw [jensenHinge,max_eq_right Hm,max_eq_right (show x≤u by linarith)]
    by_cases Hx : x≤l
    · rw [max_eq_right Hx]
      have Q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_max_right x 1))
      ring_nf at Q ⊢
      linarith
    · have h1 : 1≤x := hl.trans (le_of_lt (lt_of_not_ge Hx))
      rw [max_eq_left h1,max_eq_left (le_of_lt (lt_of_not_ge Hx))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr Hm)]

theorem stage_unit_equal_mean_first {n : ℕ} (X : Law n) {l u K : ℝ}
    (hl : 1≤l) (hlu : l≤u) (hm : 1<(l+u)/2) (hK : 0≤K) :
    (l+u)/2-K*((u-l)/(4*((l+u)/2-1)))*(stop X 1-1) ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  have b (x : ℝ) :
      (l+u)/2-K*((u-l)/(4*((l+u)/2-1)))*(max x 1-1) ≤
        max x ((l+u)/2)-K*jensenHinge x l u := by
    have Z := mul_le_mul_of_nonneg_left (jensenHinge_mean_cap x l u hl hlu hm) hK
    linarith [le_max_right x ((l+u)/2)]
  have E : ∑ i,X.p i*jensenHinge (X.x i) l u =
      (stop X l+stop X u)/2 - stop X ((l+u)/2) := by
    simp only [jensenHinge,div_eq_mul_inv,mul_sub,←mul_assoc,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,stop]
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (b (X.x i)) (X.pp i))
  simp only [mul_sub,mul_left_comm (X.p _),Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,X.mass,one_mul] at S
  simpa only [stop,E,mul_sub] using S

theorem stage_unit_equal_mean_second {n : ℕ} (X : Law n) (hx : mu X=1) {l u K : ℝ}
    (hl : 1≤l) (hlu : l≤u) (hK : 0≤K) :
    (l+u)/2+(stop X 1-1)-((l+u)/2-1+K*((u-l)/4))*(2-stop X 1) ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  let m := (l+u)/2
  let c := m-1+K*((u-l)/4)
  have hm : 1≤m := by dsimp [m]; linarith
  have hc : 0≤c := add_nonneg (sub_nonneg.mpr hm)
    (mul_nonneg hK (div_nonneg (sub_nonneg.mpr hlu) (by norm_num)))
  let T (x : ℝ) : ℝ := if 1<x then 1 else 0
  have point (x : ℝ) : m+(max x 1-1)-c*T x ≤ max x m-K*jensenHinge x l u := by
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
  have P' : m+(stop X 1-1)-c*(∑ i,X.p i*T (X.x i)) ≤
      stop X m-K*((stop X l+stop X u)/2-stop X m) := by simpa only [stop,mul_sub] using P
  change m+(stop X 1-1)-c*(2-stop X 1) ≤ _
  linarith [mul_le_mul_of_nonneg_left Q hc]

#print axioms stage_unit_equal_mean_first
#print axioms stage_unit_equal_mean_second
end
end OrderValue
