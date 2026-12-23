import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace ManySure
noncomputable section

def c : ℝ := Real.sqrt 11 - 3

theorem c_properties : 0 < c ∧ (31/100:ℝ) < c ∧ c^2+6*c=2 := by
  have hs : (Real.sqrt 11)^2=11 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (11:ℝ)
  have hl : (331/100:ℝ)<Real.sqrt 11 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤331/100+Real.sqrt 11 by positivity)]
  unfold c
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

def raw (x y : ℝ) := x-(1-x)*y
def k (x y : ℝ) := max 0 (raw x y)
def gap (x y K : ℝ) := c*(2+x+y+K)-2*(x+y-K)

theorem diagonal (y : ℝ) (hy : 0≤y) : 0≤gap y y (2*y*y) := by
  have hc := c_properties.2.1
  have hpos : 0≤2+2*y+2*y*y := by positivity
  have hmul := mul_nonneg (sub_nonneg.mpr hc.le) hpos
  unfold gap
  nlinarith [sq_nonneg (462*y-169)]

theorem boundary (y : ℝ) (hy : 0≤y) :
    0≤gap (y/(1+y)) y (2*(y/(1+y))*y) := by
  have hp : 0<1+y := by linarith
  have hc := c_properties
  have ha : 0<3*c+2 := by linarith [hc.1]
  have hdisc : (4*c-4)^2=4*(3*c+2)*(2*c) := by
    nlinarith [hc.2.2]
  have hh : 0≤(3*c+2)*((3*c+2)*y^2+(4*c-4)*y+2*c) := by
    calc
      _ = ((2*(3*c+2)*y+(4*c-4))^2)/4 := by linear_combination -hdisc / 4
      _ ≥ 0 := by positivity
  have hq : 0≤(3*c+2)*y^2+(4*c-4)*y+2*c :=
    nonneg_of_mul_nonneg_right hh ha
  have he : (1+y)*gap (y/(1+y)) y (2*(y/(1+y))*y) =
      (3*c+2)*y^2+(4*c-4)*y+2*c := by
    unfold gap
    field_simp [ne_of_gt hp]
    <;> ring
  exact nonneg_of_mul_nonneg_right (he.symm ▸ hq) hp

theorem affine_between (f : ℝ→ℝ) (a b x u v : ℝ)
    (hx : a≤x) (hx' : x≤b)
    (H : ∀ t, f t=u*t+v) (ha : 0≤f a) (hb : 0≤f b) : 0≤f x := by
  rw [H] at ha hb ⊢
  rcases le_total 0 u with hu|hu
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hx)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr hu) (sub_nonneg.mpr hx')]

theorem sorted_gap (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
    0≤gap x y (k x y+k y x) := by
  have hy0 : 0≤y := hx.trans hxy
  have hp : 0<1+y := by linarith
  have hB : 0≤raw y x := by
    unfold raw
    nlinarith [mul_nonneg hx hy0]
  have hbd : 0≤y/(1+y) := by positivity
  have hbd' : y/(1+y)≤y := by
    rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg y]
  rw [k,k,max_eq_right hB]
  rcases le_total (y/(1+y)) x with hh|hh
  · have hA : 0≤raw x y := by
      rw [div_le_iff₀ hp] at hh
      unfold raw
      linarith
    rw [max_eq_right hA]
    have he : raw x y+raw y x=2*x*y := by unfold raw; ring
    rw [he]
    apply affine_between (fun t=>gap t y (2*t*y)) (y/(1+y)) y x
      (c*(1+2*y)-2*(1-2*y)) (c*(2+y)-2*y) hh hxy
    · intro t; unfold gap; ring
    · exact boundary y hy0
    · exact diagonal y hy0
  · have hA : raw x y≤0 := by
      rw [le_div_iff₀ hp] at hh
      unfold raw
      linarith
    rw [max_eq_left hA,zero_add]
    apply affine_between (fun t=>gap t y (raw y t)) 0 (y/(1+y)) x
      (c*y-2*(2-y)) (c*(2+2*y)) hx hh
    · intro t; unfold gap raw; ring
    · unfold gap raw
      have := c_properties.1
      nlinarith [mul_nonneg this.le hy0]
    · have hEq : raw y (y/(1+y))=2*(y/(1+y))*y := by
        unfold raw
        field_simp [ne_of_gt hp]
        <;> ring
      rw [hEq]
      exact boundary y hy0

theorem global_gap (x y K : ℝ) (hx : 0≤x) (hy : 0≤y) (hx' : x≤1) (hy' : y≤1)
    (hK : k x y+k y x≤K) :
    2*(x+y-K)≤c*(2+x+y+K) := by
  have H : 0≤gap x y (k x y+k y x) := by
    rcases le_total x y with h|h
    · exact sorted_gap x y hx h hy'
    · have E : gap x y (k x y+k y x)=gap y x (k y x+k x y) := by unfold gap; ring
      rw [E]
      exact sorted_gap y x hy h hx'
  unfold gap at H
  have hc := c_properties.1
  nlinarith [mul_nonneg (show 0≤c+2 by linarith) (sub_nonneg.mpr hK)]

#print axioms global_gap
end
end ManySure
