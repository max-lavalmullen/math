import MathProofs.OrderValueFourBernoulli.EqualFourLocalAlgebra
namespace OrderValue
noncomputable section

def eq4Bern (p t : ℝ) : ℝ := max t (1+(1-p)*t)
def eq4LimitH (p q : ℝ) : ℝ := h4F eq4A (eq4Bern p) (eq4Bern q) eq4D
def eq4LimitR (p q : ℝ) : ℝ := r4F eq4A (eq4Bern p) (eq4Bern q) eq4D

/-- A bilinear polynomial nonnegative at the four corners is nonnegative
throughout the rectangle, by exact bilinear interpolation. -/
theorem eq4_bilinear_nonneg (a b c d pl pu ql qu p q : ℝ)
    (hp : pl≤p) (hp' : p≤pu) (hq : ql≤q) (hq' : q≤qu)
    (pw : pl<pu) (qw : ql<qu)
    (h00 : 0≤a+b*pl+c*ql+d*pl*ql)
    (h10 : 0≤a+b*pu+c*ql+d*pu*ql)
    (h01 : 0≤a+b*pl+c*qu+d*pl*qu)
    (h11 : 0≤a+b*pu+c*qu+d*pu*qu) :
    0≤a+b*p+c*q+d*p*q := by
  have n0 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hq')) h00
  have n1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hq')) h10
  have n2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hq)) h01
  have n3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hq)) h11
  have E : (pu-pl)*(qu-ql)*(a+b*p+c*q+d*p*q)=
      (pu-p)*(qu-q)*(a+b*pl+c*ql+d*pl*ql)+
      (p-pl)*(qu-q)*(a+b*pu+c*ql+d*pu*ql)+
      (pu-p)*(q-ql)*(a+b*pl+c*qu+d*pl*qu)+
      (p-pl)*(q-ql)*(a+b*pu+c*qu+d*pu*qu) := by ring
  have H := add_nonneg (add_nonneg (add_nonneg n0 n1) n2) n3
  rw [←E] at H
  exact (mul_nonneg_iff_of_pos_left (mul_pos (sub_pos.2 pw) (sub_pos.2 qw))).1 H

theorem eq4_patch_bilinear (a b c d p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (h00 : 0≤a+b*(53/64)+c*(39/64)+d*(53/64)*(39/64))
    (h10 : 0≤a+b*(55/64)+c*(39/64)+d*(55/64)*(39/64))
    (h01 : 0≤a+b*(53/64)+c*(42/64)+d*(53/64)*(42/64))
    (h11 : 0≤a+b*(55/64)+c*(42/64)+d*(55/64)*(42/64)) :
    0≤a+b*p+c*q+d*p*q :=
  eq4_bilinear_nonneg a b c d _ _ _ _ p q hp hp' hq hq' (by norm_num) (by norm_num) h00 h10 h01 h11

theorem eq4_chamber_pp (p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hu : 0≤eq4U p q) (hv : 0≤eq4V p q) :
    eq4LimitH p q=(((1:ℝ)/24)*p*q+((-1:ℝ)/4)*p+((-1:ℝ)/2)*q+((29:ℝ)/12)) ∧ eq4LimitR p q=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) := by
  have e0 : (eq4A) ((0))=((1:ℝ)) := by
    unfold eq4A
    ring
  have e1 : (eq4A) (((1:ℝ)))=((2:ℝ)) := by
    unfold eq4A
    ring
  have d0 : 0≤((1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e2 : (eq4Bern p) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d1 : 0≤((-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e3 : (eq4Bern p) (((1:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e4 : (eq4Bern q) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d2 : 0≤((-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e5 : (eq4Bern q) (((1:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e6 : (eq4D) ((0))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d0])] <;> ring
  have d3 : 0≤(0) := by norm_num
  have e7 : (eq4D) (((1:ℝ)))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d3])] <;> ring
  have d4 : 0≤(((-1:ℝ)/2)*p*q+((3:ℝ)/2)*p+(-1:ℝ)) := by have h := hu; unfold eq4U at h; nlinarith only [h]
  have e8 : (eq4Bern p) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d4])] <;> ring
  have d5 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e9 : (eq4Bern q) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d5])] <;> ring
  have d6 : 0≤(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e10 : (eq4D) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d6])] <;> ring
  have e11 : (eq4A) ((((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-5:ℝ)/6)*q+(2:ℝ)))=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-5:ℝ)/6)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have e12 : (eq4A) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d7 : 0≤(((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e13 : (eq4Bern q) ((((3:ℝ)/2)))=(((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d7])] <;> ring
  have d8 : 0≤(((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e14 : (eq4D) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d8])] <;> ring
  have d9 : 0≤(((-5:ℝ)/6)*p*q+((7:ℝ)/3)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((7:ℝ)/3) (0:ℝ) ((-5:ℝ)/6) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e15 : (eq4Bern p) ((((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d9])] <;> ring
  have e16 : (eq4A) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((-1:ℝ)/2)*p+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d10 : 0≤(((3:ℝ)/2)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((3:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e17 : (eq4Bern p) ((((3:ℝ)/2)))=(((3:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d10])] <;> ring
  have d11 : 0≤(((-1:ℝ)/2)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e18 : (eq4D) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d11])] <;> ring
  have d12 : 0≤(((-1:ℝ)/3)*p*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) ((-1:ℝ)/3) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e19 : (eq4Bern q) ((((-1:ℝ)/3)*p+(2:ℝ)))=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d12])] <;> ring
  have e20 : (eq4A) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d13 : 0≤(((-1:ℝ)/2)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) ((-1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e21 : (eq4Bern p) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d13])] <;> ring
  have d14 : 0≤(((-1:ℝ)/2)*p*q+(2:ℝ)*q+(-1:ℝ)) := by have h := hv; unfold eq4V at h; nlinarith only [h]
  have e22 : (eq4Bern q) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d14])] <;> ring
  have d15 : 0≤(((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((4:ℝ)/3)) := by
    have H := eq4_patch_bilinear ((4:ℝ)/3) ((-1:ℝ)/3) ((-1:ℝ)/3) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e23 : (eq4D) ((((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((7:ℝ)/3)))=(((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((7:ℝ)/3)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d15])] <;> ring
  have e24 : (eq4A) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4A
    ring
  have e25 : (eq4A) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d16 : 0≤((2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e26 : (eq4Bern p) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d16])] <;> ring
  have d17 : 0≤((-1:ℝ)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e27 : (eq4Bern p) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d17])] <;> ring
  have d18 : 0≤((2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e28 : (eq4Bern q) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d18])] <;> ring
  have d19 : 0≤((1:ℝ)*p*q+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e29 : (eq4Bern q) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d19])] <;> ring
  have e30 : (eq4D) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have e31 : (eq4D) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e32 : (eq4D) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e33 : (eq4A) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(4:ℝ)) := by
    unfold eq4A
    ring
  have d20 : 0≤((-1:ℝ)*p*q+(3:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (3:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e34 : (eq4Bern p) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d20])] <;> ring
  have d21 : 0≤((-1:ℝ)*p*q+(3:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (3:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e35 : (eq4Bern q) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d21])] <;> ring
  have d22 : 0≤((-1:ℝ)*p+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e36 : (eq4D) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d22])] <;> ring
  have d23 : 0≤((-1:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e37 : (eq4D) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d23])] <;> ring
  have d24 : 0≤((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e38 : (eq4D) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d24])] <;> ring
  have P01 : pairF (eq4A) (eq4Bern p)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e1
  have P02 : pairF (eq4A) (eq4Bern q)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e1
  have P03 : pairF (eq4A) (eq4D)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e1
  have P10 : pairF (eq4Bern p) (eq4A)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e3
  have P12 : pairF (eq4Bern p) (eq4Bern q)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e3
  have P13 : pairF (eq4Bern p) (eq4D)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e3
  have P20 : pairF (eq4Bern q) (eq4A)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e5
  have P21 : pairF (eq4Bern q) (eq4Bern p)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e5
  have P23 : pairF (eq4Bern q) (eq4D)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4D) (eq4A)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4D) (eq4Bern p)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4D) (eq4Bern q)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4A) (eq4Bern p)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4A) (eq4Bern q)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P02,P20]; ring
  have M03 : avgF (eq4A) (eq4D)=(((3:ℝ)/2)) := by unfold avgF; rw [P03,P30]; ring
  have M10 : avgF (eq4Bern p) (eq4A)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P10,P01]; ring
  have M12 : avgF (eq4Bern p) (eq4Bern q)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4Bern p) (eq4D)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4Bern q) (eq4A)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P20,P02]; ring
  have M21 : avgF (eq4Bern q) (eq4Bern p)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P21,P12]; ring
  have M23 : avgF (eq4Bern q) (eq4D)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4D) (eq4A)=(((3:ℝ)/2)) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4D) (eq4Bern p)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P31,P13]; ring
  have M32 : avgF (eq4D) (eq4Bern q)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P32,P23]; ring
  have H0 : hF (eq4Bern p) (eq4Bern q) (eq4D)=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-5:ℝ)/6)*q+(2:ℝ)) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4A) (eq4Bern q) (eq4D)=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4A) (eq4Bern p) (eq4D)=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4A) (eq4Bern p) (eq4Bern q)=(((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  have R012 : (eq4A) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(3:ℝ)) := by rw [P12,e24]
  have R013 : (eq4A) (pairF (eq4Bern p) (eq4D))=((-1:ℝ)*p+(3:ℝ)) := by rw [P13,e24]
  have R021 : (eq4A) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(3:ℝ)) := by rw [P21,e25]
  have R023 : (eq4A) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(3:ℝ)) := by rw [P23,e25]
  have R031 : (eq4A) (pairF (eq4D) (eq4Bern p))=((2:ℝ)) := by rw [P31,e1]
  have R032 : (eq4A) (pairF (eq4D) (eq4Bern q))=((2:ℝ)) := by rw [P32,e1]
  have R102 : (eq4Bern p) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e26]
  have R103 : (eq4Bern p) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e26]
  have R120 : (eq4Bern p) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e27]
  have R123 : (eq4Bern p) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(2:ℝ)) := by rw [P23,e27]
  have R130 : (eq4Bern p) (pairF (eq4D) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P30,e3]
  have R132 : (eq4Bern p) (pairF (eq4D) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P32,e3]
  have R201 : (eq4Bern q) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e28]
  have R203 : (eq4Bern q) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e28]
  have R210 : (eq4Bern q) (pairF (eq4Bern p) (eq4A))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P10,e29]
  have R213 : (eq4Bern q) (pairF (eq4Bern p) (eq4D))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P13,e29]
  have R230 : (eq4Bern q) (pairF (eq4D) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P30,e5]
  have R231 : (eq4Bern q) (pairF (eq4D) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P31,e5]
  have R301 : (eq4D) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e30]
  have R302 : (eq4D) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e30]
  have R310 : (eq4D) (pairF (eq4Bern p) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P10,e31]
  have R312 : (eq4D) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P12,e31]
  have R320 : (eq4D) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e32]
  have R321 : (eq4D) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P21,e32]
  constructor
  · unfold eq4LimitH h4F
    rw [H0,H1,H2,H3,e11,e15,e19,e23]
    ring
  · unfold eq4LimitR r4F
    rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
    rw [e25,e24,e33,e34,e26,e27,e35,e28,e29,e36,e37,e30,e32,e38]
    ring

theorem eq4_chamber_pn (p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hu : 0≤eq4U p q) (hv : eq4V p q≤0) :
    eq4LimitH p q=(((1:ℝ)/12)*p*q+((-1:ℝ)/4)*p+((-2:ℝ)/3)*q+((5:ℝ)/2)) ∧ eq4LimitR p q=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) := by
  have e0 : (eq4A) ((0))=((1:ℝ)) := by
    unfold eq4A
    ring
  have e1 : (eq4A) (((1:ℝ)))=((2:ℝ)) := by
    unfold eq4A
    ring
  have d0 : 0≤((1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e2 : (eq4Bern p) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d1 : 0≤((-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e3 : (eq4Bern p) (((1:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e4 : (eq4Bern q) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d2 : 0≤((-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e5 : (eq4Bern q) (((1:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e6 : (eq4D) ((0))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d0])] <;> ring
  have d3 : 0≤(0) := by norm_num
  have e7 : (eq4D) (((1:ℝ)))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d3])] <;> ring
  have d4 : 0≤(((-1:ℝ)/2)*p*q+((3:ℝ)/2)*p+(-1:ℝ)) := by have h := hu; unfold eq4U at h; nlinarith only [h]
  have e8 : (eq4Bern p) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d4])] <;> ring
  have d5 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e9 : (eq4Bern q) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d5])] <;> ring
  have d6 : 0≤(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e10 : (eq4D) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d6])] <;> ring
  have e11 : (eq4A) ((((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-5:ℝ)/6)*q+(2:ℝ)))=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-5:ℝ)/6)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have e12 : (eq4A) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d7 : 0≤(((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e13 : (eq4Bern q) ((((3:ℝ)/2)))=(((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d7])] <;> ring
  have d8 : 0≤(((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e14 : (eq4D) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d8])] <;> ring
  have d9 : 0≤(((-5:ℝ)/6)*p*q+((7:ℝ)/3)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((7:ℝ)/3) (0:ℝ) ((-5:ℝ)/6) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e15 : (eq4Bern p) ((((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d9])] <;> ring
  have e16 : (eq4A) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((-1:ℝ)/2)*p+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d10 : 0≤(((3:ℝ)/2)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((3:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e17 : (eq4Bern p) ((((3:ℝ)/2)))=(((3:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d10])] <;> ring
  have d11 : 0≤(((-1:ℝ)/2)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e18 : (eq4D) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d11])] <;> ring
  have d12 : 0≤(((-1:ℝ)/3)*p*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) ((-1:ℝ)/3) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e19 : (eq4Bern q) ((((-1:ℝ)/3)*p+(2:ℝ)))=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d12])] <;> ring
  have e20 : (eq4A) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d13 : 0≤(((-1:ℝ)/2)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) ((-1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e21 : (eq4Bern p) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d13])] <;> ring
  have d14 : 0≤(((1:ℝ)/2)*p*q+(-2:ℝ)*q+(1:ℝ)) := by have h := hv; unfold eq4V at h; nlinarith only [h]
  have e22 : (eq4Bern q) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d14])] <;> ring
  have d15 : 0≤(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((5:ℝ)/3)) := by
    have H := eq4_patch_bilinear ((5:ℝ)/3) ((-1:ℝ)/3) (-1:ℝ) ((1:ℝ)/6) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e23 : (eq4D) ((((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)))=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d15])] <;> ring
  have e24 : (eq4A) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4A
    ring
  have e25 : (eq4A) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d16 : 0≤((2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e26 : (eq4Bern p) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d16])] <;> ring
  have d17 : 0≤((-1:ℝ)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e27 : (eq4Bern p) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d17])] <;> ring
  have d18 : 0≤((2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e28 : (eq4Bern q) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d18])] <;> ring
  have d19 : 0≤((1:ℝ)*p*q+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e29 : (eq4Bern q) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d19])] <;> ring
  have e30 : (eq4D) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have e31 : (eq4D) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e32 : (eq4D) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e33 : (eq4A) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(4:ℝ)) := by
    unfold eq4A
    ring
  have d20 : 0≤((-1:ℝ)*p*q+(3:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (3:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e34 : (eq4Bern p) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d20])] <;> ring
  have d21 : 0≤((-1:ℝ)*p*q+(3:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (3:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e35 : (eq4Bern q) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d21])] <;> ring
  have d22 : 0≤((-1:ℝ)*p+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e36 : (eq4D) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d22])] <;> ring
  have d23 : 0≤((-1:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e37 : (eq4D) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d23])] <;> ring
  have d24 : 0≤((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e38 : (eq4D) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d24])] <;> ring
  have P01 : pairF (eq4A) (eq4Bern p)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e1
  have P02 : pairF (eq4A) (eq4Bern q)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e1
  have P03 : pairF (eq4A) (eq4D)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e1
  have P10 : pairF (eq4Bern p) (eq4A)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e3
  have P12 : pairF (eq4Bern p) (eq4Bern q)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e3
  have P13 : pairF (eq4Bern p) (eq4D)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e3
  have P20 : pairF (eq4Bern q) (eq4A)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e5
  have P21 : pairF (eq4Bern q) (eq4Bern p)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e5
  have P23 : pairF (eq4Bern q) (eq4D)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4D) (eq4A)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4D) (eq4Bern p)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4D) (eq4Bern q)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4A) (eq4Bern p)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4A) (eq4Bern q)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P02,P20]; ring
  have M03 : avgF (eq4A) (eq4D)=(((3:ℝ)/2)) := by unfold avgF; rw [P03,P30]; ring
  have M10 : avgF (eq4Bern p) (eq4A)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P10,P01]; ring
  have M12 : avgF (eq4Bern p) (eq4Bern q)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4Bern p) (eq4D)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4Bern q) (eq4A)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P20,P02]; ring
  have M21 : avgF (eq4Bern q) (eq4Bern p)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P21,P12]; ring
  have M23 : avgF (eq4Bern q) (eq4D)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4D) (eq4A)=(((3:ℝ)/2)) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4D) (eq4Bern p)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P31,P13]; ring
  have M32 : avgF (eq4D) (eq4Bern q)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P32,P23]; ring
  have H0 : hF (eq4Bern p) (eq4Bern q) (eq4D)=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-5:ℝ)/6)*q+(2:ℝ)) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4A) (eq4Bern q) (eq4D)=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4A) (eq4Bern p) (eq4D)=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4A) (eq4Bern p) (eq4Bern q)=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  have R012 : (eq4A) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(3:ℝ)) := by rw [P12,e24]
  have R013 : (eq4A) (pairF (eq4Bern p) (eq4D))=((-1:ℝ)*p+(3:ℝ)) := by rw [P13,e24]
  have R021 : (eq4A) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(3:ℝ)) := by rw [P21,e25]
  have R023 : (eq4A) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(3:ℝ)) := by rw [P23,e25]
  have R031 : (eq4A) (pairF (eq4D) (eq4Bern p))=((2:ℝ)) := by rw [P31,e1]
  have R032 : (eq4A) (pairF (eq4D) (eq4Bern q))=((2:ℝ)) := by rw [P32,e1]
  have R102 : (eq4Bern p) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e26]
  have R103 : (eq4Bern p) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e26]
  have R120 : (eq4Bern p) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e27]
  have R123 : (eq4Bern p) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(2:ℝ)) := by rw [P23,e27]
  have R130 : (eq4Bern p) (pairF (eq4D) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P30,e3]
  have R132 : (eq4Bern p) (pairF (eq4D) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P32,e3]
  have R201 : (eq4Bern q) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e28]
  have R203 : (eq4Bern q) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e28]
  have R210 : (eq4Bern q) (pairF (eq4Bern p) (eq4A))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P10,e29]
  have R213 : (eq4Bern q) (pairF (eq4Bern p) (eq4D))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P13,e29]
  have R230 : (eq4Bern q) (pairF (eq4D) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P30,e5]
  have R231 : (eq4Bern q) (pairF (eq4D) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P31,e5]
  have R301 : (eq4D) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e30]
  have R302 : (eq4D) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e30]
  have R310 : (eq4D) (pairF (eq4Bern p) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P10,e31]
  have R312 : (eq4D) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P12,e31]
  have R320 : (eq4D) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e32]
  have R321 : (eq4D) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P21,e32]
  constructor
  · unfold eq4LimitH h4F
    rw [H0,H1,H2,H3,e11,e15,e19,e23]
    ring
  · unfold eq4LimitR r4F
    rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
    rw [e25,e24,e33,e34,e26,e27,e35,e28,e29,e36,e37,e30,e32,e38]
    ring

theorem eq4_chamber_np (p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hu : eq4U p q≤0) (hv : 0≤eq4V p q) :
    eq4LimitH p q=(((1:ℝ)/12)*p*q+((-3:ℝ)/8)*p+((-1:ℝ)/2)*q+((5:ℝ)/2)) ∧ eq4LimitR p q=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) := by
  have e0 : (eq4A) ((0))=((1:ℝ)) := by
    unfold eq4A
    ring
  have e1 : (eq4A) (((1:ℝ)))=((2:ℝ)) := by
    unfold eq4A
    ring
  have d0 : 0≤((1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e2 : (eq4Bern p) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d1 : 0≤((-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e3 : (eq4Bern p) (((1:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e4 : (eq4Bern q) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d2 : 0≤((-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e5 : (eq4Bern q) (((1:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e6 : (eq4D) ((0))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d0])] <;> ring
  have d3 : 0≤(0) := by norm_num
  have e7 : (eq4D) (((1:ℝ)))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d3])] <;> ring
  have d4 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*p+(1:ℝ)) := by have h := hu; unfold eq4U at h; nlinarith only [h]
  have e8 : (eq4Bern p) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*p+((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d4])] <;> ring
  have d5 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e9 : (eq4Bern q) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d5])] <;> ring
  have d6 : 0≤(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e10 : (eq4D) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d6])] <;> ring
  have e11 : (eq4A) ((((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((10:ℝ)/3)) := by
    unfold eq4A
    ring
  have e12 : (eq4A) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d7 : 0≤(((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e13 : (eq4Bern q) ((((3:ℝ)/2)))=(((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d7])] <;> ring
  have d8 : 0≤(((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e14 : (eq4D) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d8])] <;> ring
  have d9 : 0≤(((-5:ℝ)/6)*p*q+((7:ℝ)/3)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((7:ℝ)/3) (0:ℝ) ((-5:ℝ)/6) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e15 : (eq4Bern p) ((((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d9])] <;> ring
  have e16 : (eq4A) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((-1:ℝ)/2)*p+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d10 : 0≤(((3:ℝ)/2)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((3:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e17 : (eq4Bern p) ((((3:ℝ)/2)))=(((3:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d10])] <;> ring
  have d11 : 0≤(((-1:ℝ)/2)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e18 : (eq4D) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d11])] <;> ring
  have d12 : 0≤(((-1:ℝ)/3)*p*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) ((-1:ℝ)/3) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e19 : (eq4Bern q) ((((-1:ℝ)/3)*p+(2:ℝ)))=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d12])] <;> ring
  have e20 : (eq4A) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d13 : 0≤(((-1:ℝ)/2)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) ((-1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e21 : (eq4Bern p) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d13])] <;> ring
  have d14 : 0≤(((-1:ℝ)/2)*p*q+(2:ℝ)*q+(-1:ℝ)) := by have h := hv; unfold eq4V at h; nlinarith only [h]
  have e22 : (eq4Bern q) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d14])] <;> ring
  have d15 : 0≤(((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((4:ℝ)/3)) := by
    have H := eq4_patch_bilinear ((4:ℝ)/3) ((-1:ℝ)/3) ((-1:ℝ)/3) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e23 : (eq4D) ((((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((7:ℝ)/3)))=(((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((7:ℝ)/3)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d15])] <;> ring
  have e24 : (eq4A) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4A
    ring
  have e25 : (eq4A) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d16 : 0≤((2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e26 : (eq4Bern p) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d16])] <;> ring
  have d17 : 0≤((-1:ℝ)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e27 : (eq4Bern p) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d17])] <;> ring
  have d18 : 0≤((2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e28 : (eq4Bern q) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d18])] <;> ring
  have d19 : 0≤((1:ℝ)*p*q+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e29 : (eq4Bern q) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d19])] <;> ring
  have e30 : (eq4D) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have e31 : (eq4D) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e32 : (eq4D) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e33 : (eq4A) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(4:ℝ)) := by
    unfold eq4A
    ring
  have d20 : 0≤((-1:ℝ)*p*q+(3:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (3:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e34 : (eq4Bern p) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d20])] <;> ring
  have d21 : 0≤((-1:ℝ)*p*q+(3:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (3:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e35 : (eq4Bern q) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d21])] <;> ring
  have d22 : 0≤((-1:ℝ)*p+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e36 : (eq4D) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d22])] <;> ring
  have d23 : 0≤((-1:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e37 : (eq4D) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d23])] <;> ring
  have d24 : 0≤((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e38 : (eq4D) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d24])] <;> ring
  have P01 : pairF (eq4A) (eq4Bern p)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e1
  have P02 : pairF (eq4A) (eq4Bern q)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e1
  have P03 : pairF (eq4A) (eq4D)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e1
  have P10 : pairF (eq4Bern p) (eq4A)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e3
  have P12 : pairF (eq4Bern p) (eq4Bern q)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e3
  have P13 : pairF (eq4Bern p) (eq4D)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e3
  have P20 : pairF (eq4Bern q) (eq4A)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e5
  have P21 : pairF (eq4Bern q) (eq4Bern p)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e5
  have P23 : pairF (eq4Bern q) (eq4D)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4D) (eq4A)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4D) (eq4Bern p)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4D) (eq4Bern q)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4A) (eq4Bern p)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4A) (eq4Bern q)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P02,P20]; ring
  have M03 : avgF (eq4A) (eq4D)=(((3:ℝ)/2)) := by unfold avgF; rw [P03,P30]; ring
  have M10 : avgF (eq4Bern p) (eq4A)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P10,P01]; ring
  have M12 : avgF (eq4Bern p) (eq4Bern q)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4Bern p) (eq4D)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4Bern q) (eq4A)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P20,P02]; ring
  have M21 : avgF (eq4Bern q) (eq4Bern p)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P21,P12]; ring
  have M23 : avgF (eq4Bern q) (eq4D)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4D) (eq4A)=(((3:ℝ)/2)) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4D) (eq4Bern p)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P31,P13]; ring
  have M32 : avgF (eq4D) (eq4Bern q)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P32,P23]; ring
  have H0 : hF (eq4Bern p) (eq4Bern q) (eq4D)=(((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4A) (eq4Bern q) (eq4D)=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4A) (eq4Bern p) (eq4D)=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4A) (eq4Bern p) (eq4Bern q)=(((-1:ℝ)/3)*p+((-1:ℝ)/3)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  have R012 : (eq4A) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(3:ℝ)) := by rw [P12,e24]
  have R013 : (eq4A) (pairF (eq4Bern p) (eq4D))=((-1:ℝ)*p+(3:ℝ)) := by rw [P13,e24]
  have R021 : (eq4A) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(3:ℝ)) := by rw [P21,e25]
  have R023 : (eq4A) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(3:ℝ)) := by rw [P23,e25]
  have R031 : (eq4A) (pairF (eq4D) (eq4Bern p))=((2:ℝ)) := by rw [P31,e1]
  have R032 : (eq4A) (pairF (eq4D) (eq4Bern q))=((2:ℝ)) := by rw [P32,e1]
  have R102 : (eq4Bern p) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e26]
  have R103 : (eq4Bern p) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e26]
  have R120 : (eq4Bern p) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e27]
  have R123 : (eq4Bern p) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(2:ℝ)) := by rw [P23,e27]
  have R130 : (eq4Bern p) (pairF (eq4D) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P30,e3]
  have R132 : (eq4Bern p) (pairF (eq4D) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P32,e3]
  have R201 : (eq4Bern q) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e28]
  have R203 : (eq4Bern q) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e28]
  have R210 : (eq4Bern q) (pairF (eq4Bern p) (eq4A))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P10,e29]
  have R213 : (eq4Bern q) (pairF (eq4Bern p) (eq4D))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P13,e29]
  have R230 : (eq4Bern q) (pairF (eq4D) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P30,e5]
  have R231 : (eq4Bern q) (pairF (eq4D) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P31,e5]
  have R301 : (eq4D) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e30]
  have R302 : (eq4D) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e30]
  have R310 : (eq4D) (pairF (eq4Bern p) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P10,e31]
  have R312 : (eq4D) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P12,e31]
  have R320 : (eq4D) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e32]
  have R321 : (eq4D) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P21,e32]
  constructor
  · unfold eq4LimitH h4F
    rw [H0,H1,H2,H3,e11,e15,e19,e23]
    ring
  · unfold eq4LimitR r4F
    rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
    rw [e25,e24,e33,e34,e26,e27,e35,e28,e29,e36,e37,e30,e32,e38]
    ring

theorem eq4_chamber_nn (p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hu : eq4U p q≤0) (hv : eq4V p q≤0) :
    eq4LimitH p q=(((1:ℝ)/8)*p*q+((-3:ℝ)/8)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) ∧ eq4LimitR p q=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) := by
  have e0 : (eq4A) ((0))=((1:ℝ)) := by
    unfold eq4A
    ring
  have e1 : (eq4A) (((1:ℝ)))=((2:ℝ)) := by
    unfold eq4A
    ring
  have d0 : 0≤((1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e2 : (eq4Bern p) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d1 : 0≤((-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e3 : (eq4Bern p) (((1:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e4 : (eq4Bern q) ((0))=((1:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d2 : 0≤((-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e5 : (eq4Bern q) (((1:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e6 : (eq4D) ((0))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d0])] <;> ring
  have d3 : 0≤(0) := by norm_num
  have e7 : (eq4D) (((1:ℝ)))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d3])] <;> ring
  have d4 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*p+(1:ℝ)) := by have h := hu; unfold eq4U at h; nlinarith only [h]
  have e8 : (eq4Bern p) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*p+((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d4])] <;> ring
  have d5 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e9 : (eq4Bern q) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d5])] <;> ring
  have d6 : 0≤(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e10 : (eq4D) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d6])] <;> ring
  have e11 : (eq4A) ((((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((10:ℝ)/3)) := by
    unfold eq4A
    ring
  have e12 : (eq4A) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d7 : 0≤(((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e13 : (eq4Bern q) ((((3:ℝ)/2)))=(((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d7])] <;> ring
  have d8 : 0≤(((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e14 : (eq4D) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d8])] <;> ring
  have d9 : 0≤(((-5:ℝ)/6)*p*q+((7:ℝ)/3)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((7:ℝ)/3) (0:ℝ) ((-5:ℝ)/6) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e15 : (eq4Bern p) ((((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d9])] <;> ring
  have e16 : (eq4A) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((-1:ℝ)/2)*p+((5:ℝ)/2)) := by
    unfold eq4A
    ring
  have d10 : 0≤(((3:ℝ)/2)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) ((3:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e17 : (eq4Bern p) ((((3:ℝ)/2)))=(((3:ℝ)/2)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d10])] <;> ring
  have d11 : 0≤(((-1:ℝ)/2)*p+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e18 : (eq4D) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d11])] <;> ring
  have d12 : 0≤(((-1:ℝ)/3)*p*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) ((-1:ℝ)/3) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e19 : (eq4Bern q) ((((-1:ℝ)/3)*p+(2:ℝ)))=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d12])] <;> ring
  have e20 : (eq4A) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d13 : 0≤(((-1:ℝ)/2)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) ((-1:ℝ)/2) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e21 : (eq4Bern p) ((((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d13])] <;> ring
  have d14 : 0≤(((1:ℝ)/2)*p*q+(-2:ℝ)*q+(1:ℝ)) := by have h := hv; unfold eq4V at h; nlinarith only [h]
  have e22 : (eq4Bern q) ((((-1:ℝ)/2)*p+(2:ℝ)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d14])] <;> ring
  have d15 : 0≤(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((5:ℝ)/3)) := by
    have H := eq4_patch_bilinear ((5:ℝ)/3) ((-1:ℝ)/3) (-1:ℝ) ((1:ℝ)/6) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e23 : (eq4D) ((((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)))=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d15])] <;> ring
  have e24 : (eq4A) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4A
    ring
  have e25 : (eq4A) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4A
    ring
  have d16 : 0≤((2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e26 : (eq4Bern p) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d16])] <;> ring
  have d17 : 0≤((-1:ℝ)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e27 : (eq4Bern p) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d17])] <;> ring
  have d18 : 0≤((2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e28 : (eq4Bern q) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d18])] <;> ring
  have d19 : 0≤((1:ℝ)*p*q+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_bilinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e29 : (eq4Bern q) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_right (by linarith only [d19])] <;> ring
  have e30 : (eq4D) (((2:ℝ)))=((2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have e31 : (eq4D) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e32 : (eq4D) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e33 : (eq4A) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(4:ℝ)) := by
    unfold eq4A
    ring
  have d20 : 0≤((-1:ℝ)*p*q+(3:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (3:ℝ) (0:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e34 : (eq4Bern p) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d20])] <;> ring
  have d21 : 0≤((-1:ℝ)*p*q+(3:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_bilinear (-1:ℝ) (0:ℝ) (3:ℝ) (-1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e35 : (eq4Bern q) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4Bern
    rw [max_eq_left (by linarith only [d21])] <;> ring
  have d22 : 0≤((-1:ℝ)*p+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e36 : (eq4D) (((-1:ℝ)*p+(3:ℝ)))=((-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d22])] <;> ring
  have d23 : 0≤((-1:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e37 : (eq4D) (((-1:ℝ)*q+(3:ℝ)))=((-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d23])] <;> ring
  have d24 : 0≤((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_bilinear (2:ℝ) (-1:ℝ) (-2:ℝ) (1:ℝ) p q hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e38 : (eq4D) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d24])] <;> ring
  have P01 : pairF (eq4A) (eq4Bern p)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e1
  have P02 : pairF (eq4A) (eq4Bern q)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e1
  have P03 : pairF (eq4A) (eq4D)=((2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e1
  have P10 : pairF (eq4Bern p) (eq4A)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e3
  have P12 : pairF (eq4Bern p) (eq4Bern q)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e3
  have P13 : pairF (eq4Bern p) (eq4D)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e3
  have P20 : pairF (eq4Bern q) (eq4A)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e5
  have P21 : pairF (eq4Bern q) (eq4Bern p)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e5
  have P23 : pairF (eq4Bern q) (eq4D)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4D) (eq4A)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4D) (eq4Bern p)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern p) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4D) (eq4Bern q)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4Bern q) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4A) (eq4Bern p)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4A) (eq4Bern q)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P02,P20]; ring
  have M03 : avgF (eq4A) (eq4D)=(((3:ℝ)/2)) := by unfold avgF; rw [P03,P30]; ring
  have M10 : avgF (eq4Bern p) (eq4A)=(((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P10,P01]; ring
  have M12 : avgF (eq4Bern p) (eq4Bern q)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4Bern p) (eq4D)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4Bern q) (eq4A)=(((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P20,P02]; ring
  have M21 : avgF (eq4Bern q) (eq4Bern p)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P21,P12]; ring
  have M23 : avgF (eq4Bern q) (eq4D)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4D) (eq4A)=(((3:ℝ)/2)) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4D) (eq4Bern p)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P31,P13]; ring
  have M32 : avgF (eq4D) (eq4Bern q)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P32,P23]; ring
  have H0 : hF (eq4Bern p) (eq4Bern q) (eq4D)=(((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4A) (eq4Bern q) (eq4D)=(((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4A) (eq4Bern p) (eq4D)=(((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4A) (eq4Bern p) (eq4Bern q)=(((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  have R012 : (eq4A) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(3:ℝ)) := by rw [P12,e24]
  have R013 : (eq4A) (pairF (eq4Bern p) (eq4D))=((-1:ℝ)*p+(3:ℝ)) := by rw [P13,e24]
  have R021 : (eq4A) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(3:ℝ)) := by rw [P21,e25]
  have R023 : (eq4A) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(3:ℝ)) := by rw [P23,e25]
  have R031 : (eq4A) (pairF (eq4D) (eq4Bern p))=((2:ℝ)) := by rw [P31,e1]
  have R032 : (eq4A) (pairF (eq4D) (eq4Bern q))=((2:ℝ)) := by rw [P32,e1]
  have R102 : (eq4Bern p) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e26]
  have R103 : (eq4Bern p) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e26]
  have R120 : (eq4Bern p) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e27]
  have R123 : (eq4Bern p) (pairF (eq4Bern q) (eq4D))=((-1:ℝ)*q+(2:ℝ)) := by rw [P23,e27]
  have R130 : (eq4Bern p) (pairF (eq4D) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P30,e3]
  have R132 : (eq4Bern p) (pairF (eq4D) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P32,e3]
  have R201 : (eq4Bern q) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e28]
  have R203 : (eq4Bern q) (pairF (eq4A) (eq4D))=((2:ℝ)) := by rw [P03,e28]
  have R210 : (eq4Bern q) (pairF (eq4Bern p) (eq4A))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P10,e29]
  have R213 : (eq4Bern q) (pairF (eq4Bern p) (eq4D))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P13,e29]
  have R230 : (eq4Bern q) (pairF (eq4D) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P30,e5]
  have R231 : (eq4Bern q) (pairF (eq4D) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P31,e5]
  have R301 : (eq4D) (pairF (eq4A) (eq4Bern p))=((2:ℝ)) := by rw [P01,e30]
  have R302 : (eq4D) (pairF (eq4A) (eq4Bern q))=((2:ℝ)) := by rw [P02,e30]
  have R310 : (eq4D) (pairF (eq4Bern p) (eq4A))=((-1:ℝ)*p+(2:ℝ)) := by rw [P10,e31]
  have R312 : (eq4D) (pairF (eq4Bern p) (eq4Bern q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P12,e31]
  have R320 : (eq4D) (pairF (eq4Bern q) (eq4A))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e32]
  have R321 : (eq4D) (pairF (eq4Bern q) (eq4Bern p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P21,e32]
  constructor
  · unfold eq4LimitH h4F
    rw [H0,H1,H2,H3,e11,e15,e19,e23]
    ring
  · unfold eq4LimitR r4F
    rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
    rw [e25,e24,e33,e34,e26,e27,e35,e28,e29,e36,e37,e30,e32,e38]
    ring

theorem equal_four_patch_formulas (p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64) :
    eq4LimitH p q=eq4LocalH p q ∧ eq4LimitR p q=eq4LocalR p q := by
  rcases le_total 0 (eq4U p q) with hu|hu <;>
  rcases le_total 0 (eq4V p q) with hv|hv
  · obtain ⟨H,R⟩ := eq4_chamber_pp p q hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4LocalH eq4LocalR
    rw [max_eq_right (neg_nonpos.2 hu),max_eq_right (neg_nonpos.2 hv)]
    constructor <;> ring
  · obtain ⟨H,R⟩ := eq4_chamber_pn p q hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4LocalH eq4LocalR
    rw [max_eq_right (neg_nonpos.2 hu),max_eq_left (neg_nonneg.2 hv)]
    unfold eq4V
    constructor <;> ring
  · obtain ⟨H,R⟩ := eq4_chamber_np p q hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4LocalH eq4LocalR
    rw [max_eq_left (neg_nonneg.2 hu),max_eq_right (neg_nonpos.2 hv)]
    unfold eq4U
    constructor <;> ring
  · obtain ⟨H,R⟩ := eq4_chamber_nn p q hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4LocalH eq4LocalR
    rw [max_eq_left (neg_nonneg.2 hu),max_eq_left (neg_nonneg.2 hv)]
    unfold eq4U eq4V
    constructor <;> ring

theorem equal_four_patch_bound (p q : ℝ)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64) :
    eq4Rho (Real.sqrt 3)*eq4LimitR p q≤eq4LimitH p q := by
  let r:=Real.sqrt (3:ℝ)
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have r0 : 0≤r := Real.sqrt_nonneg _
  have hl : (1732050807:ℝ)/1000000000≤r := by
    by_contra! h
    nlinarith only [hr,r0,h,mul_nonneg r0 (show 0≤(1732050807:ℝ)/1000000000-r by linarith)]
  have hu : r≤(1732050808:ℝ)/1000000000 := by
    by_contra! h
    nlinarith only [hr,r0,h,mul_nonneg r0 (show 0≤r-(1732050808:ℝ)/1000000000 by linarith)]
  obtain ⟨H,R⟩ := equal_four_patch_formulas p q hp hp' hq hq'
  rw [H,R]
  exact equal_four_local_formula_bound r p q hr hl hu (by linarith only [hp]) (by linarith only [hp'])

#print axioms eq4_bilinear_nonneg
#print axioms equal_four_patch_formulas
#print axioms equal_four_patch_bound
end
end OrderValue
