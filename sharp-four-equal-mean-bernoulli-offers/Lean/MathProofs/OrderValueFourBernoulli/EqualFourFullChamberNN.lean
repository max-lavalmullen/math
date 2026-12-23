import MathProofs.OrderValueFourBernoulli.EqualFourFullPrelude
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem eq4_full_chamber_nn (e p q : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hu : eq4U p q≤0) (hv : eq4FV e p q≤0) :
    eq4FullH e p q=(((-1:ℝ)/12)*e*p*q+((7:ℝ)/24)*e*p+((3:ℝ)/8)*e*q+((-5:ℝ)/4)*e+((1:ℝ)/8)*p*q+((-3:ℝ)/8)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) ∧ eq4FullR e p q=(((-1:ℝ)/24)*e*p*q+((5:ℝ)/24)*e*p+((7:ℝ)/24)*e*q+((-29:ℝ)/24)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+((-2:ℝ)/3)*q+((31:ℝ)/12)) := by
  have d0 : 0≤((1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e0 : (eq4BernW e) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d1 : 0≤((-1:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e1 : (eq4BernW e) (((1:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e2 : (eq4BernW p) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d2 : 0≤((-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e3 : (eq4BernW p) (((1:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e4 : (eq4BernW q) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d3 : 0≤((-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e5 : (eq4BernW q) (((1:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d3])] <;> ring
  have e6 : (eq4D) ((0))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d0])] <;> ring
  have d4 : 0≤(0) := by norm_num
  have e7 : (eq4D) (((1:ℝ)))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by linarith only [d4])] <;> ring
  have d5 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*p+(1:ℝ)) := by have h := hu; unfold eq4U at h; nlinarith only [h]
  have e8 : (eq4BernW p) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*p+((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d5])] <;> ring
  have d6 : 0≤(((1:ℝ)/2)*p*q+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e9 : (eq4BernW q) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d6])] <;> ring
  have d7 : 0≤(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) ((-1:ℝ)/2) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e10 : (eq4D) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d7])] <;> ring
  have d8 : 0≤(((-1:ℝ)/3)*e*p*q+((5:ℝ)/6)*e*p+((5:ℝ)/6)*e*q+((-7:ℝ)/3)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-7:ℝ)/3) ((5:ℝ)/6) ((5:ℝ)/6) ((-1:ℝ)/3) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e11 : (eq4BernW e) ((((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((-1:ℝ)/3)*e*p*q+((5:ℝ)/6)*e*p+((5:ℝ)/6)*e*q+((-7:ℝ)/3)*e+((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((10:ℝ)/3)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d8])] <;> ring
  have d9 : 0≤(((1:ℝ)/2)*e*q+((-3:ℝ)/2)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) ((1:ℝ)/2) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e12 : (eq4BernW e) ((((-1:ℝ)/2)*q+((3:ℝ)/2)))=(((1:ℝ)/2)*e*q+((-3:ℝ)/2)*e+((-1:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d9])] <;> ring
  have d10 : 0≤(((1:ℝ)/2)*e*q+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) ((1:ℝ)/2) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e13 : (eq4BernW q) ((((-1:ℝ)/2)*e+((3:ℝ)/2)))=(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*e+((-3:ℝ)/2)*q+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d10])] <;> ring
  have d11 : 0≤(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e14 : (eq4D) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d11])] <;> ring
  have d12 : 0≤(((1:ℝ)/3)*e*p*q+((-5:ℝ)/6)*e*p+((-5:ℝ)/6)*p*q+((7:ℝ)/3)*p+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) ((7:ℝ)/3) (0:ℝ) ((-5:ℝ)/6) (0:ℝ) ((-5:ℝ)/6) (0:ℝ) ((1:ℝ)/3) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e15 : (eq4BernW p) ((((1:ℝ)/3)*e*q+((-5:ℝ)/6)*e+((-5:ℝ)/6)*q+((7:ℝ)/3)))=(((1:ℝ)/3)*e*q+((-5:ℝ)/6)*e+((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d12])] <;> ring
  have d13 : 0≤(((1:ℝ)/2)*e*p+((-3:ℝ)/2)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e16 : (eq4BernW e) ((((-1:ℝ)/2)*p+((3:ℝ)/2)))=(((1:ℝ)/2)*e*p+((-3:ℝ)/2)*e+((-1:ℝ)/2)*p+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d13])] <;> ring
  have d14 : 0≤(((-1:ℝ)/2)*e*p+((3:ℝ)/2)*p+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) ((3:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e17 : (eq4BernW p) ((((-1:ℝ)/2)*e+((3:ℝ)/2)))=(((-1:ℝ)/2)*e+((3:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d14])] <;> ring
  have d15 : 0≤(((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e18 : (eq4D) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d15])] <;> ring
  have d16 : 0≤(((1:ℝ)/6)*e*p*q+((-5:ℝ)/6)*e*q+((-1:ℝ)/3)*p*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (0:ℝ) (2:ℝ) ((-1:ℝ)/3) (0:ℝ) (0:ℝ) ((-5:ℝ)/6) ((1:ℝ)/6) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e19 : (eq4BernW q) ((((1:ℝ)/6)*e*p+((-5:ℝ)/6)*e+((-1:ℝ)/3)*p+(2:ℝ)))=(((1:ℝ)/6)*e*p+((-5:ℝ)/6)*e+((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d16])] <;> ring
  have d17 : 0≤(((1:ℝ)/2)*e*p+((1:ℝ)/2)*e*q+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) ((1:ℝ)/2) ((1:ℝ)/2) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e20 : (eq4BernW e) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((1:ℝ)/2)*e*p+((1:ℝ)/2)*e*q+(-2:ℝ)*e+((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d17])] <;> ring
  have d18 : 0≤(((-1:ℝ)/2)*e*p+((-1:ℝ)/2)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (2:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e21 : (eq4BernW p) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d18])] <;> ring
  have d19 : 0≤(((1:ℝ)/2)*e*q+((1:ℝ)/2)*p*q+(-2:ℝ)*q+(1:ℝ)) := by have h := hv; unfold eq4FV at h; nlinarith only [h]
  have e22 : (eq4BernW q) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)))=(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*e+((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d19])] <;> ring
  have d20 : 0≤(((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((5:ℝ)/3)) := by
    have H := eq4_patch_trilinear ((5:ℝ)/3) ((-1:ℝ)/3) (-1:ℝ) ((1:ℝ)/6) (-1:ℝ) ((1:ℝ)/6) ((1:ℝ)/3) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e23 : (eq4D) ((((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)))=(((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d20])] <;> ring
  have d21 : 0≤((1:ℝ)*e*p+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e24 : (eq4BernW e) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d21])] <;> ring
  have d22 : 0≤((1:ℝ)*e*q+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e25 : (eq4BernW e) (((-1:ℝ)*q+(2:ℝ)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d22])] <;> ring
  have d23 : 0≤((-1:ℝ)*e*p+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e26 : (eq4BernW p) (((-1:ℝ)*e+(2:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d23])] <;> ring
  have d24 : 0≤((-1:ℝ)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e27 : (eq4BernW p) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d24])] <;> ring
  have d25 : 0≤((-1:ℝ)*e*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e28 : (eq4BernW q) (((-1:ℝ)*e+(2:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d25])] <;> ring
  have d26 : 0≤((1:ℝ)*p*q+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e29 : (eq4BernW q) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d26])] <;> ring
  have e30 : (eq4D) (((-1:ℝ)*e+(2:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e31 : (eq4D) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e32 : (eq4D) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d3])] <;> ring
  have d27 : 0≤((-1:ℝ)*e*p*q+(1:ℝ)*e*p+(2:ℝ)*e*q+(-3:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_trilinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-3:ℝ) (1:ℝ) (2:ℝ) (-1:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e33 : (eq4BernW e) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((-1:ℝ)*e*p*q+(1:ℝ)*e*p+(2:ℝ)*e*q+(-3:ℝ)*e+(1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(4:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d27])] <;> ring
  have d28 : 0≤((1:ℝ)*e*p*q+(-2:ℝ)*e*p+(-1:ℝ)*p*q+(3:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (3:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e34 : (eq4BernW p) (((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d28])] <;> ring
  have d29 : 0≤((1:ℝ)*e*p*q+(-2:ℝ)*e*q+(-1:ℝ)*p*q+(3:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_trilinear (-1:ℝ) (0:ℝ) (3:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e35 : (eq4BernW q) (((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d29])] <;> ring
  have d30 : 0≤((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(2:ℝ)) := by
    have H := eq4_patch_trilinear (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e36 : (eq4D) (((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d30])] <;> ring
  have d31 : 0≤((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_trilinear (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e37 : (eq4D) (((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d31])] <;> ring
  have d32 : 0≤((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(2:ℝ)) := by
    have H := eq4_patch_trilinear (2:ℝ) (-1:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q he he' hp hp' hq hq' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e38 : (eq4D) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4D
    rw [max_eq_right (by linarith only [d32])] <;> ring
  have P01 : pairF (eq4BernW e) (eq4BernW p)=((-1:ℝ)*e+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW p) 0=1 := by simpa using e2
    rw [z]
    simpa using e1
  have P02 : pairF (eq4BernW e) (eq4BernW q)=((-1:ℝ)*e+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW q) 0=1 := by simpa using e4
    rw [z]
    simpa using e1
  have P03 : pairF (eq4BernW e) (eq4D)=((-1:ℝ)*e+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e1
  have P10 : pairF (eq4BernW p) (eq4BernW e)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW e) 0=1 := by simpa using e0
    rw [z]
    simpa using e3
  have P12 : pairF (eq4BernW p) (eq4BernW q)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW q) 0=1 := by simpa using e4
    rw [z]
    simpa using e3
  have P13 : pairF (eq4BernW p) (eq4D)=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e3
  have P20 : pairF (eq4BernW q) (eq4BernW e)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW e) 0=1 := by simpa using e0
    rw [z]
    simpa using e5
  have P21 : pairF (eq4BernW q) (eq4BernW p)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW p) 0=1 := by simpa using e2
    rw [z]
    simpa using e5
  have P23 : pairF (eq4BernW q) (eq4D)=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4D) (eq4BernW e)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4BernW e) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4D) (eq4BernW p)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4BernW p) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4D) (eq4BernW q)=((1:ℝ)) := by
    unfold pairF
    have z : (eq4BernW q) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4BernW e) (eq4BernW p)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4BernW e) (eq4BernW q)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P02,P20]; ring
  have M03 : avgF (eq4BernW e) (eq4D)=(((-1:ℝ)/2)*e+((3:ℝ)/2)) := by unfold avgF; rw [P03,P30]; ring
  have M10 : avgF (eq4BernW p) (eq4BernW e)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P10,P01]; ring
  have M12 : avgF (eq4BernW p) (eq4BernW q)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4BernW p) (eq4D)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4BernW q) (eq4BernW e)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P20,P02]; ring
  have M21 : avgF (eq4BernW q) (eq4BernW p)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P21,P12]; ring
  have M23 : avgF (eq4BernW q) (eq4D)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4D) (eq4BernW e)=(((-1:ℝ)/2)*e+((3:ℝ)/2)) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4D) (eq4BernW p)=(((-1:ℝ)/2)*p+((3:ℝ)/2)) := by unfold avgF; rw [P31,P13]; ring
  have M32 : avgF (eq4D) (eq4BernW q)=(((-1:ℝ)/2)*q+((3:ℝ)/2)) := by unfold avgF; rw [P32,P23]; ring
  have H0 : hF (eq4BernW p) (eq4BernW q) (eq4D)=(((1:ℝ)/3)*p*q+((-5:ℝ)/6)*p+((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4BernW e) (eq4BernW q) (eq4D)=(((1:ℝ)/3)*e*q+((-5:ℝ)/6)*e+((-5:ℝ)/6)*q+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4BernW e) (eq4BernW p) (eq4D)=(((1:ℝ)/6)*e*p+((-5:ℝ)/6)*e+((-1:ℝ)/3)*p+(2:ℝ)) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4BernW e) (eq4BernW p) (eq4BernW q)=(((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  have R012 : (eq4BernW e) (pairF (eq4BernW p) (eq4BernW q))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by rw [P12,e24]
  have R013 : (eq4BernW e) (pairF (eq4BernW p) (eq4D))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by rw [P13,e24]
  have R021 : (eq4BernW e) (pairF (eq4BernW q) (eq4BernW p))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by rw [P21,e25]
  have R023 : (eq4BernW e) (pairF (eq4BernW q) (eq4D))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by rw [P23,e25]
  have R031 : (eq4BernW e) (pairF (eq4D) (eq4BernW p))=((-1:ℝ)*e+(2:ℝ)) := by rw [P31,e1]
  have R032 : (eq4BernW e) (pairF (eq4D) (eq4BernW q))=((-1:ℝ)*e+(2:ℝ)) := by rw [P32,e1]
  have R102 : (eq4BernW p) (pairF (eq4BernW e) (eq4BernW q))=((-1:ℝ)*e+(2:ℝ)) := by rw [P02,e26]
  have R103 : (eq4BernW p) (pairF (eq4BernW e) (eq4D))=((-1:ℝ)*e+(2:ℝ)) := by rw [P03,e26]
  have R120 : (eq4BernW p) (pairF (eq4BernW q) (eq4BernW e))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e27]
  have R123 : (eq4BernW p) (pairF (eq4BernW q) (eq4D))=((-1:ℝ)*q+(2:ℝ)) := by rw [P23,e27]
  have R130 : (eq4BernW p) (pairF (eq4D) (eq4BernW e))=((-1:ℝ)*p+(2:ℝ)) := by rw [P30,e3]
  have R132 : (eq4BernW p) (pairF (eq4D) (eq4BernW q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P32,e3]
  have R201 : (eq4BernW q) (pairF (eq4BernW e) (eq4BernW p))=((-1:ℝ)*e+(2:ℝ)) := by rw [P01,e28]
  have R203 : (eq4BernW q) (pairF (eq4BernW e) (eq4D))=((-1:ℝ)*e+(2:ℝ)) := by rw [P03,e28]
  have R210 : (eq4BernW q) (pairF (eq4BernW p) (eq4BernW e))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P10,e29]
  have R213 : (eq4BernW q) (pairF (eq4BernW p) (eq4D))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P13,e29]
  have R230 : (eq4BernW q) (pairF (eq4D) (eq4BernW e))=((-1:ℝ)*q+(2:ℝ)) := by rw [P30,e5]
  have R231 : (eq4BernW q) (pairF (eq4D) (eq4BernW p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P31,e5]
  have R301 : (eq4D) (pairF (eq4BernW e) (eq4BernW p))=((-1:ℝ)*e+(2:ℝ)) := by rw [P01,e30]
  have R302 : (eq4D) (pairF (eq4BernW e) (eq4BernW q))=((-1:ℝ)*e+(2:ℝ)) := by rw [P02,e30]
  have R310 : (eq4D) (pairF (eq4BernW p) (eq4BernW e))=((-1:ℝ)*p+(2:ℝ)) := by rw [P10,e31]
  have R312 : (eq4D) (pairF (eq4BernW p) (eq4BernW q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P12,e31]
  have R320 : (eq4D) (pairF (eq4BernW q) (eq4BernW e))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e32]
  have R321 : (eq4D) (pairF (eq4BernW q) (eq4BernW p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P21,e32]
  constructor
  · unfold eq4FullH h4F
    rw [H0,H1,H2,H3,e11,e15,e19,e23]
    ring
  · unfold eq4FullR r4F
    rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
    rw [e25,e24,e33,e34,e26,e27,e35,e28,e29,e36,e37,e30,e32,e38]
    ring


#print axioms eq4_full_chamber_nn
end
end OrderValue
