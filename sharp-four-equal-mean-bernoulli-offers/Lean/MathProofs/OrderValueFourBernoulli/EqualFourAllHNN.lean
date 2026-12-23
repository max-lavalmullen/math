import MathProofs.OrderValueFourBernoulli.EqualFourAllPrelude
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem eq4_all_chamber_nn_H (e p q z : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hz : 0≤z) (hz' : z≤1/32)
    (hu : eq4UZ z p q≤0) (hv : eq4FV e p q≤0) :
    eq4AllH e p q z=(((-1:ℝ)/12)*e*p*q+((1:ℝ)/24)*e*p*z+((7:ℝ)/24)*e*p+((1:ℝ)/24)*e*q*z+((3:ℝ)/8)*e*q+((-1:ℝ)/6)*e*z+((-5:ℝ)/4)*e+((1:ℝ)/8)*p*q+((-1:ℝ)/24)*p*z+((-3:ℝ)/8)*p+((-1:ℝ)/12)*q*z+((-2:ℝ)/3)*q+((1:ℝ)/4)*z+((31:ℝ)/12)) := by
  have d0 : 0≤((1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e0 : (eq4BernW e) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d1 : 0≤((-1:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e1 : (eq4BernW e) (((1:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d1])] <;> ring
  have e2 : (eq4BernW p) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d2 : 0≤((-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e3 : (eq4BernW p) (((1:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d2])] <;> ring
  have e4 : (eq4BernW q) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d3 : 0≤((-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e5 : (eq4BernW q) (((1:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d3])] <;> ring
  have e6 : (eq4BernW (1-z)) ((0))=((1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d0])] <;> ring
  have d4 : 0≤((1:ℝ)*z) := by linarith only [hz]
  have e7 : (eq4BernW (1-z)) (((1:ℝ)))=((1:ℝ)*z+(1:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d4])] <;> ring
  have d5 : 0≤(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p*z+((-3:ℝ)/2)*p+(1:ℝ)) := by have h := hu; unfold eq4UZ at h; nlinarith only [h]
  have e8 : (eq4BernW p) ((((-1:ℝ)/2)*q+((1:ℝ)/2)*z+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p*z+((-3:ℝ)/2)*p+((-1:ℝ)/2)*q+((1:ℝ)/2)*z+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d5])] <;> ring
  have d6 : 0≤(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*q*z+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e9 : (eq4BernW q) ((((-1:ℝ)/2)*p+((1:ℝ)/2)*z+((3:ℝ)/2)))=(((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+((-1:ℝ)/2)*q*z+((-3:ℝ)/2)*q+((1:ℝ)/2)*z+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d6])] <;> ring
  have d7 : 0≤(((1:ℝ)/2)*p*z+((-1:ℝ)/2)*p+((1:ℝ)/2)*q*z+((-1:ℝ)/2)*q+(-2:ℝ)*z+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) ((-1:ℝ)/2) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) ((1:ℝ)/2) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e10 : (eq4BernW (1-z)) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d7])] <;> ring
  have d8 : 0≤(((-1:ℝ)/3)*e*p*q+((1:ℝ)/6)*e*p*z+((5:ℝ)/6)*e*p+((1:ℝ)/6)*e*q*z+((5:ℝ)/6)*e*q+((-1:ℝ)/3)*e*z+((-7:ℝ)/3)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-7:ℝ)/3) ((5:ℝ)/6) ((5:ℝ)/6) ((-1:ℝ)/3) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/3) ((1:ℝ)/6) ((1:ℝ)/6) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e11 : (eq4BernW e) ((((1:ℝ)/3)*p*q+((-1:ℝ)/6)*p*z+((-5:ℝ)/6)*p+((-1:ℝ)/6)*q*z+((-5:ℝ)/6)*q+((1:ℝ)/3)*z+((7:ℝ)/3)))=(((-1:ℝ)/3)*e*p*q+((1:ℝ)/6)*e*p*z+((5:ℝ)/6)*e*p+((1:ℝ)/6)*e*q*z+((5:ℝ)/6)*e*q+((-1:ℝ)/3)*e*z+((-7:ℝ)/3)*e+((1:ℝ)/3)*p*q+((-1:ℝ)/6)*p*z+((-5:ℝ)/6)*p+((-1:ℝ)/6)*q*z+((-5:ℝ)/6)*q+((1:ℝ)/3)*z+((10:ℝ)/3)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d8])] <;> ring
  have d9 : 0≤(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*e*z+((-3:ℝ)/2)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e12 : (eq4BernW e) ((((-1:ℝ)/2)*q+((1:ℝ)/2)*z+((3:ℝ)/2)))=(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*e*z+((-3:ℝ)/2)*e+((-1:ℝ)/2)*q+((1:ℝ)/2)*z+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d9])] <;> ring
  have d10 : 0≤(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*q*z+((-3:ℝ)/2)*q+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) ((-3:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e13 : (eq4BernW q) ((((-1:ℝ)/2)*e+((1:ℝ)/2)*z+((3:ℝ)/2)))=(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*e+((-1:ℝ)/2)*q*z+((-3:ℝ)/2)*q+((1:ℝ)/2)*z+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d10])] <;> ring
  have d11 : 0≤(((1:ℝ)/2)*e*z+((-1:ℝ)/2)*e+((1:ℝ)/2)*q*z+((-1:ℝ)/2)*q+(-2:ℝ)*z+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) ((1:ℝ)/2) (0:ℝ) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e14 : (eq4BernW (1-z)) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d11])] <;> ring
  have d12 : 0≤(((1:ℝ)/3)*e*p*q+((-1:ℝ)/6)*e*p*z+((-5:ℝ)/6)*e*p+((-1:ℝ)/6)*p*q*z+((-5:ℝ)/6)*p*q+((1:ℝ)/3)*p*z+((7:ℝ)/3)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) ((7:ℝ)/3) (0:ℝ) ((-5:ℝ)/6) (0:ℝ) ((-5:ℝ)/6) (0:ℝ) ((1:ℝ)/3) (0:ℝ) ((1:ℝ)/3) (0:ℝ) ((-1:ℝ)/6) (0:ℝ) ((-1:ℝ)/6) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e15 : (eq4BernW p) ((((1:ℝ)/3)*e*q+((-1:ℝ)/6)*e*z+((-5:ℝ)/6)*e+((-1:ℝ)/6)*q*z+((-5:ℝ)/6)*q+((1:ℝ)/3)*z+((7:ℝ)/3)))=(((1:ℝ)/3)*e*q+((-1:ℝ)/6)*e*z+((-5:ℝ)/6)*e+((-1:ℝ)/6)*q*z+((-5:ℝ)/6)*q+((1:ℝ)/3)*z+((7:ℝ)/3)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d12])] <;> ring
  have d13 : 0≤(((1:ℝ)/2)*e*p+((-1:ℝ)/2)*e*z+((-3:ℝ)/2)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-3:ℝ)/2) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e16 : (eq4BernW e) ((((-1:ℝ)/2)*p+((1:ℝ)/2)*z+((3:ℝ)/2)))=(((1:ℝ)/2)*e*p+((-1:ℝ)/2)*e*z+((-3:ℝ)/2)*e+((-1:ℝ)/2)*p+((1:ℝ)/2)*z+((5:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d13])] <;> ring
  have d14 : 0≤(((-1:ℝ)/2)*e*p+((1:ℝ)/2)*p*z+((3:ℝ)/2)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) ((3:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e17 : (eq4BernW p) ((((-1:ℝ)/2)*e+((1:ℝ)/2)*z+((3:ℝ)/2)))=(((-1:ℝ)/2)*e+((1:ℝ)/2)*z+((3:ℝ)/2)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d14])] <;> ring
  have d15 : 0≤(((1:ℝ)/2)*e*z+((-1:ℝ)/2)*e+((1:ℝ)/2)*p*z+((-1:ℝ)/2)*p+(-2:ℝ)*z+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) ((1:ℝ)/2) (0:ℝ) (0:ℝ) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e18 : (eq4BernW (1-z)) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)))=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d15])] <;> ring
  have d16 : 0≤(((1:ℝ)/6)*e*p*q+((-1:ℝ)/6)*e*q*z+((-5:ℝ)/6)*e*q+((-1:ℝ)/3)*p*q+((1:ℝ)/3)*q*z+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (0:ℝ) (2:ℝ) ((-1:ℝ)/3) (0:ℝ) (0:ℝ) ((-5:ℝ)/6) ((1:ℝ)/6) (0:ℝ) (0:ℝ) ((1:ℝ)/3) (0:ℝ) (0:ℝ) (0:ℝ) ((-1:ℝ)/6) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e19 : (eq4BernW q) ((((1:ℝ)/6)*e*p+((-1:ℝ)/6)*e*z+((-5:ℝ)/6)*e+((-1:ℝ)/3)*p+((1:ℝ)/3)*z+(2:ℝ)))=(((1:ℝ)/6)*e*p+((-1:ℝ)/6)*e*z+((-5:ℝ)/6)*e+((-1:ℝ)/3)*p+((1:ℝ)/3)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d16])] <;> ring
  have d17 : 0≤(((1:ℝ)/2)*e*p+((1:ℝ)/2)*e*q+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) ((1:ℝ)/2) ((1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e20 : (eq4BernW e) ((((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)))=(((1:ℝ)/2)*e*p+((1:ℝ)/2)*e*q+(-2:ℝ)*e+((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d17])] <;> ring
  have d18 : 0≤(((-1:ℝ)/2)*e*p+((-1:ℝ)/2)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (2:ℝ) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) ((-1:ℝ)/2) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e21 : (eq4BernW p) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)))=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d18])] <;> ring
  have d19 : 0≤(((1:ℝ)/2)*e*q+((1:ℝ)/2)*p*q+(-2:ℝ)*q+(1:ℝ)) := by have h := hv; unfold eq4FV at h; nlinarith only [h]
  have e22 : (eq4BernW q) ((((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)))=(((1:ℝ)/2)*e*q+((-1:ℝ)/2)*e+((1:ℝ)/2)*p*q+((-1:ℝ)/2)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d19])] <;> ring
  have d20 : 0≤(((-1:ℝ)/6)*e*p*z+((1:ℝ)/6)*e*p+((-1:ℝ)/3)*e*q*z+((1:ℝ)/3)*e*q+(1:ℝ)*e*z+(-1:ℝ)*e+((-1:ℝ)/6)*p*q*z+((1:ℝ)/6)*p*q+((1:ℝ)/3)*p*z+((-1:ℝ)/3)*p+(1:ℝ)*q*z+(-1:ℝ)*q+((-8:ℝ)/3)*z+((5:ℝ)/3)) := by
    have H := eq4_patch_quadlinear ((5:ℝ)/3) ((-1:ℝ)/3) (-1:ℝ) ((1:ℝ)/6) (-1:ℝ) ((1:ℝ)/6) ((1:ℝ)/3) (0:ℝ) ((-8:ℝ)/3) ((1:ℝ)/3) (1:ℝ) ((-1:ℝ)/6) (1:ℝ) ((-1:ℝ)/6) ((-1:ℝ)/3) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e23 : (eq4BernW (1-z)) ((((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)))=(((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d20])] <;> ring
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
  have P03 : pairF (eq4BernW e) (eq4BernW (1-z))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW (1-z)) 0=1 := by simpa using e6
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
  have P13 : pairF (eq4BernW p) (eq4BernW (1-z))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW (1-z)) 0=1 := by simpa using e6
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
  have P23 : pairF (eq4BernW q) (eq4BernW (1-z))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold pairF
    have z : (eq4BernW (1-z)) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4BernW (1-z)) (eq4BernW e)=((1:ℝ)*z+(1:ℝ)) := by
    unfold pairF
    have z : (eq4BernW e) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4BernW (1-z)) (eq4BernW p)=((1:ℝ)*z+(1:ℝ)) := by
    unfold pairF
    have z : (eq4BernW p) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4BernW (1-z)) (eq4BernW q)=((1:ℝ)*z+(1:ℝ)) := by
    unfold pairF
    have z : (eq4BernW q) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4BernW e) (eq4BernW p)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*p+(2:ℝ)) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4BernW e) (eq4BernW q)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P02,P20]; ring
  have M12 : avgF (eq4BernW p) (eq4BernW q)=(((-1:ℝ)/2)*p+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4BernW p) (eq4BernW (1-z))=(((-1:ℝ)/2)*p+((1:ℝ)/2)*z+((3:ℝ)/2)) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4BernW q) (eq4BernW e)=(((-1:ℝ)/2)*e+((-1:ℝ)/2)*q+(2:ℝ)) := by unfold avgF; rw [P20,P02]; ring
  have M23 : avgF (eq4BernW q) (eq4BernW (1-z))=(((-1:ℝ)/2)*q+((1:ℝ)/2)*z+((3:ℝ)/2)) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4BernW (1-z)) (eq4BernW e)=(((-1:ℝ)/2)*e+((1:ℝ)/2)*z+((3:ℝ)/2)) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4BernW (1-z)) (eq4BernW p)=(((-1:ℝ)/2)*p+((1:ℝ)/2)*z+((3:ℝ)/2)) := by unfold avgF; rw [P31,P13]; ring
  have H0 : hF (eq4BernW p) (eq4BernW q) (eq4BernW (1-z))=(((1:ℝ)/3)*p*q+((-1:ℝ)/6)*p*z+((-5:ℝ)/6)*p+((-1:ℝ)/6)*q*z+((-5:ℝ)/6)*q+((1:ℝ)/3)*z+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4BernW e) (eq4BernW q) (eq4BernW (1-z))=(((1:ℝ)/3)*e*q+((-1:ℝ)/6)*e*z+((-5:ℝ)/6)*e+((-1:ℝ)/6)*q*z+((-5:ℝ)/6)*q+((1:ℝ)/3)*z+((7:ℝ)/3)) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4BernW e) (eq4BernW p) (eq4BernW (1-z))=(((1:ℝ)/6)*e*p+((-1:ℝ)/6)*e*z+((-5:ℝ)/6)*e+((-1:ℝ)/3)*p+((1:ℝ)/3)*z+(2:ℝ)) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4BernW e) (eq4BernW p) (eq4BernW q)=(((1:ℝ)/6)*e*p+((1:ℝ)/3)*e*q+(-1:ℝ)*e+((1:ℝ)/6)*p*q+((-1:ℝ)/3)*p+(-1:ℝ)*q+((8:ℝ)/3)) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  unfold eq4AllH h4F
  rw [H0,H1,H2,H3,e11,e15,e19,e23]
  ring

#print axioms eq4_all_chamber_nn_H
end
end OrderValue
