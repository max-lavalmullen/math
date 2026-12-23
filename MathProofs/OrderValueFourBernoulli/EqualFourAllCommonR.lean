import MathProofs.OrderValueFourBernoulli.EqualFourAllPrelude
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem eq4_all_common_R (e p q z : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hz : 0≤z) (hz' : z≤1/32)
    : eq4AllR e p q z=(((-1:ℝ)/24)*e*p*q+((1:ℝ)/24)*e*p*z+((5:ℝ)/24)*e*p+((1:ℝ)/24)*e*q*z+((7:ℝ)/24)*e*q+((-1:ℝ)/6)*e*z+((-29:ℝ)/24)*e+((1:ℝ)/24)*p*q*z+((1:ℝ)/6)*p*q+((-1:ℝ)/12)*p*z+((-1:ℝ)/3)*p+((-1:ℝ)/8)*q*z+((-2:ℝ)/3)*q+((1:ℝ)/4)*z+((31:ℝ)/12)) := by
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
  have d21 : 0≤((1:ℝ)*e*p+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e24 : (eq4BernW e) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d21])] <;> ring
  have d22 : 0≤((1:ℝ)*e*q+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e25 : (eq4BernW e) (((-1:ℝ)*q+(2:ℝ)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d22])] <;> ring
  have d23 : 0≤((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e26 : (eq4BernW e) (((1:ℝ)*z+(1:ℝ)))=((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d23])] <;> ring
  have d24 : 0≤((-1:ℝ)*e*p+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e27 : (eq4BernW p) (((-1:ℝ)*e+(2:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d24])] <;> ring
  have d25 : 0≤((-1:ℝ)*p*q+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e28 : (eq4BernW p) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d25])] <;> ring
  have d26 : 0≤((-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e29 : (eq4BernW p) (((1:ℝ)*z+(1:ℝ)))=((-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d26])] <;> ring
  have d27 : 0≤((-1:ℝ)*e*q+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e30 : (eq4BernW q) (((-1:ℝ)*e+(2:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d27])] <;> ring
  have d28 : 0≤((1:ℝ)*p*q+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e31 : (eq4BernW q) (((-1:ℝ)*p+(2:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d28])] <;> ring
  have d29 : 0≤((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e32 : (eq4BernW q) (((1:ℝ)*z+(1:ℝ)))=((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d29])] <;> ring
  have d30 : 0≤((1:ℝ)*e*z+(-1:ℝ)*e+(-2:ℝ)*z+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e33 : (eq4BernW (1-z)) (((-1:ℝ)*e+(2:ℝ)))=((-1:ℝ)*e+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d30])] <;> ring
  have d31 : 0≤((1:ℝ)*p*z+(-1:ℝ)*p+(-2:ℝ)*z+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e34 : (eq4BernW (1-z)) (((-1:ℝ)*p+(2:ℝ)))=((-1:ℝ)*p+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d31])] <;> ring
  have d32 : 0≤((1:ℝ)*q*z+(-1:ℝ)*q+(-2:ℝ)*z+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e35 : (eq4BernW (1-z)) (((-1:ℝ)*q+(2:ℝ)))=((-1:ℝ)*q+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d32])] <;> ring
  have d33 : 0≤((1:ℝ)*e*p*z+(1:ℝ)*e*p+(-1:ℝ)*e*z+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e36 : (eq4BernW e) (((-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)*z+(2:ℝ)))=((1:ℝ)*e*p*z+(1:ℝ)*e*p+(-1:ℝ)*e*z+(-2:ℝ)*e+(-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)*z+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d33])] <;> ring
  have d34 : 0≤((-1:ℝ)*e*p*q+(1:ℝ)*e*p+(2:ℝ)*e*q+(-3:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-3:ℝ) (1:ℝ) (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e37 : (eq4BernW e) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((-1:ℝ)*e*p*q+(1:ℝ)*e*p+(2:ℝ)*e*q+(-3:ℝ)*e+(1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(4:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d34])] <;> ring
  have d35 : 0≤((1:ℝ)*e*q*z+(1:ℝ)*e*q+(-1:ℝ)*e*z+(-2:ℝ)*e+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e38 : (eq4BernW e) (((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(2:ℝ)))=((1:ℝ)*e*q*z+(1:ℝ)*e*q+(-1:ℝ)*e*z+(-2:ℝ)*e+(-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d35])] <;> ring
  have d36 : 0≤((1:ℝ)*e*p*q+(-2:ℝ)*e*p+(-1:ℝ)*p*q+(3:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (3:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e39 : (eq4BernW p) (((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d36])] <;> ring
  have d37 : 0≤((-1:ℝ)*e*p*z+(-1:ℝ)*e*p+(1:ℝ)*p*z+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e40 : (eq4BernW p) (((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)))=((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d37])] <;> ring
  have d38 : 0≤((-1:ℝ)*p*q*z+(-1:ℝ)*p*q+(1:ℝ)*p*z+(2:ℝ)*p+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e41 : (eq4BernW p) (((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(2:ℝ)))=((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d38])] <;> ring
  have d39 : 0≤((1:ℝ)*e*p*q+(-2:ℝ)*e*q+(-1:ℝ)*p*q+(3:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (0:ℝ) (3:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e42 : (eq4BernW q) (((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d39])] <;> ring
  have d40 : 0≤((-1:ℝ)*e*q*z+(-1:ℝ)*e*q+(1:ℝ)*q*z+(2:ℝ)*q+(-1:ℝ)) := by
    have H := eq4_patch_quadlinear (-1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e43 : (eq4BernW q) (((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)))=((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d40])] <;> ring
  have d41 : 0≤((1:ℝ)*p*q*z+(1:ℝ)*p*q+(-1:ℝ)*q*z+(-2:ℝ)*q+(1:ℝ)) := by
    have H := eq4_patch_quadlinear (1:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-1:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e44 : (eq4BernW q) (((-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)*z+(2:ℝ)))=((1:ℝ)*p*q*z+(1:ℝ)*p*q+(-1:ℝ)*p*z+(-1:ℝ)*p+(-1:ℝ)*q*z+(-2:ℝ)*q+(1:ℝ)*z+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_right (by linarith only [d41])] <;> ring
  have d42 : 0≤((-1:ℝ)*e*p*z+(1:ℝ)*e*p+(2:ℝ)*e*z+(-2:ℝ)*e+(1:ℝ)*p*z+(-1:ℝ)*p+(-3:ℝ)*z+(2:ℝ)) := by
    have H := eq4_patch_quadlinear (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (-3:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e45 : (eq4BernW (1-z)) (((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d42])] <;> ring
  have d43 : 0≤((-1:ℝ)*e*q*z+(1:ℝ)*e*q+(2:ℝ)*e*z+(-2:ℝ)*e+(1:ℝ)*q*z+(-1:ℝ)*q+(-3:ℝ)*z+(2:ℝ)) := by
    have H := eq4_patch_quadlinear (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) (-2:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (-3:ℝ) (0:ℝ) (1:ℝ) (0:ℝ) (2:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e46 : (eq4BernW (1-z)) (((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d43])] <;> ring
  have d44 : 0≤((-1:ℝ)*p*q*z+(1:ℝ)*p*q+(1:ℝ)*p*z+(-1:ℝ)*p+(2:ℝ)*q*z+(-2:ℝ)*q+(-3:ℝ)*z+(2:ℝ)) := by
    have H := eq4_patch_quadlinear (2:ℝ) (-1:ℝ) (-2:ℝ) (1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (-3:ℝ) (1:ℝ) (2:ℝ) (-1:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) (0:ℝ) e p q z he he' hp hp' hq hq' hz hz' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [H]
  have e47 : (eq4BernW (1-z)) (((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by
    unfold eq4BernW
    rw [max_eq_left (by linarith only [d44])] <;> ring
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
  have R012 : (eq4BernW e) (pairF (eq4BernW p) (eq4BernW q))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by rw [P12,e24]
  have R013 : (eq4BernW e) (pairF (eq4BernW p) (eq4BernW (1-z)))=((1:ℝ)*e*p+(-2:ℝ)*e+(-1:ℝ)*p+(3:ℝ)) := by rw [P13,e24]
  have R021 : (eq4BernW e) (pairF (eq4BernW q) (eq4BernW p))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by rw [P21,e25]
  have R023 : (eq4BernW e) (pairF (eq4BernW q) (eq4BernW (1-z)))=((1:ℝ)*e*q+(-2:ℝ)*e+(-1:ℝ)*q+(3:ℝ)) := by rw [P23,e25]
  have R031 : (eq4BernW e) (pairF (eq4BernW (1-z)) (eq4BernW p))=((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)) := by rw [P31,e26]
  have R032 : (eq4BernW e) (pairF (eq4BernW (1-z)) (eq4BernW q))=((-1:ℝ)*e*z+(-1:ℝ)*e+(1:ℝ)*z+(2:ℝ)) := by rw [P32,e26]
  have R102 : (eq4BernW p) (pairF (eq4BernW e) (eq4BernW q))=((-1:ℝ)*e+(2:ℝ)) := by rw [P02,e27]
  have R103 : (eq4BernW p) (pairF (eq4BernW e) (eq4BernW (1-z)))=((-1:ℝ)*e+(2:ℝ)) := by rw [P03,e27]
  have R120 : (eq4BernW p) (pairF (eq4BernW q) (eq4BernW e))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e28]
  have R123 : (eq4BernW p) (pairF (eq4BernW q) (eq4BernW (1-z)))=((-1:ℝ)*q+(2:ℝ)) := by rw [P23,e28]
  have R130 : (eq4BernW p) (pairF (eq4BernW (1-z)) (eq4BernW e))=((-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)*z+(2:ℝ)) := by rw [P30,e29]
  have R132 : (eq4BernW p) (pairF (eq4BernW (1-z)) (eq4BernW q))=((-1:ℝ)*p*z+(-1:ℝ)*p+(1:ℝ)*z+(2:ℝ)) := by rw [P32,e29]
  have R201 : (eq4BernW q) (pairF (eq4BernW e) (eq4BernW p))=((-1:ℝ)*e+(2:ℝ)) := by rw [P01,e30]
  have R203 : (eq4BernW q) (pairF (eq4BernW e) (eq4BernW (1-z)))=((-1:ℝ)*e+(2:ℝ)) := by rw [P03,e30]
  have R210 : (eq4BernW q) (pairF (eq4BernW p) (eq4BernW e))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P10,e31]
  have R213 : (eq4BernW q) (pairF (eq4BernW p) (eq4BernW (1-z)))=((1:ℝ)*p*q+(-1:ℝ)*p+(-2:ℝ)*q+(3:ℝ)) := by rw [P13,e31]
  have R230 : (eq4BernW q) (pairF (eq4BernW (1-z)) (eq4BernW e))=((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(2:ℝ)) := by rw [P30,e32]
  have R231 : (eq4BernW q) (pairF (eq4BernW (1-z)) (eq4BernW p))=((-1:ℝ)*q*z+(-1:ℝ)*q+(1:ℝ)*z+(2:ℝ)) := by rw [P31,e32]
  have R301 : (eq4BernW (1-z)) (pairF (eq4BernW e) (eq4BernW p))=((-1:ℝ)*e+(2:ℝ)) := by rw [P01,e33]
  have R302 : (eq4BernW (1-z)) (pairF (eq4BernW e) (eq4BernW q))=((-1:ℝ)*e+(2:ℝ)) := by rw [P02,e33]
  have R310 : (eq4BernW (1-z)) (pairF (eq4BernW p) (eq4BernW e))=((-1:ℝ)*p+(2:ℝ)) := by rw [P10,e34]
  have R312 : (eq4BernW (1-z)) (pairF (eq4BernW p) (eq4BernW q))=((-1:ℝ)*p+(2:ℝ)) := by rw [P12,e34]
  have R320 : (eq4BernW (1-z)) (pairF (eq4BernW q) (eq4BernW e))=((-1:ℝ)*q+(2:ℝ)) := by rw [P20,e35]
  have R321 : (eq4BernW (1-z)) (pairF (eq4BernW q) (eq4BernW p))=((-1:ℝ)*q+(2:ℝ)) := by rw [P21,e35]
  unfold eq4AllR r4F
  rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
  rw [e25,e36,e37,e38,e24,e39,e40,e27,e41,e28,e42,e43,e30,e44,e31,e45,e46,e33,e35,e47]
  ring

#print axioms eq4_all_common_R
end
end OrderValue
