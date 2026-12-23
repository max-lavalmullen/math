import MathProofs.OrderValueFourBernoulli.EqualFourAllHPP
import MathProofs.OrderValueFourBernoulli.EqualFourAllHPN
import MathProofs.OrderValueFourBernoulli.EqualFourAllHNP
import MathProofs.OrderValueFourBernoulli.EqualFourAllHNN
import MathProofs.OrderValueFourBernoulli.EqualFourAllCommonR
import MathProofs.OrderValueFourBernoulli.EqualFourFullLocalBound
import MathProofs.OrderValueFourBernoulli.EqualFourAllBernSlope
namespace OrderValue
noncomputable section

def eq4AllLocalH (e p q z : ℝ) : ℝ :=
 (p*q-6*p-12*q+58-e*(p*q-4*p-8*q+28)+z*(e*q-4*e-2*q+6)+
  (1-e)*max (-eq4UZ z p q) 0+max (-eq4FV e p q) 0)/24
def eq4AllLocalR (e p q z : ℝ) : ℝ :=
 (4*p*q-8*p-16*q+62-e*(p*q-5*p-7*q+29)+z*(e*p+e*q-4*e+p*q-2*p-3*q+6))/24

theorem eq4_all_local_formulas (e p q z : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hz : 0≤z) (hz' : z≤1/32) :
    eq4AllH e p q z=eq4AllLocalH e p q z ∧ eq4AllR e p q z=eq4AllLocalR e p q z := by
  rcases le_total 0 (eq4UZ z p q) with hu|hu <;>
  rcases le_total 0 (eq4FV e p q) with hv|hv
  · have H := eq4_all_chamber_pp_H e p q z he he' hp hp' hq hq' hz hz' hu hv
    have R := eq4_all_common_R e p q z he he' hp hp' hq hq' hz hz'
    rw [H,R]
    unfold eq4AllLocalH eq4AllLocalR
    rw [max_eq_right (neg_nonpos.2 hu),max_eq_right (neg_nonpos.2 hv)]
    constructor <;> ring
  · have H := eq4_all_chamber_pn_H e p q z he he' hp hp' hq hq' hz hz' hu hv
    have R := eq4_all_common_R e p q z he he' hp hp' hq hq' hz hz'
    rw [H,R]
    unfold eq4AllLocalH eq4AllLocalR
    rw [max_eq_right (neg_nonpos.2 hu),max_eq_left (neg_nonneg.2 hv)]
    unfold eq4FV
    constructor <;> ring
  · have H := eq4_all_chamber_np_H e p q z he he' hp hp' hq hq' hz hz' hu hv
    have R := eq4_all_common_R e p q z he he' hp hp' hq hq' hz hz'
    rw [H,R]
    unfold eq4AllLocalH eq4AllLocalR
    rw [max_eq_left (neg_nonneg.2 hu),max_eq_right (neg_nonpos.2 hv)]
    unfold eq4UZ
    constructor <;> ring
  · have H := eq4_all_chamber_nn_H e p q z he he' hp hp' hq hq' hz hz' hu hv
    have R := eq4_all_common_R e p q z he he' hp hp' hq hq' hz hz'
    rw [H,R]
    unfold eq4AllLocalH eq4AllLocalR
    rw [max_eq_left (neg_nonneg.2 hu),max_eq_left (neg_nonneg.2 hv)]
    unfold eq4UZ eq4FV
    constructor <;> ring

theorem eq4_all_patch_bound (e p q z : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64)
    (hz : 0≤z) (hz' : z≤1/32) :
    eq4Rho (Real.sqrt 3)*eq4AllR e p q z+e/240+z/24≤eq4AllH e p q z := by
  let c:=eq4Rho (Real.sqrt 3)
  have old := eq4_full_patch_bound e p q he he' hp hp' hq hq'
  have ⟨H0,R0⟩ := equal_four_full_patch_formulas e p q he he' hp hp' hq hq'
  rw [H0,R0] at old
  have slope := eq4_all_bern_z_slope e p q he he' hp hp' hq hq'
  have hzP := mul_nonneg (show 0≤p by linarith only [hp]) hz
  have hinge : max (-eq4U p q) 0≤max (-eq4UZ z p q) 0+p*z := by
    apply max_le
    · have h := le_max_left (-eq4UZ z p q) 0
      unfold eq4UZ at h ⊢
      unfold eq4U
      linarith only [h]
    · linarith only [le_max_right (-eq4UZ z p q) 0,hzP]
  have hinge' := mul_le_mul_of_nonneg_left hinge (show 0≤1-e by linarith only [he'])
  have Z := mul_le_mul_of_nonneg_left slope hz
  have E : 24*(eq4AllLocalH e p q z-c*eq4AllLocalR e p q z)=
    24*(eq4FullLocalH e p q-c*eq4FullLocalR e p q)+
    z*(e*q-4*e-2*q+6-c*(e*p+e*q-4*e+p*q-2*p-3*q+6))+
    (1-e)*(max (-eq4UZ z p q) 0-max (-eq4U p q) 0) := by
    unfold eq4AllLocalH eq4AllLocalR eq4FullLocalH eq4FullLocalR
    ring
  have ⟨H,R⟩ := eq4_all_local_formulas e p q z he he' hp hp' hq hq' hz hz'
  rw [H,R]
  change c*eq4AllLocalR e p q z+e/240+z/24≤eq4AllLocalH e p q z
  change _≤z*(e*q-4*e-2*q+6-c*(e*p+e*q-4*e+p*q-2*p-3*q+6)-(1-e)*p) at Z
  linarith only [old,hinge',Z,E]

#print axioms eq4_all_local_formulas
#print axioms eq4_all_patch_bound
end
end OrderValue
