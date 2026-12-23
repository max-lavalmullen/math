import MathProofs.OrderValueSharpGlobal.Core.ReparamPacket
import MathProofs.OrderValueSharpGlobal.Core.CenteredFormula

namespace SharpIntervals
open OrderValue
noncomputable section

theorem reparam_dp_eq (b ka kx kp : ℝ) (hb : 0<1-b) :
    (1-b)*(min (min (b*ka*(1-kx)/(1-b)) 1) (ka*kx)*kp) =
      min (min (b*ka*(1-kx)) (1-b)) (ka*kx*(1-b))*kp := by
  rw [←mul_assoc,mul_min_of_nonneg _ _ hb.le,mul_min_of_nonneg _ _ hb.le,mul_one]
  rw [mul_comm (1-b) (ka*kx)]
  congr 2
  field_simp

theorem reparam_s_eq (b ka kx kp : ℝ) (hb : 0<1-b) :
    min (min (b*ka*(1-kx)/(1-b)) 1) (ka*kx)*kp =
      (min (min (b*ka*(1-kx)) (1-b)) (ka*kx*(1-b))*kp)/(1-b) := by
  apply (eq_div_iff hb.ne').mpr
  rw [mul_comm]
  exact reparam_dp_eq b ka kx kp hb

theorem reparamDualReal_eq_center (b ka kx ky kz kp k : ℝ) (hb : 0<1-b) :
    reparamDualReal b ka kx ky kz kp k = centerDualReal b ka kx ky kz kp k := by
  dsimp only [reparamDualReal,centerDualReal]
  simp only [div_one]
  rw [reparam_dp_eq b ka kx kp hb,reparam_s_eq b ka kx kp hb]
  let a := b*ka
  let dp := min (min (a*(1-kx)) (1-b)) (ka*kx*(1-b))*kp
  have E1 : b*(1-ka)=b-a := by dsimp [a]; ring
  have E2 : a*(kz-kx)-dp=a*kz-(a*kx+dp) := by ring
  have E3 : a*(ky-kx)=a*ky-a*kx := by ring
  have E4 : (a*(2-kx-kz)-dp)*(1/2)=(a-(a*kx+dp)+a*(1-kz))*(1/2) := by ring
  have E5 : a*(2-kx-ky)*(1/2)=(a+a*(1-ky)-a*kx)*(1/2) := by ring
  have E6 : b-a+a*(1-ky)=b-a*ky := by ring
  have E7 : 1-b+(b-a)+a*(1-kz)=1-a*kz := by ring
  have E8 : 2+a*(1-kx)-dp=2+a-(a*kx+dp) := by ring
  rw [E1,E2,E3,E4,E5,←E6,←E7,E8]
  
theorem reparamRealGuards_eq_center (b ka kx ky kz kp k : ℝ)
    (h : reparamRealGuards b ka kx ky kz kp k) :
    centerRealGuards b ka kx ky kz kp k := by
  dsimp only [reparamRealGuards] at h
  simp only [div_one] at h
  obtain ⟨hb,ha,hab,h2,h3⟩ := h
  dsimp only [centerRealGuards]
  simp only [div_one]
  rw [reparam_dp_eq b ka kx kp hb] at h2
  refine ⟨hb,ha,?_,?_,?_⟩
  · linarith only [hab]
  · linarith only [h2]
  · linarith only [h3]

#print axioms reparamDualReal_eq_center
#print axioms reparamRealGuards_eq_center
end
end SharpIntervals
