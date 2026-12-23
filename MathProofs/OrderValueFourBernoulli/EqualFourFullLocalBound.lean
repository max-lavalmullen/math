import MathProofs.OrderValueFourBernoulli.EqualFourFullLocalFormulas
import MathProofs.OrderValueFourBernoulli.EqualFourFullSlope
namespace OrderValue
noncomputable section

theorem eq4_full_patch_bound (e p q : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64) :
    eq4Rho (Real.sqrt 3)*eq4FullR e p q+e/240≤eq4FullH e p q := by
  let r:=Real.sqrt (3:ℝ)
  let c:=eq4Rho r
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have old := equal_four_local_formula_bound r p q hr eq4_candidate_rational_bounds.1 eq4_candidate_rational_bounds.2
    (by linarith only [hp]) (by linarith only [hp'])
  have slope := eq4_full_patch_slope p q hp hp' hq hq'
  have hinge : max (-eq4V p q) 0≤max (-eq4FV e p q) 0 := by
    apply max_le_max _ le_rfl
    unfold eq4V eq4FV
    nlinarith only [mul_nonneg he (show 0≤q by linarith only [hq])]
  have diff : 24*(eq4FullLocalH e p q-c*eq4FullLocalR e p q)=
    24*(eq4LocalH p q-c*eq4LocalR p q)+
    e*(-p*q+4*p+8*q-28+c*(p*q-5*p-7*q+29)-max (-eq4U p q) 0)+
    (max (-eq4FV e p q) 0-max (-eq4V p q) 0) := by
    unfold eq4FullLocalH eq4FullLocalR eq4LocalH eq4LocalR
    ring
  have mul := mul_le_mul_of_nonneg_left slope he
  have ⟨H,R⟩ := equal_four_full_patch_formulas e p q he he' hp hp' hq hq'
  rw [H,R]
  change c*eq4FullLocalR e p q+e/240≤eq4FullLocalH e p q
  change _≤e*(-p*q+4*p+8*q-28+c*(p*q-5*p-7*q+29)-max (-eq4U p q) 0) at mul
  linarith only [old,hinge,mul,diff]

#print axioms eq4_full_patch_slope
#print axioms eq4_full_patch_bound
end
end OrderValue
