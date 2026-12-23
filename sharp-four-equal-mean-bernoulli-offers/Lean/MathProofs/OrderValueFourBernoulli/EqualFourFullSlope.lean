import MathProofs.OrderValueFourBernoulli.EqualFourFullPrelude
namespace OrderValue
noncomputable section
theorem eq4_full_patch_slope (p q : ℝ)
  (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
  (hq : (39:ℝ)/64≤q) (hq' : q≤42/64) :
  (1:ℝ)/10≤-p*q+4*p+8*q-28+eq4Rho (Real.sqrt 3)*(p*q-5*p-7*q+29)-max (-eq4U p q) 0 := by
  let r:=Real.sqrt (3:ℝ)
  let c:=eq4Rho r
  have hrL := eq4_candidate_rational_bounds.1
  have hrU := eq4_candidate_rational_bounds.2
  have cL : (816+100*((1732050807:ℝ)/1000000000))/1019≤c := by
    dsimp [c,eq4Rho]; linarith only [hrL]
  have cU : c≤(816+100*((1732050808:ℝ)/1000000000))/1019 := by
    dsimp [c,eq4Rho]; linarith only [hrU]
  have n0 := eq4_patch_bilinear (-28+29*c-1/10) (4-5*c) (8-7*c) (-1+c) p q hp hp' hq hq'
    (by linarith only [cL,cU]) (by linarith only [cL,cU]) (by linarith only [cL,cU]) (by linarith only [cL,cU])
  have n1 := eq4_patch_bilinear (-30+29*c-1/10) (7-5*c) (8-7*c) (-2+c) p q hp hp' hq hq'
    (by linarith only [cL,cU]) (by linarith only [cL,cU]) (by linarith only [cL,cU]) (by linarith only [cL,cU])
  rcases le_total 0 (eq4U p q) with h|h
  · rw [max_eq_right (neg_nonpos.2 h)]
    change _≤-p*q+4*p+8*q-28+c*(p*q-5*p-7*q+29)-0
    linarith only [n0]
  · rw [max_eq_left (neg_nonneg.2 h)]
    unfold eq4U
    change _≤-p*q+4*p+8*q-28+c*(p*q-5*p-7*q+29)-(-(p*(3-q)-2))
    linarith only [n1]


#print axioms eq4_full_patch_slope
end
end OrderValue
