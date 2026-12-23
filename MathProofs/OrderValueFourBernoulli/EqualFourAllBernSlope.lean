import MathProofs.OrderValueFourBernoulli.EqualFourFullPrelude
namespace OrderValue
noncomputable section

/-- An exact positive incremental slope away from the sure-offer face,
for the four-Bernoulli local chamber envelope. -/
theorem eq4_all_bern_z_slope (e p q : ℝ)
  (he : 0≤e) (he' : e≤1/32)
  (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
  (hq : (39:ℝ)/64≤q) (hq' : q≤42/64) :
  1≤e*q-4*e-2*q+6-eq4Rho (Real.sqrt 3)*(e*p+e*q-4*e+p*q-2*p-3*q+6)-(1-e)*p := by
  let r:=Real.sqrt (3:ℝ)
  let c:=eq4Rho r
  have hrL := eq4_candidate_rational_bounds.1
  have hrU := eq4_candidate_rational_bounds.2
  have cL : (816+100*((1732050807:ℝ)/1000000000))/1019≤c := by
    dsimp [c,eq4Rho]; linarith only [hrL]
  have cU : c≤(816+100*((1732050808:ℝ)/1000000000))/1019 := by
    dsimp [c,eq4Rho]; linarith only [hrU]
  have A := eq4_patch_trilinear (5-6*c) (-1+2*c) (-2+3*c) (-c)
    (-4+4*c) (1-c) (1-c) 0 e p q he he' hp hp' hq hq'
    (by linarith only [cL,cU]) (by linarith only [cL,cU])
    (by linarith only [cL,cU]) (by linarith only [cL,cU])
    (by linarith only [cL,cU]) (by linarith only [cL,cU])
    (by linarith only [cL,cU]) (by linarith only [cL,cU])
  change 1≤e*q-4*e-2*q+6-c*(e*p+e*q-4*e+p*q-2*p-3*q+6)-(1-e)*p
  linarith only [A]

#print axioms eq4_all_bern_z_slope
end
end OrderValue
