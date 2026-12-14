import MathProofs.SequentialDyadicPhaseJetsW35
import MathProofs.SequentialDyadicBernsteinQuadW36

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2200000

/-! Collapse the two opposite linear-in-error second-jet terms exactly:
the Gaussian score minus the tanh term is `-u*(a*u)`. -/
def phaseGasSecondBern (U Z X E P R T D : DyadicBox) : DyadicBox :=
  let one := integer 1
  let two := integer 2
  let d := (T.divInt 2).sub D
  let h := one.sub T.squareBox
  let v := one.sub T
  let s₂ := ((X.squareBox.add (((two.mul Z).mul E).mul v)).sub one)
  let common := (((two.mul U).mul P).mul (one.add R)).mul U.squareBox
  common.mul (quadraticBernstein s₂ ((((two.mul E).mul Z).mul h).neg)
    (((Z.mul h).squareBox).divInt 2) d)

private theorem phaseT_bern36 (a u z : ℝ) :
    (1+Real.exp (-(a*u*z))^2)*(1-Real.tanh (u*z*a)) = 2*Real.exp (-(a*u*z))^2 := by
  rw [show u*z*a=a*u*z by ring, tanh_eq_zeroRiskRatio]
  unfold zeroRiskRatio
  simp only [mul_zero,zero_mul,add_zero]
  field_simp [show (1:ℝ)+Real.exp (-(a*u*z))^2 ≠ 0 by positivity]
  <;> ring

private theorem phaseSecond_bern36 (a u z : ℝ) :
    let n := 1+Real.exp (-(a*u*z))^2
    let x := z-a*u
    let y := z+a*u
    n*(x^2+2*z*(z-x)*(1-Real.tanh (u*z*a))-1) =
      (x^2-1)+(y^2-1)*Real.exp (-(a*u*z))^2 := by
  have h := congrArg (fun v : ℝ ↦ 2*z*(a*u)*v) (phaseT_bern36 a u z)
  dsimp only
  linear_combination h

theorem phaseGasSecondBern_sound {U Z X E P R T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u)) (hE : E.Holds (a*u))
    (hp : P.Holds (phi (z-a*u))) (hr : R.Holds (Real.exp (-(a*u*z))^2))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (phaseGasSecondBern U Z X E P R T D).Holds (realAppendixKernel 2 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hh := holds_sub h1 (holds_squareBox ht)
  have hv := holds_sub h1 ht
  have hD := holds_sub (holds_divInt ht (d:=2) (by decide)) hd
  have hs₂ :=
    (holds_sub (holds_add (holds_squareBox hx) (holds_mul (holds_mul (holds_mul h2 hz) hE) hv)) h1)
  have hc := holds_mul (holds_mul (holds_mul (holds_mul h2 hu) hp) (holds_add h1 hr)) (holds_squareBox hu)
  have H := holds_mul hc (quadraticBernstein_sound hs₂ (holds_neg (holds_mul (holds_mul (holds_mul h2 hE) hz) hh))
    (holds_divInt (holds_squareBox (holds_mul hz hh)) (d:=2) (by decide)) hD)
  unfold phaseGasSecondBern
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
    shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁_eq_tanh,oracleJet₂_eq_tanh]
  rw [show u*a=a*u by ring,phi_plus_eq_phi_minus_times_phase_sq a u z]
  let d := Real.tanh (u*z*a)/2-saddleForecast b w (u^2) z
  let h := 1-Real.tanh (u*z*a)^2
  have hA := congrArg (fun v : ℝ ↦ 2*u^3*phi (z-a*u)*d^2*v) (phaseSecond_bern36 a u z)
  have hB := congrArg (fun v : ℝ ↦ 4*u^3*phi (z-a*u)*d*z^2*h*v) (phaseT_bern36 a u z)
  dsimp only [d,h] at hA hB
  linear_combination -hA + hB

def phaseGasFirstBern (U Z X P R T D : DyadicBox) : DyadicBox :=
  let one := integer 1
  let d := (T.divInt 2).sub D
  let h := one.sub T.squareBox
  let s := X.sub (Z.mul (one.sub T))
  let c := (((((integer 2).mul U).mul P).mul (one.add R)).mul U)
  c.mul (quadraticBernstein s (Z.mul h) (integer 0) d)

theorem phaseGasFirstBern_sound {U Z X P R T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u))
    (hp : P.Holds (phi (z-a*u))) (hr : R.Holds (Real.exp (-(a*u*z))^2))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (phaseGasFirstBern U Z X P R T D).Holds (realAppendixKernel 1 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hh := holds_sub h1 (holds_squareBox ht)
  have hD := holds_sub (holds_divInt ht (d:=2) (by decide)) hd
  have hs := holds_sub hx (holds_mul hz (holds_sub h1 ht))
  have hc := holds_mul (holds_mul (holds_mul (holds_mul h2 hu) hp) (holds_add h1 hr)) hu
  have H := holds_mul hc (quadraticBernstein_sound hs (holds_mul hz hh)
    (by simpa using holds_integer 0) hD)
  unfold phaseGasFirstBern
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₁,observationJet₀,observationJet₁,
    shiftedPhi,shiftedPhi₁,oracleJet₀,oracleJet₁_eq_tanh]
  rw [show u*a=a*u by ring,phi_plus_eq_phi_minus_times_phase_sq a u z]
  have e := phaseT_bern36 a u z
  have he := congrArg (fun x : ℝ ↦ 2*u^2*phi (z-a*u)*z*
      (Real.tanh (u*z*a)/2-saddleForecast b w (u^2) z)^2*x) e
  linear_combination he

#print axioms phaseGasSecondBern_sound
#print axioms phaseGasFirstBern_sound
end MathProofs.SequentialRobustLearning
