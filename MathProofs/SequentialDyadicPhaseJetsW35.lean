import MathProofs.SequentialDyadicSharedJetsW35

namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2200000

def phaseGasFirst (U Z X P R T D : DyadicBox) : DyadicBox :=
  let one := integer 1
  let k := U.mul Z
  let d := (T.divInt 2).sub D
  let h := one.sub T.squareBox
  let s := U.mul (X.sub (Z.mul (one.sub T)))
  let common := (((integer 2).mul U).mul P).mul (one.add R)
  common.mul (d.mul ((s.mul d).add (k.mul h)))

def phaseGasSecond (U Z X P R T D : DyadicBox) : DyadicBox :=
  let one := integer 1
  let two := integer 2
  let k := U.mul Z
  let ext := Z.sub X
  let d := (T.divInt 2).sub D
  let h := one.sub T.squareBox
  let v := one.sub T
  let s := U.mul (X.sub (Z.mul v))
  let s₂ := U.squareBox.mul ((X.squareBox.add (((two.mul Z).mul ext).mul v)).sub one)
  let common := ((two.mul U).mul P).mul (one.add R)
  common.mul
    (((s₂.mul d.squareBox).add ((((two.mul s).mul d).mul k).mul h)).add
      ((k.squareBox.mul h).mul ((h.divInt 2).sub ((two.mul d).mul T))))

private theorem phaseT_relation (a u z : ℝ) :
    (1+Real.exp (-(a*u*z))^2)*(1-Real.tanh (u*z*a)) = 2*Real.exp (-(a*u*z))^2 := by
  rw [show u*z*a=a*u*z by ring, tanh_eq_zeroRiskRatio]
  unfold zeroRiskRatio
  simp only [mul_zero,zero_mul,add_zero]
  field_simp [show (1:ℝ)+Real.exp (-(a*u*z))^2 ≠ 0 by positivity]
  <;> ring

private theorem phaseSecond_relation (a u z : ℝ) :
    let n := 1+Real.exp (-(a*u*z))^2
    let x := z-a*u
    let y := z+a*u
    n*(x^2+2*z*(z-x)*(1-Real.tanh (u*z*a))-1) =
      (x^2-1)+(y^2-1)*Real.exp (-(a*u*z))^2 := by
  have h := congrArg (fun v : ℝ ↦ 2*z*(a*u)*v) (phaseT_relation a u z)
  dsimp only
  linear_combination h

theorem phaseGasFirst_sound {U Z X P R T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u))
    (hp : P.Holds (phi (z-a*u))) (hr : R.Holds (Real.exp (-(a*u*z))^2))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (phaseGasFirst U Z X P R T D).Holds (realAppendixKernel 1 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hk := holds_mul hu hz
  have hh := holds_sub h1 (holds_squareBox ht)
  have hD := holds_sub (holds_divInt ht (d:=2) (by decide)) hd
  have hs := holds_mul hu (holds_sub hx (holds_mul hz (holds_sub h1 ht)))
  have hc := holds_mul (holds_mul (holds_mul h2 hu) hp) (holds_add h1 hr)
  have H := holds_mul hc (holds_mul hD (holds_add (holds_mul hs hD) (holds_mul hk hh)))
  unfold phaseGasFirst
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₁,observationJet₀,observationJet₁,
    shiftedPhi,shiftedPhi₁,oracleJet₀,oracleJet₁_eq_tanh]
  rw [show u*a=a*u by ring,phi_plus_eq_phi_minus_times_phase_sq a u z]
  have e := phaseT_relation a u z
  have he := congrArg (fun x : ℝ ↦ 2*u^2*phi (z-a*u)*z*
      (Real.tanh (u*z*a)/2-saddleForecast b w (u^2) z)^2*x) e
  linear_combination he

theorem phaseGasSecond_sound {U Z X P R T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u))
    (hp : P.Holds (phi (z-a*u))) (hr : R.Holds (Real.exp (-(a*u*z))^2))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (phaseGasSecond U Z X P R T D).Holds (realAppendixKernel 2 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hk := holds_mul hu hz
  have hE := holds_sub hz hx
  have hh := holds_sub h1 (holds_squareBox ht)
  have hv := holds_sub h1 ht
  have hD := holds_sub (holds_divInt ht (d:=2) (by decide)) hd
  have hs := holds_mul hu (holds_sub hx (holds_mul hz hv))
  have hs₂ := holds_mul (holds_squareBox hu)
    (holds_sub (holds_add (holds_squareBox hx) (holds_mul (holds_mul (holds_mul h2 hz) hE) hv)) h1)
  have hc := holds_mul (holds_mul (holds_mul h2 hu) hp) (holds_add h1 hr)
  have H := holds_mul hc
    (holds_add
      (holds_add (holds_mul hs₂ (holds_squareBox hD))
        (holds_mul (holds_mul (holds_mul (holds_mul h2 hs) hD) hk) hh))
      (holds_mul (holds_mul (holds_squareBox hk) hh)
        (holds_sub (holds_divInt hh (d:=2) (by decide)) (holds_mul (holds_mul h2 hD) ht))))
  unfold phaseGasSecond
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
    shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁_eq_tanh,oracleJet₂_eq_tanh]
  rw [show u*a=a*u by ring,phi_plus_eq_phi_minus_times_phase_sq a u z]
  let d := Real.tanh (u*z*a)/2-saddleForecast b w (u^2) z
  let h := 1-Real.tanh (u*z*a)^2
  have hA := congrArg (fun v : ℝ ↦ 2*u^3*phi (z-a*u)*d^2*v) (phaseSecond_relation a u z)
  have hB := congrArg (fun v : ℝ ↦ 4*u^3*phi (z-a*u)*d*z^2*h*v) (phaseT_relation a u z)
  dsimp only [d,h] at hA hB
  linear_combination -hA + hB

#print axioms phaseGasFirst_sound
#print axioms phaseGasSecond_sound
end MathProofs.SequentialRobustLearning
