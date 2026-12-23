import MathProofs.SequentialDyadicFactoredJet

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def sharedGasFirst (U Z X Y P R T D : DyadicBox) : DyadicBox :=
  let one := integer 1
  let two := integer 2
  let k := U.mul Z
  let d := (T.divInt 2).sub D
  let v := (k.divInt 2).mul (one.sub T.squareBox)
  let n := one.add R
  let m := U.mul (X.sub (Y.mul R))
  ((two.mul U).mul P).mul ((m.mul d.squareBox).add (((two.mul n).mul d).mul v))

def sharedGasSecond (U Z X Y P R T D : DyadicBox) : DyadicBox :=
  let one := integer 1
  let two := integer 2
  let four := integer 4
  let k := U.mul Z
  let d := (T.divInt 2).sub D
  let h := one.sub T.squareBox
  let v := (k.divInt 2).mul h
  let v₂ := (((k.squareBox).mul T).mul h).neg
  let n := one.add R
  let m := U.mul (X.sub (Y.mul R))
  let m₂ := U.squareBox.mul ((X.squareBox.sub one).add ((Y.squareBox.sub one).mul R))
  ((two.mul U).mul P).mul ((m₂.mul d.squareBox).add
    ((((four.mul m).mul d).mul v).add ((two.mul n).mul (v.squareBox.add (d.mul v₂)))))

theorem sharedGasFirst_sound {U Z X Y P R T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u)) (hy : Y.Holds (z+a*u))
    (hp : P.Holds (phi (z-a*u))) (hr : R.Holds (Real.exp (-(a*u*z))^2))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (sharedGasFirst U Z X Y P R T D).Holds (realAppendixKernel 1 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hk := holds_mul hu hz
  have h := holds_sub h1 (holds_squareBox ht)
  have hD := holds_sub (holds_divInt ht (d:=2) (by decide)) hd
  have hv := holds_mul (holds_divInt hk (d:=2) (by decide)) h
  have hn := holds_add h1 hr
  have hm := holds_mul hu (holds_sub hx (holds_mul hy hr))
  have H := holds_mul (holds_mul (holds_mul h2 hu) hp)
    (holds_add (holds_mul hm (holds_squareBox hD)) (holds_mul (holds_mul (holds_mul h2 hn) hD) hv))
  unfold sharedGasFirst
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₁,observationJet₀,observationJet₁,
    shiftedPhi,shiftedPhi₁,oracleJet₀,oracleJet₁_eq_tanh]
  rw [show u*a=a*u by ring, phi_plus_eq_phi_minus_times_phase_sq a u z]
  ring <;> simp

theorem sharedGasSecond_sound {U Z X Y P R T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u)) (hy : Y.Holds (z+a*u))
    (hp : P.Holds (phi (z-a*u))) (hr : R.Holds (Real.exp (-(a*u*z))^2))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (sharedGasSecond U Z X Y P R T D).Holds (realAppendixKernel 2 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have h4 : (integer 4).Holds (4:ℝ) := by simpa using holds_integer 4
  have hk := holds_mul hu hz
  have h := holds_sub h1 (holds_squareBox ht)
  have hD := holds_sub (holds_divInt ht (d:=2) (by decide)) hd
  have hv := holds_mul (holds_divInt hk (d:=2) (by decide)) h
  have hv₂ := holds_neg (holds_mul (holds_mul (holds_squareBox hk) ht) h)
  have hn := holds_add h1 hr
  have hm := holds_mul hu (holds_sub hx (holds_mul hy hr))
  have hm₂ := holds_mul (holds_squareBox hu)
    (holds_add (holds_sub (holds_squareBox hx) h1) (holds_mul (holds_sub (holds_squareBox hy) h1) hr))
  have H := holds_mul (holds_mul (holds_mul h2 hu) hp)
    (holds_add (holds_mul hm₂ (holds_squareBox hD))
      (holds_add (holds_mul (holds_mul (holds_mul h4 hm) hD) hv)
        (holds_mul (holds_mul h2 hn) (holds_add (holds_squareBox hv) (holds_mul hD hv₂)))))
  unfold sharedGasSecond
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
    shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁_eq_tanh,oracleJet₂_eq_tanh]
  rw [show u*a=a*u by ring, phi_plus_eq_phi_minus_times_phase_sq a u z]
  ring <;> simp

#print axioms sharedGasFirst_sound
#print axioms sharedGasSecond_sound
end MathProofs.SequentialRobustLearning
