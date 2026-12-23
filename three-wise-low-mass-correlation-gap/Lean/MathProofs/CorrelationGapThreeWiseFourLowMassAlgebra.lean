import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathProofs.CorrelationGapThreeWiseFour
noncomputable section

def fourRetention (s : ℝ) : ℝ := 1-3*s/8+s^2/16

def threeIndependentRetention (s : ℝ) : ℝ := 1-s/3+s^2/27

theorem cubic_bonferroni_minimum (a b c d : ℝ) (a0 : 0≤a) (b0 : 0≤b)
    (c0 : 0≤c) (d0 : 0≤d) (mass : a+b+c+d≤1) :
    (a+b+c+d) * fourRetention (a+b+c+d) ≤
       1-(1-a)*(1-b)*(1-c)*(1-d)+a*b*c*d := by
  let p := a+b
  let q := c+d
  let s := p+q
  have p1 : p≤1 := by dsimp [p]; linarith only [mass,c0,d0]
  have q1 : q≤1 := by dsimp [q]; linarith only [mass,a0,b0]
  have s1 : s≤1 := by dsimp [s,p,q]; linarith only [mass]
  have AB : a*b≤p^2/4 := by dsimp [p]; nlinarith only [sq_nonneg (a-b)]
  have CD : c*d≤q^2/4 := by dsimp [q]; nlinarith only [sq_nonneg (c-d)]
  have PQ : p*q≤s^2/4 := by dsimp [s]; nlinarith only [sq_nonneg (p-q)]
  have A := mul_le_mul_of_nonneg_left AB (sub_nonneg.mpr q1)
  have B := mul_le_mul_of_nonneg_left CD (sub_nonneg.mpr p1)
  have C := mul_le_mul_of_nonneg_left PQ (show 0≤(2-s)/4 by linarith only [s1])
  rw [show a+b+c+d=s by dsimp [s,p,q]; ring]
  calc
    _ = s-s^2/4-(2-s)/4*(s^2/4) := by unfold fourRetention; ring
    _ ≤ s-s^2/4-(2-s)/4*(p*q) := sub_le_sub_left C _
    _ = s-p*q-(1-q)*(p^2/4)-(1-p)*(q^2/4) := by unfold s; ring
    _ ≤ s-p*q-(1-q)*(a*b)-(1-p)*(c*d) := by linarith only [A,B]
    _ = _ := by unfold s p q; ring

theorem eleven_sixteenths_le_fourRetention (s : ℝ) (s1 : s≤1) :
    (11/16:ℝ) ≤ fourRetention s := by
  have H := mul_nonneg (sub_nonneg.mpr s1) (show 0≤5-s by linarith only [s1])
  unfold fourRetention
  nlinarith only [H]

theorem independent_triple_beats_full (s : ℝ) (s0 : 0<s) (s1 : s≤1) :
    fourRetention s < threeIndependentRetention s := by
  have H := mul_pos s0 (show 0<18-11*s by linarith only [s1])
  unfold fourRetention threeIndependentRetention
  nlinarith only [H]

theorem triple_retention_antitone {z s : ℝ} (hz : z≤s) (hs : s≤1) :
    threeIndependentRetention s ≤ threeIndependentRetention z := by
  have h := mul_nonneg (sub_nonneg.mpr hz) (show 0≤9-z-s by linarith only [hz,hs])
  unfold threeIndependentRetention
  nlinarith only [h]

theorem triple_product_le_mean_cube {u v w : ℝ} (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) :
    u*v*w ≤ ((u+v+w)/3)^3 := by
  let p := (u+v)/2
  have p0 : 0≤p := by dsimp [p]; linarith only [hu,hv]
  have huv : u*v ≤ p^2 := by dsimp [p]; nlinarith only [sq_nonneg (u-v)]
  have A := mul_le_mul_of_nonneg_right huv hw
  have B := mul_nonneg (sq_nonneg (w-p)) (show 0≤w+8*p by linarith only [hw,p0])
  calc
    _ ≤ p^2*w := A
    _ ≤ ((2*p+w)/3)^3 := by nlinarith only [B]
    _ = _ := by unfold p; ring

theorem proper_triple_hit_bound (a b c : ℝ) (ha : a≤1) (hb : b≤1) (hc : c≤1) :
    (a+b+c)*threeIndependentRetention (a+b+c) ≤ 1-(1-a)*(1-b)*(1-c) := by
  have h := triple_product_le_mean_cube (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
  unfold threeIndependentRetention
  nlinarith only [h]

theorem uniform_full_hit (s : ℝ) :
    1-(1-s/4)^4+(s/4)^4=s*fourRetention s := by unfold fourRetention; ring

#print axioms cubic_bonferroni_minimum
#print axioms proper_triple_hit_bound
#print axioms uniform_full_hit
end
end MathProofs.CorrelationGapThreeWiseFour
