import MathProofs.CorrelationGapDiffuseSureIntegrals
import MathProofs.CorrelationGapDiffuseSureAlgebraCore

namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

/-- After multiplication by the radial density, the two ordered
continuations have exactly these integrated values. -/
def diffuseR (u v : ℝ) : ℝ :=
  1/3 + ∫ r in (0:ℝ)..1, outerMass r u v + outerMass r v u

def diffuseH (u v : ℝ) : ℝ :=
  1/3 + ∫ r in (0:ℝ)..1, max (r*v) (rawMass r u) + max (r*u) (rawMass r v)

theorem low_first (r u v : ℝ) (hr : 0 ≤ r) (uv : u ≤ v) :
    outerMass r v u = rawMass r v := by
  unfold outerMass rawMass
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr] at ht
  apply max_eq_right
  have E := le_max_left (v-t) (0:ℝ)
  linarith only [E, ht.2, uv]

theorem raw_explicit (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    rawMass r u = r^2 + (u^2 - (max (u-r) 0)^2)/2 := by
  rw [raw_mass r u hr, hinge_mass r u hr, max_eq_left hu]

theorem raw_below (r u : ℝ) (hr : 0 ≤ r) (ru : r ≤ u) :
    rawMass r u = r*u + r^2/2 := by
  rw [raw_explicit r u hr (hr.trans ru), max_eq_left (by linarith)]
  ring

theorem raw_above (r u : ℝ) (hu : 0 ≤ u) (ur : u ≤ r) :
    rawMass r u = r^2 + u^2/2 := by
  rw [raw_explicit r u (hu.trans ur) hu, max_eq_right (by linarith)]
  ring

theorem hidden_low_first (r u v : ℝ) (hr : 0 ≤ r) (uv : u ≤ v) :
    max (r*u) (rawMass r v) = rawMass r v := by
  apply max_eq_right
  have I : r*v ≤ rawMass r v := by
    unfold rawMass
    have H := intervalIntegral.integral_mono_on hr
      (continuous_const.intervalIntegrable (0:ℝ) r : IntervalIntegrable (fun _ : ℝ => v) volume 0 r)
      ((by fun_prop : Continuous (fun t : ℝ => r + max (v-t) 0)).intervalIntegrable 0 r)
      (fun t ht => by have E:=le_max_left (v-t) (0:ℝ); linarith only [ht.2,E])
    rw [intervalIntegral.integral_const] at H
    simpa [smul_eq_mul, mul_comm] using H
  exact (mul_le_mul_of_nonneg_left uv hr).trans I

theorem positive_square_integral (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    (∫ r in (0:ℝ)..1, (max (r-d) 0)^2/2) = (1-d)^3/6 := by
  have C : Continuous (fun r : ℝ => (max (r-d) 0)^2/2) := by fun_prop
  have L : (∫ r in (0:ℝ)..d, (max (r-d) 0)^2/2) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..d, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le d0] at hr
        rw [max_eq_right (by linarith [hr.2])]
        norm_num
      _ = 0 := by simp
  have R : (∫ r in d..1, (max (r-d) 0)^2/2) = (1-d)^3/6 := by
    calc
      _ = ∫ r in d..1, (1/2:ℝ)*r^2-d*r+d^2/2 := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le d1] at hr
        rw [max_eq_left (by linarith [hr.1])]
        ring
      _ = _ := by
        simp only [sub_eq_add_neg, ← neg_mul]
        rw [quadratic_integral]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable 0 d) (C.intervalIntegrable d 1), L, R, zero_add]

/-- The denominator formula for the whole region 0 ≤ u ≤ 1 ≤ v,
with difference no larger than one. -/
theorem diffuse_revealed_reduced (u v : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (v1 : 1 ≤ v) (d1 : v-u ≤ 1) :
    diffuseR u v = Rcurved u v := by
  have uv : u ≤ v := u1.trans v1
  have E : (∫ r in (0:ℝ)..1, outerMass r u v + outerMass r v u) =
      (∫ r in (0:ℝ)..1, (1/2:ℝ)*r^2 + (2*v)*r + 0 + (max (r-(v-u)) 0)^2/2) := by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    rw [outer_mass_low r u v hr.1 (hr.2.trans v1) uv,
      low_first r u v hr.1 uv, raw_below r v hr.1 (hr.2.trans v1)]
    rw [show r+u-v = r-(v-u) by ring]
    ring
  unfold diffuseR Rcurved
  rw [E, intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun r : ℝ => (1/2:ℝ)*r^2+(2*v)*r+0)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun r : ℝ => (max (r-(v-u)) 0)^2/2)).intervalIntegrable 0 1),
    quadratic_integral, positive_square_integral (v-u) (sub_nonneg.mpr uv) d1]
  ring

def excessKernel (r u v : ℝ) : ℝ :=
  max (r^2 + (u^2-(max (u-r) 0)^2)/2-r*v) 0

theorem excess_continuous (u v : ℝ) : Continuous (fun r : ℝ => excessKernel r u v) := by
  unfold excessKernel
  fun_prop

theorem hidden_integral_reduced (u v : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1) (v1 : 1 ≤ v) :
    diffuseH u v = 1/2+v+∫ r in (0:ℝ)..1, excessKernel r u v := by
  have uv : u ≤ v := u1.trans v1
  have E : (∫ r in (0:ℝ)..1, max (r*v) (rawMass r u) + max (r*u) (rawMass r v)) =
      (∫ r in (0:ℝ)..1, (1/2:ℝ)*r^2+(2*v)*r+0+excessKernel r u v) := by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    rw [hidden_low_first r u v hr.1 uv, raw_below r v hr.1 (hr.2.trans v1),
      raw_explicit r u hr.1 u0]
    unfold excessKernel
    by_cases H:r*v≤r^2+(u^2-(max (u-r) 0)^2)/2
    · rw [max_eq_right H, max_eq_left (show 0≤r^2+(u^2-(max (u-r) 0)^2)/2-r*v by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge H), max_eq_right (show r^2+(u^2-(max (u-r) 0)^2)/2-r*v≤0 by linarith)]
      ring
  unfold diffuseH
  rw [E,intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun r : ℝ => (1/2:ℝ)*r^2+(2*v)*r+0)).intervalIntegrable 0 1)
    ((excess_continuous u v).intervalIntegrable 0 1),quadratic_integral]
  ring

theorem excess_below (r u v : ℝ) (ru : r ≤ u) :
    excessKernel r u v = max (r^2/2-r*(v-u)) 0 := by
  unfold excessKernel
  rw [max_eq_left (show 0≤u-r by linarith)]
  congr 1 <;> ring

theorem excess_above (r u v : ℝ) (ur : u ≤ r) :
    excessKernel r u v = max (r^2-r*v+u^2/2) 0 := by
  unfold excessKernel
  rw [max_eq_right (show u-r≤0 by linarith)]
  congr 1 <;> ring

/-- Main region: the hidden surplus activates at r = 2(v-u),
then changes its quadratic formula at r = u. -/
theorem diffuse_main_excess (u v : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (v1 : 1 ≤ v) (main : v-u ≤ u/2) :
    (∫ r in (0:ℝ)..1, excessKernel r u v) =
      (1-u^3)/3-v*(1-u^2)/2+u^2*(1-u)/2+
        (u^3-(2*(v-u))^3)/6-(v-u)*(u^2-(2*(v-u))^2)/2 := by
  let d := v-u
  have d0 : 0 ≤ d := by dsimp [d]; linarith
  have d2 : 2*d ≤ u := by dsimp [d]; linarith
  have C := excess_continuous u v
  have L : (∫ r in (0:ℝ)..2*d, excessKernel r u v) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..2*d, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le (by linarith : 0≤2*d)] at hr
        rw [excess_below r u v (hr.2.trans d2)]
        have P := mul_nonpos_of_nonneg_of_nonpos hr.1 (show r/2-d≤0 by linarith [hr.2])
        change max (r^2/2-r*d) 0=0
        apply max_eq_right
        nlinarith only [P]
      _ = 0 := by simp
  have M : (∫ r in 2*d..u, excessKernel r u v) =
      (u^3-(2*d)^3)/6-d*(u^2-(2*d)^2)/2 := by
    calc
      _ = ∫ r in 2*d..u, (1/2:ℝ)*r^2+(-d)*r+0 := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le d2] at hr
        rw [excess_below r u v hr.2]
        have P := mul_nonneg (show 0≤r by linarith [hr.1]) (show 0≤r/2-d by linarith [hr.1])
        change max (r^2/2-r*d) 0=_
        rw [max_eq_left (by nlinarith only [P])]
        ring
      _ = _ := by rw [quadratic_integral]; ring
  have R : (∫ r in u..1, excessKernel r u v) =
      (1-u^3)/3-v*(1-u^2)/2+u^2*(1-u)/2 := by
    calc
      _ = ∫ r in u..1, (1:ℝ)*r^2+(-v)*r+u^2/2 := by
        apply intervalIntegral.integral_congr
        intro r hr
        dsimp only
        rw [uIcc_of_le u1] at hr
        rw [excess_above r u v hr.1]
        have P := mul_nonneg (sub_nonneg.mpr hr.1) (show 0≤r-u/2 by linarith [hr.1])
        have Q := mul_nonneg (show 0≤r by linarith [hr.1]) (show 0≤3*u/2-v by linarith)
        rw [max_eq_left (by nlinarith only [P,Q])]
        ring
      _ = _ := by rw [quadratic_integral]; ring
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 u) (C.intervalIntegrable u 1),
    ←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable 0 (2*d)) (C.intervalIntegrable (2*d) u),
    L,M,R]
  dsimp [d]
  ring

theorem diffuse_loss_main (u v : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (v1 : 1 ≤ v) (main : v-u ≤ u/2) :
    diffuseR u v - diffuseH u v = Dnum (1-u) (v-u)/6 := by
  rw [diffuse_revealed_reduced u v u0 u1 v1 (by linarith),
    hidden_integral_reduced u v u0 u1 v1,
    diffuse_main_excess u v u0 u1 v1 main]
  unfold Rcurved Dnum
  ring

#print axioms low_first
#print axioms hidden_low_first
#print axioms positive_square_integral
#print axioms diffuse_revealed_reduced
#print axioms hidden_integral_reduced
#print axioms diffuse_main_excess
#print axioms diffuse_loss_main
end
end MathProofs.DiffuseTwoSure
