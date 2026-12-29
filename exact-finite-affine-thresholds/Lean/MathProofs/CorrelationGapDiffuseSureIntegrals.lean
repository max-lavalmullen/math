import Mathlib
namespace MathProofs.DiffuseTwoSure
open MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

def hingeMass (r c:ℝ):ℝ:=∫ t in (0:ℝ)..r,max (c-t) 0
theorem affine_integral (a b p q:ℝ):
    (∫ t in a..b,p*t+q)=p*(b^2-a^2)/2+q*(b-a):=by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun t:ℝ=>p*t)).intervalIntegrable a b) ((continuous_const : Continuous (fun _:ℝ=>q)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem quadratic_integral (a b p q c:ℝ):
    (∫ t in a..b,p*t^2+q*t+c)=
      p*(b^3-a^3)/3+q*(b^2-a^2)/2+c*(b-a):=by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun t:ℝ=>p*t^2+q*t)).intervalIntegrable a b) ((continuous_const : Continuous (fun _:ℝ=>c)).intervalIntegrable a b),
    intervalIntegral.integral_add ((by fun_prop : Continuous (fun t:ℝ=>p*t^2)).intervalIntegrable a b) ((by fun_prop : Continuous (fun t:ℝ=>q*t)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem hinge_affine (a b c:ℝ)(AB:a≤b)(BC:b≤c):
    (∫ t in a..b,max (c-t) 0)=c*(b-a)-(b^2-a^2)/2:=by
  have E:(∫ t in a..b,max (c-t) 0)=(∫ t in a..b,(-1:ℝ)*t+c):=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le AB] at ht
    change max (c-t) 0=(-1:ℝ)*t+c
    rw [max_eq_left (by linarith [ht.2,BC])]
    ring
  rw [E,affine_integral]
  ring

theorem hinge_zero (a b c:ℝ)(CA:c≤a)(AB:a≤b):
    (∫ t in a..b,max (c-t) 0)=0:=by
  have E:(∫ t in a..b,max (c-t) 0)=(∫ _ in a..b,(0:ℝ)):=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le AB] at ht
    exact max_eq_right (by linarith [ht.1,CA])
  rw [E,intervalIntegral.integral_const]
  simp

/-- Exact primitive of a positive-part affine function over a finite interval. -/
theorem hinge_mass (r c:ℝ)(hr:0≤r):
    hingeMass r c=((max c 0)^2-(max (c-r) 0)^2)/2:=by
  unfold hingeMass
  by_cases C:c≤0
  · rw [hinge_zero 0 r c C hr,max_eq_right C,max_eq_right (by linarith)]
    ring
  · have C0:0≤c:=(le_of_not_ge C)
    rw [max_eq_left C0]
    by_cases R:r≤c
    · rw [hinge_affine 0 r c hr R,max_eq_left (by linarith)]
      ring
    · have CR:c≤r:=le_of_not_ge R
      have K:Continuous (fun t:ℝ=>max (c-t) 0):=by fun_prop
      rw [←intervalIntegral.integral_add_adjacent_intervals (K.intervalIntegrable 0 c) (K.intervalIntegrable c r),
        hinge_affine 0 c c C0 le_rfl,hinge_zero c r c le_rfl CR,max_eq_right (by linarith)]
      ring

def rawMass (r u:ℝ):ℝ:=∫ t in (0:ℝ)..r,r+max (u-t) 0
def meanStage (r u:ℝ):ℝ:=if r≤u then u+r/2 else r+u^2/(2*r)

theorem raw_mass (r u:ℝ)(hr:0≤r):rawMass r u=r^2+hingeMass r u:=by
  unfold rawMass hingeMass
  rw [intervalIntegral.integral_add ((continuous_const : Continuous (fun _:ℝ=>r)).intervalIntegrable 0 r) ((by fun_prop : Continuous (fun t:ℝ=>max (u-t) 0)).intervalIntegrable 0 r),intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem mean_stage (r u:ℝ)(hr:0<r)(hu:0≤u):rawMass r u/r=meanStage r u:=by
  rw [raw_mass r u hr.le,hinge_mass r u hr.le,max_eq_left hu]
  unfold meanStage
  by_cases H:r≤u
  · rw [if_pos H,max_eq_left (by linarith)]
    field_simp [ne_of_gt hr] <;> ring
  · rw [if_neg H,max_eq_right (by linarith)]
    field_simp [ne_of_gt hr] <;> ring

def outerMass (r u v:ℝ):ℝ:=∫ t in (0:ℝ)..r,max v (r+max (u-t) 0)
theorem outer_mass_low (r u v:ℝ)(hr:0≤r)(rv:r≤v)(uv:u≤v):
    outerMass r u v=r*v+(max (r+u-v) 0)^2/2:=by
  have E:(∫ t in (0:ℝ)..r,max v (r+max (u-t) 0))=
      (∫ t in (0:ℝ)..r,v+max (r+u-v-t) 0):=by
    apply intervalIntegral.integral_congr
    intro t ht
    change max v (r+max (u-t) 0)=v+max (r+u-v-t) 0
    by_cases A:0≤u-t
    · rw [max_eq_left A]
      by_cases B:v≤r+u-t
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
        ring
    · rw [max_eq_right (show u-t≤0 by linarith),add_zero,max_eq_left rv,max_eq_right (show r+u-v-t≤0 by linarith)]
      ring
  unfold outerMass
  rw [E,intervalIntegral.integral_add ((continuous_const : Continuous (fun _:ℝ=>v)).intervalIntegrable 0 r) ((by fun_prop : Continuous (fun t:ℝ=>max (r+u-v-t) 0)).intervalIntegrable 0 r),intervalIntegral.integral_const]
  have F:(∫ t in (0:ℝ)..r,max (r+u-v-t) 0)=hingeMass r (r+u-v):=rfl
  rw [F,hinge_mass r (r+u-v) hr]
  rw [max_eq_right (show r+u-v-r≤0 by linarith)]
  simp only [smul_eq_mul]
  ring

theorem outer_mass_high (r u v:ℝ)(vr:v≤r):
    outerMass r u v=rawMass r u:=by
  unfold outerMass rawMass
  apply intervalIntegral.integral_congr
  intro t ht
  exact max_eq_right (le_trans vr (by linarith [le_max_right (u-t) (0:ℝ)]))

#print axioms affine_integral
#print axioms quadratic_integral
#print axioms hinge_mass
#print axioms mean_stage
#print axioms outer_mass_low
#print axioms outer_mass_high
end
end MathProofs.DiffuseTwoSure
