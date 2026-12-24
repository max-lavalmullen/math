import MathProofs.OrderValueBound
import Mathlib.Analysis.SpecificLimits.Basic
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- The repeated-lower-shape candidate attains the limiting active-count
coefficient 2/5 along square horizons. The bound is exact rational. -/
theorem square_loss_scaled_lower (k:ℕ)(hk:1≤k):
    (2/5:ℝ)-2/(k:ℝ)≤((k*k:ℕ):ℝ)*loss (k*k) k:=by
  have K:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have kpos:0<(k:ℝ):=by linarith
  have hmk:k≤k*k:=by nlinarith
  rw [loss_closed _ _ hmk]
  push_cast
  let z:ℝ:=k
  let D:ℝ:=(z*z+1)*((5*(z*z)+10)*z+4*(z*z)+6)
  have Dp:0<D:=by dsimp [D,z];positivity
  change (2/5:ℝ)-2/z≤(z*z)*(z*(2*(z*z)-z+1)/D)
  rw [←mul_div_assoc]
  apply (le_div_iff₀ Dp).mpr
  have zp:0<z:=kpos
  have E: ((2/5:ℝ)-2/z)*D≤z^3*(2*z^2-z+1):=by
    apply (mul_le_mul_left zp).mp
    have I: z*((2/5:ℝ)-2/z)*D=(2*z/5-2)*D:=by field_simp;ring
    rw [←mul_assoc,I]
    dsimp [D]
    have p2:0≤z^2:=sq_nonneg _
    have p3:0≤z^3:=by positivity
    have p4:0≤z^4:=by positivity
    have p5:0≤z^5:=by positivity
    nlinarith only [p2,p3,p4,p5,zp.le]
  nlinarith only [E]

#print axioms square_loss_scaled_lower
end
end HeterogeneousSure
end OrderValue
