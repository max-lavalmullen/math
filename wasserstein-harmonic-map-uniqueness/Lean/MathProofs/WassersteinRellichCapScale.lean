import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact scale cancellation in the localized reverse Hölder
bound. No small-radius loss occurs, including ambient dimension 2. -/
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem normalized_rellich_cap_scale (n : ℕ) {r : ℝ} (r0 : 0 < r) (M ω : ℝ) :
    (M*r^(2-(n:ℝ))*ω)^2 * ((r⁻¹)^3*r^n) * r^((n:ℝ)-1) = (M*ω)^2 := by
  have e (a b : ℝ) : r^a*r^b = r^(a+b) := (Real.rpow_add r0 a b).symm
  have p : (r⁻¹)^3 = r^(-3:ℝ) := by
    rw [Real.rpow_neg r0.le,Real.rpow_ofNat]
    norm_num [inv_pow]
  have q : r^n = r^(n:ℝ) := (Real.rpow_natCast _ _).symm
  have R : (r^(2-(n:ℝ)))^2 * ((r⁻¹)^3*r^n) * r^((n:ℝ)-1) = 1 := by
    rw [p,q,pow_two,e,e,e,e]
    rw [show (2-(n:ℝ)+(2-(n:ℝ))+(-3+(n:ℝ))+((n:ℝ)-1)) = 0 by ring,Real.rpow_zero]
  calc
    _ = (M*ω)^2 * ((r^(2-(n:ℝ)))^2 * ((r⁻¹)^3*r^n) * r^((n:ℝ)-1)) := by ring
    _ = _ := by rw [R,mul_one]

#print axioms normalized_rellich_cap_scale
end
end WassersteinHarmonicMapUniqueness
