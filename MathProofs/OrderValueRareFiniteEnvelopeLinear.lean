import MathProofs.OrderValueRareFiniteEnvelope

namespace OrderValue
noncomputable section

/-- Affine numerator with nonpositive intercept over a positive affine
denominator is increasing under these slope conditions. -/
lemma affine_fraction_increasing {x y l u m v : ℝ}
    (xy : x≤y) (l0 : 0≤l) (u0 : u≤0) (m0 : 0≤m) (v0 : 0≤v)
    (dx : 0<m*x+v) (dy : 0<m*y+v) :
    (l*x+u)/(m*x+v)≤(l*y+u)/(m*y+v) := by
  apply (div_le_div_iff₀ dx dy).mpr
  have C : 0≤l*v-u*m :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg u0 m0).trans (mul_nonneg l0 v0))
  have E := mul_nonneg (sub_nonneg.mpr xy) C
  nlinarith only [E]

lemma finite_peak_linear_forms (a p e : ℝ) :
    finitePeakBase a p e=(3/2+(1-e)*p/4)*a+(3-3*e/2-e*(1-e)*p/4) ∧
    finitePeakLeft a p e=((p+1-e*(1-p/2))/2)*a+(-p*e/2-e*p*(1-e/2)/2) := by
  unfold finitePeakBase finitePeakLeft finiteShoulderFloor
  constructor <;> ring

#print axioms affine_fraction_increasing
#print axioms finite_peak_linear_forms
end
end OrderValue
