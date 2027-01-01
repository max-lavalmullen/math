import Mathlib.Tactic
namespace DecisionDispatch
noncomputable section

/-- Exact two-point mean square one law on a≤1≤b. -/
def gridMass (a b:ℝ):ℝ:=(1-a^2)/(b^2-a^2)
theorem grid_mass_unit (a b:ℝ) (ha:0≤a) (ha1:a≤1) (hb1:1≤b) (hab:a<b):
    0≤gridMass a b ∧ gridMass a b≤1 ∧
    (1-gridMass a b)*a^2+gridMass a b*b^2=1 := by
  have den:0<b^2-a^2:=by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]
  unfold gridMass
  refine ⟨div_nonneg (by nlinarith) den.le,(div_le_iff₀ den).2 (by nlinarith),?_⟩
  field_simp
  ring

/-- At the plateau, a grid pair bracketing one loses only a product of grid errors. -/
theorem grid_plateau_deficit (a b:ℝ) (ha:0≤a) (ha1:a≤1) (hb1:1≤b) (hab:a<b):
    1-((1-gridMass a b)*a+gridMass a b*b)=((1-a)*(b-1))/(a+b) := by
  have den:0<b^2-a^2:=by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]
  have sumpos:0<a+b:=by linarith
  unfold gridMass
  field_simp
  <;> ring

/-- Upper phase: moving the high support point above 2c and the low point above zero
has the following explicit finite discretization penalty. -/
theorem grid_high_deficit (a b c:ℝ) (ha:0≤a) (ha1:a≤1) (hc:1/2≤c)
    (hab:a<b) (hb:2*c≤b):
    1/(4*c)-gridMass a b*(b-c)≤(b-2*c)^2/(4*c*b^2)+a^2/(4*c) := by
  have cp:0<c:=by linarith
  have bp:0<b:=by linarith
  have den:0<b^2-a^2:=by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]
  have H:0≤1-a^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (show 0≤1+a by linarith)]
  have C:0≤b-c:=by linarith
  have M:(1-a^2)/b^2≤gridMass a b:=by
    unfold gridMass
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero bp.ne') den).2
    nlinarith [mul_nonneg H (sq_nonneg a)]
  have V:=mul_le_mul_of_nonneg_right M C
  have id:1/(4*c)-(b-c)/b^2=(b-2*c)^2/(4*c*b^2):=by
    field_simp
    ring
  have maxB:(b-c)/b^2≤1/(4*c):=by
    have E:0≤(b-2*c)^2/(4*c*b^2):=by positivity
    linarith
  have W:=mul_le_mul_of_nonneg_left maxB (sq_nonneg a)
  have E:(1-a^2)/b^2*(b-c)=(b-c)/b^2-a^2*((b-c)/b^2):=by ring
  rw [E] at V
  have W' : a^2*((b-c)/b^2) ≤ a^2/(4*c) := by convert W using 1 <;> ring
  linarith [W', V, id]

#print axioms grid_mass_unit
#print axioms grid_plateau_deficit
#print axioms grid_high_deficit
end
end DecisionDispatch
