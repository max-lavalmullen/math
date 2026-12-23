import MathProofs.OrderValueRareSlopeSqueeze

namespace OrderValue
noncomputable section

/-- A quadratic base gap and Lipschitz perturbation yield a linear
minimizer displacement and a quadratic remainder in the minimum value. -/
theorem quadratic_minimum_slope_rate
    (I : Set ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    {pstar ρ κ C e p : ℝ}
    (hk : 0<κ) (hC : 0≤C) (he : 0≤e)
    (base : f pstar=ρ) (gap : ρ+κ*(p-pstar)^2≤f p)
    (spatial : |g p e-g pstar e|≤C*|p-pstar|)
    (temporal : |g pstar e-g pstar 0|≤C*e)
    (best : IsMinOn (fun q => f q+e*g q e) I p) (hpstar : pstar∈I) :
    |p-pstar|≤e*C/κ ∧
      |f p+e*g p e-(ρ+e*g pstar 0)| ≤ (C+C^2/(4*κ))*e^2 := by
  have B := isMinOn_iff.mp best pstar hpstar
  rw [base] at B
  let d := |p-pstar|
  have hd : 0≤d := abs_nonneg _
  have sqd : d^2=(p-pstar)^2 := sq_abs _
  have Lo := mul_le_mul_of_nonneg_left (abs_le.mp spatial).1 he
  change e * -(C*d) ≤ e*(g p e-g pstar e) at Lo
  have G : ρ+κ*d^2≤f p := by rw [sqd]; exact gap
  have Tlo := mul_le_mul_of_nonneg_left (abs_le.mp temporal).1 he
  have Thi := mul_le_mul_of_nonneg_left (abs_le.mp temporal).2 he
  have Kd : κ*d^2≤(e*C)*d := by nlinarith only [Lo,G,B]
  constructor
  · apply (le_div_iff₀ hk).mpr
    by_contra! H
    have dpos : 0<d := by
      by_contra! D
      have dz : d=0 := le_antisymm D hd
      have EC := mul_nonneg he hC
      change e*C < d*κ at H
      rw [dz,zero_mul] at H
      linarith only [EC,H]
    have X := mul_lt_mul_of_pos_right H dpos
    change (e*C)*d < (d*κ)*d at X
    nlinarith only [X,Kd]
  · have N : 0≤C^2/(4*κ) := div_nonneg (sq_nonneg C) (by positivity)
    have M := mul_nonneg N (sq_nonneg e)
    have V : κ*d^2-e*C*d+(C^2/(4*κ))*e^2≥0 := by
      apply (mul_nonneg_iff_of_pos_left (show 0 < 4*κ by positivity)).mp
      have E : (4*κ)*(κ*d^2-e*C*d+(C^2/(4*κ))*e^2)=(2*κ*d-e*C)^2 := by
        field_simp [hk.ne'] <;> ring
      rw [E]
      exact sq_nonneg _
    apply abs_le.mpr
    constructor <;> nlinarith only [Lo,Tlo,Thi,V,B,G,M]

#print axioms quadratic_minimum_slope_rate
end
end OrderValue
