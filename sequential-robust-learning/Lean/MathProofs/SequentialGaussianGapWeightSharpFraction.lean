import MathProofs.SequentialGaussianGapWeightDerivative

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

private theorem convex_cube_two {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ((1-t)*a+t*c)^3 ≤ (1-t)*a^3+t*c^3 := by
  have hn : 0 ≤ t*(1-t)*(c-a)^2*((2-t)*a+(1+t)*c) := by
    have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have h2 : 0 ≤ 2-t := by linarith [ht.2]
    exact mul_nonneg (mul_nonneg (mul_nonneg ht.1 h1) (sq_nonneg _))
      (add_nonneg (mul_nonneg h2 ha) (mul_nonneg (by linarith [ht.1]) hc))
  have h : (1-t)*a^3+t*c^3-((1-t)*a+t*c)^3 =
      t*(1-t)*(c-a)^2*((2-t)*a+(1+t)*c) := by ring
  exact sub_nonneg.mp (h.symm ▸ hn)

/-- Relative to the denominator cube, the smallest positive sensitivity runs
at a boundary of the exponential interval. The proof is a convex-chord
argument for the cube and does not assume derivative monotonicity. -/
theorem min_endpoint_le_gapWeight_fraction {a d l u e k : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hl : 0 < l)
    (he : e ∈ Icc l u) (hk : 0 ≤ k)
    (hkl : k ≤ l/(a+d*l)^3) (hku : k ≤ u/(a+d*u)^3) :
    k ≤ e/(a+d*e)^3 := by
  rcases eq_or_lt_of_le (he.1.trans he.2) with hlu | hlu
  · have h : e = l := le_antisymm (he.2.trans hlu.ge) he.1
    simpa [h] using hkl
  have hU : 0 < u := hl.trans hlu
  have hE : 0 < e := hl.trans_le he.1
  let t := (e-l)/(u-l)
  have ht : t ∈ Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr hlu.le),
      (div_le_one (sub_pos.mpr hlu)).mpr (by linarith only [he.2])⟩
  have hT : (1-t)*l+t*u = e := by
    have h : t*(u-l) = e-l := div_mul_cancel₀ _ (sub_ne_zero.mpr hlu.ne')
    linarith only [h,show (1-t)*l+t*u = l+t*(u-l) by ring]
  have haL : 0 < a+d*l := add_pos_of_pos_of_nonneg ha (mul_nonneg hd hl.le)
  have haU : 0 < a+d*u := add_pos_of_pos_of_nonneg ha (mul_nonneg hd hU.le)
  have haE : 0 < a+d*e := add_pos_of_pos_of_nonneg ha (mul_nonneg hd hE.le)
  have hC := convex_cube_two haL.le haU.le ht
  have hLin : (1-t)*(a+d*l)+t*(a+d*u) = a+d*e := by
    calc
      _ = a+d*((1-t)*l+t*u) := by ring
      _ = _ := by rw [hT]
  rw [hLin] at hC
  apply (le_div_iff₀ (pow_pos haE 3)).mpr
  calc
    k*(a+d*e)^3 ≤ k*((1-t)*(a+d*l)^3+t*(a+d*u)^3) :=
      mul_le_mul_of_nonneg_left hC hk
    _ = (1-t)*(k*(a+d*l)^3)+t*(k*(a+d*u)^3) := by ring
    _ ≤ (1-t)*l+t*u := add_le_add
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos haL 3)).mp hkl) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos haU 3)).mp hku) ht.1)
    _ = e := hT

#print axioms min_endpoint_le_gapWeight_fraction
end
end MathProofs.SequentialRobustLearning
