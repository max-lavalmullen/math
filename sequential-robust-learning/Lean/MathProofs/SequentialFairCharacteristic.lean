import MathProofs.SequentialFairTails
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact characteristic function and its real Gaussian limit, without
invoking a triangular-array central limit theorem. -/
open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Finset Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem fairCount_cexp_affine (t : ℕ) (b : ℂ) :
    (∑ k ∈ range (t+1), (fairCount t k : ℂ) * Complex.exp (b*(2*(k:ℂ)-(t:ℂ)))) =
      ((Complex.exp b + Complex.exp (-b))/2)^t := by
  rw [show (Complex.exp b + Complex.exp (-b))/2 = Complex.exp b/2 + Complex.exp (-b)/2 by ring,add_pow]
  apply sum_congr rfl
  intro k hk
  have hkt := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [fairCount_formula t k hkt]
  push_cast
  rw [show b*(2*(k:ℂ)-(t:ℂ)) = (k:ℂ)*b + ((t-k:ℕ):ℂ)*(-b) by rw [Nat.cast_sub hkt]; ring,
    Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul]
  have HE : (1/2:ℂ)^t = (2:ℂ)⁻¹ ^ k * (2:ℂ)⁻¹ ^ (t-k) := by
    rw [← pow_add,Nat.add_sub_of_le hkt,one_div]
  rw [HE]
  simp only [div_eq_mul_inv,mul_pow]
  ring

def fairCharacteristic (t : ℕ) (r : ℝ) : ℂ :=
  ∑ k ∈ range (t+1), (fairCount t k : ℂ) * Complex.exp ((r * normalizedCount t k : ℝ) * Complex.I)

theorem fairCharacteristic_cos_power (t : ℕ) (r : ℝ) :
    fairCharacteristic t r = ((Real.cos (r / Real.sqrt (t:ℝ)))^t : ℝ) := by
  unfold fairCharacteristic
  let b := r / Real.sqrt (t:ℝ)
  have he (k : ℕ) : ((r * normalizedCount t k : ℝ) : ℂ) * Complex.I =
      ((b:ℂ) * Complex.I) * (2*(k:ℂ)-(t:ℂ)) := by
    dsimp [b,normalizedCount]
    push_cast
    ring
  simp_rw [he]
  rw [fairCount_cexp_affine]
  have hc : (Complex.exp ((b:ℂ)*Complex.I) + Complex.exp (-((b:ℂ)*Complex.I)))/2 =
      (Real.cos b : ℂ) := by
    rw [← neg_mul, ← Complex.two_cos, Complex.ofReal_cos]
    ring
  rw [hc]
  simp [b]

theorem scaled_cos_sub_one_tendsto (r : ℝ) :
    Tendsto (fun t : ℕ ↦ (t:ℝ) * (Real.cos (r / Real.sqrt (t:ℝ)) - 1))
      atTop (𝓝 (-(r^2)/2)) := by
  by_cases hr : r = 0
  · subst r
    simp
  let b (t : ℕ) := (r/2) / Real.sqrt (t:ℝ)
  have hsqrt : Tendsto (fun t : ℕ ↦ Real.sqrt (t:ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hsqrt).const_mul (r/2)
    simpa [b, div_eq_mul_inv] using this
  have hpos : ∀ᶠ t : ℕ in atTop, 0 < t := eventually_gt_atTop 0
  have hb : Tendsto b atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hb0,hpos.mono ?_⟩
    intro t ht
    have h : 0 < (t : ℝ) := by exact_mod_cast ht
    simpa [b,div_ne_zero,hr,(Real.sqrt_pos.2 h).ne'] using
      (div_ne_zero (div_ne_zero hr (by norm_num : (2:ℝ) ≠ 0)) (Real.sqrt_pos.2 h).ne')
  have hs : Tendsto (fun u : ℝ ↦ Real.sin u/u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv,mul_comm] using (show HasDerivAt Real.sin 1 (0:ℝ) by
      simpa using Real.hasDerivAt_sin 0).tendsto_slope_zero
  have HT := ((hs.comp hb).pow 2).const_mul (-(r^2)/2)
  refine (by simpa using HT : Tendsto (fun t : ℕ ↦ (-(r^2)/2)*(Real.sin (b t)/(b t))^2)
    atTop (𝓝 (-(r^2)/2))).congr' ?_
  filter_upwards [hpos] with t ht
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hsq := Real.sq_sqrt htR.le
  have hn := (Real.sqrt_pos.2 htR).ne'
  have hc : Real.cos (r / Real.sqrt (t:ℝ)) - 1 = -2 * Real.sin (b t)^2 := by
    rw [show r / Real.sqrt (t:ℝ) = 2*b t by dsimp [b]; ring,Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (b t)]
  rw [hc]
  dsimp [b]
  field_simp [hr,hn]
  rw [← hsq]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

theorem fairCharacteristic_tendsto_real (r : ℝ) :
    Tendsto (fun t : ℕ ↦ fairCharacteristic t r) atTop
      (𝓝 ((Real.exp (-(r^2)/2) : ℝ) : ℂ)) := by
  simp_rw [fairCharacteristic_cos_power]
  apply Complex.continuous_ofReal.continuousAt.tendsto.comp
  have H := Real.tendsto_one_add_pow_exp_of_tendsto (scaled_cos_sub_one_tendsto r)
  simpa only [add_sub_cancel] using H

theorem fairCharacteristic_tendsto_gaussian (r : ℝ) :
    Tendsto (fun t : ℕ ↦ fairCharacteristic t r) atTop (𝓝 (charFun (gaussianReal 0 1) r)) := by
  rw [charFun_gaussianReal]
  have H : Complex.exp ((r:ℂ) * (0:ℝ) * Complex.I - (↑(1:ℝ≥0):ℂ) * (r:ℂ)^2 / 2) =
      ((Real.exp (-(r^2)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    norm_num
    <;> ring
  rw [H]
  exact fairCharacteristic_tendsto_real r

#print axioms fairCount_cexp_affine
#print axioms fairCharacteristic_cos_power
#print axioms scaled_cos_sub_one_tendsto
#print axioms fairCharacteristic_tendsto_gaussian
end
end MathProofs.SequentialRobustLearning
