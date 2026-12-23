import MathProofs.SequentialOracleFourthConvexW46
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2500000

theorem oracleFourth_powW46 {x : ℝ} (hx : 0 ≤ x) :
    oracleFourthW46 (x^4) = oracleH x := by
  unfold oracleFourthW46
  have e : Real.sqrt ((x^2)^2) = x^2 := Real.sqrt_sq (sq_nonneg x)
  rw [show x^4=(x^2)^2 by ring,e,Real.sqrt_sq hx]

theorem oracleFourth_antitoneW46 : AntitoneOn oracleFourthW46 (Ici 0) := by
  intro x hx y hy hxy
  exact oracleH_antitone_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy))

private theorem fourth_midpoint_uniformW46 {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    (v-u) * oracleFourthW46 ((u+v)/2) ≤ ∫ x in u..v, oracleFourthW46 x := by
  have hp : 0 < v-u := sub_pos.2 hv
  have hμ : volume (Ioc u v) ≠ 0 := by
    rw [Real.volume_Ioc,ENNReal.ofReal_ne_zero_iff]; exact hp
  have h := oracleFourth_convexW46.map_set_average_le
    (μ:=volume) (t:=Ioc u v) (f:=fun x : ℝ ↦ x)
    oracleFourth_continuousW46.continuousOn isClosed_Ici hμ (by simp [Real.volume_Ioc])
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
        exact hu.trans hx.1.le)
    (continuous_id.intervalIntegrable _ _).1
    (oracleFourth_continuousW46.intervalIntegrable _ _).1
  rw [setAverage_eq,setAverage_eq, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hp.le,
    smul_eq_mul,smul_eq_mul,← intervalIntegral.integral_of_le hv.le,← intervalIntegral.integral_of_le hv.le,
    integral_id] at h
  have e : (v-u)⁻¹ * ((v^2-u^2)/2) = (u+v)/2 := by field_simp [hp.ne'] <;> ring
  rw [e] at h
  have E := mul_le_mul_of_nonneg_left h hp.le
  rwa [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at E

theorem oracleFourth_substW46 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 2*t^3*oracleH t) =
    (∫ x in a^4..b^4, oracleFourthW46 x)/2 := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (f:=fun t : ℝ ↦ t^4) (f':=fun t : ℝ ↦ 4*t^3) (a:=a) (b:=b)
    (fun x _ ↦ (hasDerivAt_pow 4 x)) (by fun_prop) oracleFourth_continuousW46
  have e : (∫ x in a..b, (oracleFourthW46 ∘ fun t : ℝ ↦ t^4) x * (4*x^3)) =
      2*(∫ t in a..b, 2*t^3*oracleH t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    simp only [Function.comp_apply,oracleFourth_powW46 (ha.trans ht.1)]
    ring
  rw [e] at h
  linarith

/-- A computable lower quadrature panel; `q` may be rounded up to a nearby rational point. -/
theorem oraclePrefix_fourth_midpointW46 {a b q L : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q)
    (hm : a^4+b^4 ≤ 2*q^4) (hL : L ≤ oracleH q) :
    (b^4-a^4)*L/2 ≤ ∫ t in a..b, 2*t^3*oracleH t := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hp : a^4 < b^4 := pow_lt_pow_left₀ hab ha (by decide)
  have hmid : 0 ≤ (a^4+b^4)/2 := by positivity
  have hm' : (a^4+b^4)/2 ≤ q^4 := by linarith only [hm]
  have hq' := oracleFourth_antitoneW46 hmid (pow_nonneg hq 4) hm' 
  rw [oracleFourth_powW46 hq] at hq'
  have E := (mul_le_mul_of_nonneg_left (hL.trans hq') (sub_nonneg.2 hp.le)).trans
    (fourth_midpoint_uniformW46 (pow_nonneg ha _) hp)
  rw [oracleFourth_substW46 ha hab.le]
  exact div_le_div_of_nonneg_right E (by norm_num)

/-- Finite telescoping of rounded-up fourth-coordinate midpoint panels. -/
theorem oraclePrefix_midpointsW46 {T Q L : ℕ → ℝ} {n : ℕ} {r : ℝ}
    (h0 : T 0 = 0) (hr : T n ≤ r) (hq : ∀ j < n, 0 ≤ Q j)
    (hmon : ∀ j < n, 0 ≤ T j ∧ T j ≤ T (j+1))
    (hmid : ∀ j < n, (T j)^4+(T (j+1))^4 ≤ 2*(Q j)^4)
    (hL : ∀ j < n, L j ≤ oracleH (Q j)) :
    (∑ j ∈ Finset.range n, ((T (j+1))^4-(T j)^4)*L j/2) ≤ oracleSlopePrefix r := by
  let f := fun t : ℝ ↦ 2*t^3*oracleH t
  have hc : Continuous f := by
    unfold f
    have h := continuous_oracleH
    fun_prop
  have step (k : ℕ) (hk : k ≤ n) :
      (∑ j ∈ Finset.range k, ((T (j+1))^4-(T j)^4)*L j/2) ≤ ∫ t in (0:ℝ)..T k, f t := by
    induction k with
    | zero => simp [h0]
    | succ j ih =>
      rw [Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (T j)) (hc.intervalIntegrable (T j) (T (j+1)))]
      have Hj : j < n := by omega
      exact add_le_add (ih (by omega)) (oraclePrefix_fourth_midpointW46
        (hmon j Hj).1 (hmon j Hj).2 (hq j Hj) (hmid j Hj) (hL j Hj))
  apply (step n le_rfl).trans
  unfold oracleSlopePrefix
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (T n)) (hc.intervalIntegrable (T n) r)]
  have hT : 0 ≤ T n := by
    cases n with
    | zero => simp [h0]
    | succ i => exact (hmon i (by omega)).1.trans (hmon i (by omega)).2
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg hr (fun x hx ↦
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hT.trans hx.1) _)) (oracleH_nonneg x))

#print axioms oraclePrefix_fourth_midpointW46
#print axioms oraclePrefix_midpointsW46
end
end MathProofs.SequentialRobustLearning
