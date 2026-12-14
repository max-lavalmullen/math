import MathProofs.SequentialOracleSlopePrefixW36
import MathProofs.SequentialGaussianFactoredGapTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def oracleShortW39 (s : ℝ) : ℝ := ∫ z in (0:ℝ)..6, oracleSechDensity s z

def oraclePrefixShortW39 (a : ℝ) : ℝ := ∫ t in (0:ℝ)..a, 2*t^3*oracleShortW39 t

private theorem oracleSech_bounds_w39 (s z : ℝ) : oracleSechDensity s z ∈ Icc 0 (phi z) := by
  have hP := (phi_pos z).le
  have hE : oracleE s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
  have hC : 1 ≤ Real.cosh (s*z)^3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (Real.one_le_cosh (s*z)) 3
  have hn : 0 ≤ phi z*oracleE s := mul_nonneg hP (Real.exp_nonneg _)
  refine ⟨div_nonneg hn (by positivity),?_⟩
  unfold oracleSechDensity
  have ht := mul_le_mul_of_nonneg_left hE hP
  exact (div_le_self hn hC).trans (by simpa using ht)

theorem continuous_oracleSech_w39 :
    Continuous (fun p : ℝ × ℝ ↦ oracleSechDensity p.1 p.2) := by
  have hp : Continuous phi := by unfold phi; fun_prop
  have he : Continuous oracleE := by unfold oracleE; fun_prop
  have hC : Continuous (fun p : ℝ × ℝ ↦ Real.cosh (p.1*p.2)^3) := by fun_prop
  exact ((hp.comp continuous_snd).mul (he.comp continuous_fst)).div hC
    (fun p ↦ pow_ne_zero _ (Real.cosh_pos _).ne')

private theorem oracleSech_integrable_w39 (s : ℝ) : Integrable (oracleSechDensity s) := by
  have h := continuous_oracleSech_w39.comp (continuous_const.prodMk continuous_id :
    Continuous (fun z : ℝ ↦ (s,z)))
  exact integrable_phi.mono' h.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (oracleSech_bounds_w39 s z).1]
    exact (oracleSech_bounds_w39 s z).2)

theorem oracleShort_comparison_w39 (s : ℝ) :
    oracleShortW39 s ≤ oracleH s ∧ oracleH s ≤ oracleShortW39 s+4/10^9 := by
  let f := oracleSechDensity s
  have hf := oracleSech_integrable_w39 s
  have hsplit : oracleH s = oracleShortW39 s + ∫ z in Ioi (6:ℝ), f z := by
    unfold oracleH oracleShortW39
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 6),
      ←setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn hf.integrableOn,
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 6)]
  have h0 : 0 ≤ ∫ z in Ioi (6:ℝ), f z := integral_nonneg fun z ↦ (oracleSech_bounds_w39 s z).1
  have h1 : (∫ z in Ioi (6:ℝ), f z) ≤ 4/10^9 := calc
    _ ≤ ∫ z in Ioi (6:ℝ), phi z :=
      integral_mono hf.integrableOn integrable_phi.integrableOn (fun z ↦ (oracleSech_bounds_w39 s z).2)
    _ ≤ phi 6/6 := integral_phi_tail_tangent (by norm_num)
    _ ≤ (3/8:ℝ)^18/6 := by gcongr; exact phi_at_gap_cutoff
    _ ≤ _ := by norm_num
  exact ⟨by linarith only [hsplit,h0],by linarith only [hsplit,h1]⟩

theorem continuous_oracleShort_w39 : Continuous oracleShortW39 := by
  unfold oracleShortW39
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_oracleSech_w39

theorem oraclePrefixShort_le_w39 {a : ℝ} (ha : 0 ≤ a) :
    oraclePrefixShortW39 a ≤ oracleSlopePrefix a := by
  have hc := continuous_oracleShort_w39
  have hC := continuous_oracleH
  apply intervalIntegral.integral_mono_on ha
    ((by fun_prop : Continuous (fun t : ℝ ↦ 2*t^3*oracleShortW39 t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ ↦ 2*t^3*oracleH t)).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left (oracleShort_comparison_w39 t).1
    (mul_nonneg (by norm_num) (pow_nonneg ht.1 _))

#print axioms oracleShort_comparison_w39
#print axioms oraclePrefixShort_le_w39
end
end MathProofs.SequentialRobustLearning
