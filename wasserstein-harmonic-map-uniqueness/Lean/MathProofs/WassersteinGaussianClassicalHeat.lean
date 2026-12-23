import MathProofs.WassersteinEntropyHeatBounds

/-! Classical heat equation for the actual finite-dimensional density at
strictly positive real time; the analytic jet is available without a
nonsmooth coercion from ℝ to ℝ≥0. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianRealHeatKernel {q : ℕ} (t : ℝ) (y z : HeatCoord q) : ℝ :=
  heatNormalizingConstant q t * Real.exp (-(∑ j,(z j-y j)^2)/(4*t))

theorem gaussianRealHeatKernel_agrees {q : ℕ} (t : ℝ≥0) (y z : HeatCoord q) :
    gaussianRealHeatKernel t y z = gaussianHeatDensity t (y,z) :=
  (gaussianHeatDensity_eq_exp_sum t y z).symm

theorem log_heat_normalizer_exp {q : ℕ} {t : ℝ} (ht : 0 < t) :
    heatNormalizingConstant q t =
      Real.exp (-(q:ℝ)/2*(Real.log (4*Real.pi)+Real.log t)) := by
  rw [← log_heat_normalizer ht,Real.exp_log]
  unfold heatNormalizingConstant
  have := Real.pi_pos
  positivity

theorem heatNormalizer_hasDerivAt {q : ℕ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatNormalizingConstant q)
      (-(q:ℝ)/(2*t)*heatNormalizingConstant q t) t := by
  have A := ((Real.hasDerivAt_log ht.ne').const_add (Real.log (4*Real.pi))).const_mul (-(q:ℝ)/2)
  have D := A.exp
  have E : heatNormalizingConstant q =ᶠ[𝓝 t]
      fun u ↦ Real.exp (-(q:ℝ)/2*(Real.log (4*Real.pi)+Real.log u)) :=
    by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact log_heat_normalizer_exp hu
  convert D.congr_of_eventuallyEq E using 1
  rw [log_heat_normalizer_exp ht]
  ring

theorem gaussianRealHeatKernel_hasDerivAt_time {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z : HeatCoord q) :
    HasDerivAt (fun s ↦ gaussianRealHeatKernel s y z)
      (gaussianRealHeatKernel t y z * (-(q:ℝ)/(2*t)+(∑ j,(z j-y j)^2)/(4*t^2))) t := by
  let A : ℝ := ∑ j,(z j-y j)^2
  have d := (hasDerivAt_id t).const_mul (4:ℝ)
  have H := (hasDerivAt_const t (-A)).div d (by positivity)
  convert (heatNormalizer_hasDerivAt (q := q) ht).mul H.exp using 1
  dsimp only [gaussianRealHeatKernel,A]
  field_simp [ht.ne']
  ring

theorem gaussianRealHeatKernel_hasDerivAt_update {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z : HeatCoord q) (j : Fin q) :
    HasDerivAt (fun u ↦ gaussianRealHeatKernel t y (Function.update z j u))
      (-(z j-y j)/(2*t)*gaussianRealHeatKernel t y z) (z j) := by
  have hp : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have D := gaussianHeatDensity_hasDerivAt_target hp.ne' y z j
  simp_rw [← gaussianRealHeatKernel_agrees,Real.coe_toNNReal t ht.le] at D
  exact D

theorem gaussianRealHeatKernel_hasDerivAt_second {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z : HeatCoord q) (j : Fin q) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ gaussianRealHeatKernel t y (Function.update z j v)) u)
      (gaussianRealHeatKernel t y z * ((z j-y j)^2/(4*t^2)-1/(2*t))) (z j) := by
  classical
  have HD (u : ℝ) : deriv (fun v ↦ gaussianRealHeatKernel t y (Function.update z j v)) u =
      -(u-y j)/(2*t)*gaussianRealHeatKernel t y (Function.update z j u) := by
    simpa only [Function.update_idem,Function.update_self] using
      (gaussianRealHeatKernel_hasDerivAt_update ht y (Function.update z j u) j).deriv
  simp_rw [HD]
  have D := (((hasDerivAt_id (z j)).sub_const (y j)).neg.div_const (2*t)).mul
    (gaussianRealHeatKernel_hasDerivAt_update ht y z j)
  rw [Function.update_eq_self] at D
  convert D using 1
  field_simp [ht.ne']
  ring

theorem gaussianRealHeatKernel_classical_heat {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z : HeatCoord q) :
    deriv (fun s ↦ gaussianRealHeatKernel s y z) t =
      ∑ j, deriv (fun u ↦ deriv (fun v ↦ gaussianRealHeatKernel t y (Function.update z j v)) u) (z j) := by
  rw [(gaussianRealHeatKernel_hasDerivAt_time ht y z).deriv]
  simp_rw [(gaussianRealHeatKernel_hasDerivAt_second ht y z _).deriv]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms gaussianRealHeatKernel_hasDerivAt_time
#print axioms gaussianRealHeatKernel_hasDerivAt_second
#print axioms gaussianRealHeatKernel_classical_heat
end
end WassersteinHarmonicMapUniqueness
