import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Smooth cutoffs of a bounded open source, with controlled derivative
supported in the actual metric collar. Convolution preserves the
Lipschitz constant by positivity and unit mass of the kernel. -/
open MeasureTheory MeasureTheory.Measure Set Filter Metric ContinuousLinearMap Function
open scoped ENNReal NNReal ContDiff Topology Convolution
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1100000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem normed_bump_convolution_lipschitz {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (φ : ContDiffBump (0:E)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LipschitzWith K (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  let m := φ.normed μ
  let a (x t : E) := m t * f (x-t)
  have hm : LocallyIntegrable m μ := (φ.continuous_normed (μ:=μ)).locallyIntegrable
  have hc : HasCompactSupport m := φ.hasCompactSupport_normed
  have J (x : E) : Integrable (a x) μ := by
    have H := hc.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hm hf.continuous x
    simpa only [ConvolutionExistsAt,lsmul_apply,smul_eq_mul] using H
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  change ‖(∫ t,a x t ∂μ) - (∫ t,a y t ∂μ)‖ ≤ (K:ℝ)*dist x y
  rw [← integral_sub (J x) (J y)]
  have I : Integrable m μ := φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  let C := (K:ℝ)*dist x y
  have h : (∫ t, ‖a x t - a y t‖ ∂μ) ≤ ∫ t, m t*C ∂μ := by
    apply integral_mono ((J x).sub (J y)).norm (I.mul_const C)
    intro t
    change ‖m t*f (x-t)-m t*f (y-t)‖ ≤ m t*C
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (φ.nonneg_normed t)]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
    have q := hf.dist_le_mul (x-t) (y-t)
    rw [dist_sub_right,dist_eq_norm] at q
    exact q
  refine (norm_integral_le_integral_norm _).trans (h.trans_eq ?_)
  rw [integral_mul_const,φ.integral_normed,one_mul]

theorem bounded_open_smooth_distance_cutoff {U : Set E} (oU : IsOpen U)
    (bU : Bornology.IsBounded U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, 4*δ ≤ infDist x Uᶜ → χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ δ⁻¹) ∧
      (∀ x, 4*δ < infDist x Uᶜ → fderiv ℝ χ x = 0) := by
  let μ : Measure E := Measure.addHaar
  let s (x : E) := infDist x Uᶜ
  let K : ℝ≥0 := ⟨δ⁻¹,inv_nonneg.mpr hδ.le⟩
  let g (x : E) := min (max ((s x-2*δ)/δ) 0) 1
  have sl : LipschitzWith 1 s := lipschitz_infDist_pt Uᶜ
  have gl₀ : LipschitzWith K (fun x ↦ (s x-2*δ)/δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := sl.dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at H
    change dist ((s x-2*δ)/δ) ((s y-2*δ)/δ) ≤ δ⁻¹ * dist x y
    rw [Real.dist_eq,← sub_div,show s x-2*δ-(s y-2*δ) = s x-s y by ring,abs_div,abs_of_pos hδ]
    simpa only [div_eq_mul_inv,mul_comm] using div_le_div_of_nonneg_right H hδ.le
  have gl : LipschitzWith K g := (gl₀.max_const 0).min_const 1
  have g0 (x : E) (h : s x ≤ 2*δ) : g x = 0 := by
    have z : (s x-2*δ)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le
    simp only [g,max_eq_right z,min_eq_left zero_le_one]
  have g1 (x : E) (h : 3*δ ≤ s x) : g x = 1 := by
    have z : 1 ≤ (s x-2*δ)/δ := (le_div_iff₀ hδ).mpr (by linarith)
    exact min_eq_right (z.trans (le_max_left _ _))
  have range (x : E) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  let φ : ContDiffBump (0:E) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let m := φ.normed μ
  let χ := m ⋆[lsmul ℝ ℝ, μ] g
  have smooth : ContDiff ℝ ∞ χ := φ.hasCompactSupport_normed.contDiff_convolution_left
    _ φ.contDiff_normed gl.continuous.locallyIntegrable
  have lip : LipschitzWith K χ := normed_bump_convolution_lipschitz gl φ μ
  have up (x y : E) : s y ≤ s x+dist y x := infDist_le_infDist_add_dist
  have ez (x : E) (hx : s x < δ) : χ x = 0 := by
    have h : ∀ y ∈ ball x φ.rOut, g y = g x := by
      intro y hy
      have d : dist y x < δ := hy
      rw [g0 x (by linarith),g0 y (by linarith [up x y])]
    exact (φ.normed_convolution_eq_right (μ:=μ) h).trans (g0 x (by linarith))
  have eo (x : E) (hx : 4*δ ≤ s x) : χ x = 1 := by
    have h : ∀ y ∈ ball x φ.rOut, g y = g x := by
      intro y hy
      have d : dist y x < δ := hy
      rw [g1 x (by linarith),g1 y (by linarith [up y x,dist_comm x y])]
    exact (φ.normed_convolution_eq_right (μ:=μ) h).trans (g1 x (by linarith))
  have sup : tsupport χ ⊆ {x | δ ≤ s x} := by
    refine closure_minimal ?_ (isClosed_le continuous_const sl.continuous)
    intro x hx
    by_contra h
    exact hx (ez x (lt_of_not_ge h))
  have dom : tsupport χ ⊆ U := by
    refine sup.trans ?_
    intro x hx
    by_contra xu
    have z : s x = 0 := infDist_zero_of_mem xu
    change δ ≤ s x at hx
    linarith
  have cp : HasCompactSupport χ :=
    bU.isCompact_closure.of_isClosed_subset isClosed_closure (dom.trans subset_closure)
  refine ⟨χ,smooth,cp,dom,?_,eo, fun x ↦ norm_fderiv_le_of_lipschitz ℝ lip,?_⟩
  · intro x
    have Int : ConvolutionExistsAt m g x (lsmul ℝ ℝ) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        _ φ.continuous_normed.locallyIntegrable gl.continuous x
    constructor
    · change 0 ≤ ∫ y, m y*g (x-y) ∂μ
      exact integral_nonneg fun y ↦ mul_nonneg (φ.nonneg_normed y) (range _).1
    · have z : (m ⋆[lsmul ℝ ℝ, μ] (fun _ ↦ (1:ℝ))) x = 1 :=
        φ.normed_convolution_eq_right (fun _ _ ↦ rfl)
      rw [← z]
      exact convolution_mono_right Int
        (φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
          _ φ.continuous_normed.locallyIntegrable continuous_const x)
        φ.nonneg_normed (fun y ↦ (range y).2)
  · intro x hx
    have lt : {y | 4*δ < s y} ∈ 𝓝 x := (isOpen_lt continuous_const sl.continuous).mem_nhds hx
    have eq : χ =ᶠ[𝓝 x] (fun _ ↦ (1:ℝ)) := Filter.mem_of_superset lt (fun y hy ↦ eo y hy.le)
    rw [eq.fderiv_eq]
    exact congrFun (fderiv_fun_const (𝕜:=ℝ) (E:=E) (1:ℝ)) x

#print axioms normed_bump_convolution_lipschitz
#print axioms bounded_open_smooth_distance_cutoff
end
end WassersteinHarmonicMapUniqueness
