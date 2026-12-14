import MathProofs.WassersteinGaussianHeatDefectEstimate
import MathProofs.WassersteinSmoothPlateau

/-! The constant-time local estimate of the manuscript, for the true
heat-density flux quotient and an interior kinetic minimizer. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def exactHeatDefect {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) (u : HeatCoord q → ℝ) : ℝ :=
  (∫ y, (u y)^2 ∂μ) -
    ∫ z, (observationFlux (gaussianHeatObservation s hs) μ u z)^2 /
      observationDensity (gaussianHeatObservation s hs) μ z

theorem exactHeatDefect_eq_predictor {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] (u : HeatCoord q → ℝ) :
    exactHeatDefect hs μ u = (∫ y,(u y)^2 ∂μ) -
      ∫ z, (observationPredictor (gaussianHeatObservation s hs) μ u z)^2 ∂actualHeatLaw hs μ := by
  let k := gaussianHeatObservation (q:=q) s hs
  unfold exactHeatDefect
  rw [actualHeatLaw_integral]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    have hp : observationDensity k μ z ≠ 0 := (gaussianMass_positive hs μ z).ne'
    change (observationFlux k μ u z)^2/observationDensity k μ z =
      observationDensity k μ z*(observationFlux k μ u z/observationDensity k μ z)^2
    field_simp [hp]
    ring

theorem gaussianSourceFiberDefect_eq_exactHeatDefect {d q : ℕ} {b : Coord d → ℝ}
    (hb : Measurable b) (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (j : Fin q) (x : Coord d)
    (hx : 0 < b x) {s : ℝ≥0} (hs : s ≠ 0) (E : amplitudeHeatTime (b x) = s) :
    gaussianSourceFiberDefect b κ v i j x = exactHeatDefect hs (κ x) (fun y ↦ v i (x,y) j) := by
  have h : amplitudeHeatTime (b x) ≠ 0 := by rwa [E]
  calc
    _ = exactHeatDefect h (κ x) (fun y ↦ v i (x,y) j) :=
      (gaussianSourceFiberDefect_positive hb κ v i x hx j).trans
        (exactHeatDefect_eq_predictor h (κ x) _).symm
    _ = _ := by subst s; rfl

theorem gaussianHeatDefect_local_log_bound {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : IsOpen Ω) (hUopen : IsOpen U) (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {D : Set (Coord q)} (hn : D.Nonempty) (hD : IsCompact D) (cD : Convex ℝ D)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    (hκ : ∀ x, κ x Dᶜ = 0) (hMin : InteriorKineticMinimum Ω D κ)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (hvMin : kineticAction Ω κ v = dirichletEnergy Ω κ) (mv : ∀ i, Measurable (v i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, ∀ hs : s ≠ 0, (s:ℝ) ≤ 1/2 →
      (∫ x in U, ∑ i : Fin d, ∑ j : Fin q, exactHeatDefect hs (κ x) (fun y ↦ v i (x,y) j)) ≤
        C*(s:ℝ)*(1+|Real.log (s:ℝ)|) := by
  obtain ⟨f,hf,hC,hFΩ,hF,F⟩ := compact_exists_smooth_plateau hU hΩ hUΩ
  have mc : Continuous (heatNormSq (q:=q)) :=
    continuous_finset_sum _ fun j _ ↦ (continuous_apply j).pow 2
  obtain ⟨R,H⟩ := hD.bddAbove_image mc.continuousOn
  have hR : 0 ≤ max R 0 := le_max_right _ _
  have hDS (y : Coord q) (hy : y ∈ D) : heatNormSq y ≤ max R 0 :=
    (H (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  obtain ⟨C,C0,B⟩ := gaussianHeatDefect_global_from_cutoff hΩ hn hD cD hκ hMin hv hvMin mv hR hDS hf hC hFΩ hF
  refine ⟨C,C0,?_⟩
  intro s hs hS
  have sp : 0 < (s:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let b (x : Coord d) := Real.sqrt (s:ℝ)*f x
  let K (x : Coord d) := ∑ i : Fin d, ∑ j : Fin q, gaussianSourceFiberDefect b κ v i j x
  have mb : Measurable b := measurable_const.mul hf.continuous.measurable
  obtain ⟨IK,K0,L⟩ := B (s:ℝ) sp (by linarith)
  have eq (x : Coord d) (hx : x ∈ U) :
      (∑ i : Fin d, ∑ j : Fin q, exactHeatDefect hs (κ x) (fun y ↦ v i (x,y) j)) = K x := by
    have v1 := F x (subset_closure hx)
    have bx : b x = Real.sqrt (s:ℝ) := by simp [b,v1]
    have hbx : 0 < b x := by rw [bx]; exact Real.sqrt_pos.mpr sp
    have T : amplitudeHeatTime (b x) = s := by
      apply NNReal.coe_injective
      change (b x)^2 = (s:ℝ)
      rw [bx,Real.sq_sqrt sp.le]
    simp only [K]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (gaussianSourceFiberDefect_eq_exactHeatDefect mb κ v i j x hbx hs T).symm
  have EC : (∫ x in U, ∑ i : Fin d, ∑ j : Fin q,
      exactHeatDefect hs (κ x) (fun y ↦ v i (x,y) j)) = ∫ x in U, K x :=
    setIntegral_congr_fun hUopen.measurableSet eq
  rw [EC]
  exact (setIntegral_mono_set IK K0 (Eventually.of_forall (subset_closure.trans hUΩ))).trans L

#print axioms gaussianHeatDefect_local_log_bound
end
end WassersteinHarmonicMapUniqueness
