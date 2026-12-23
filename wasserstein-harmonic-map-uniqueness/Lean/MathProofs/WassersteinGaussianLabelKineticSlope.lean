import MathProofs.WassersteinGaussianLabelSlope
import MathProofs.WassersteinGaussianLabelJointSlope
import MathProofs.WassersteinObservationKinetic

/-! The manuscript's actual real-time pointwise slope and kinetic defect,
using the same velocities, the same fiber laws, and the same heat time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatSourceCoordinateDefect {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    (v : Phase d q → Coord q) (j : Fin q) (x : Coord d) (t : ℝ) : ℝ :=
  (∫ y,(v (x,y) j)^2 ∂κ x) -
    ∫ z,(realHeatSourceFlux κ v j x t z)^2 / realHeatDensity (κ x) t z

theorem realHeatSourceCoordinateDefect_measurable {d q : ℕ}
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    {v : Phase d q → Coord q} (mv : Measurable v) (j : Fin q) :
    Measurable (fun p : Coord d × ℝ ↦ realHeatSourceCoordinateDefect κ v j p.1 p.2) := by
  have m : Measurable (fun x : Coord d ↦ ∫ y, (v (x,y) j)^2 ∂κ x) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ)
      (f:=fun x y ↦ (v (x,y) j)^2)
      (((measurable_pi_apply j).comp mv).pow_const 2).stronglyMeasurable).measurable
  have mf := realHeatSourceFlux_measurable κ mv j
  have mR := (realHeatDensity_joint_measurable κ).1
  have mG :=
    (((mf.pow_const 2).div mR).stronglyMeasurable.integral_prod_right'
      (ν:=(volume : Measure (Coord q)))).measurable
  exact (m.comp measurable_fst).sub mG

theorem realHeatSourceCoordinateDefect_agrees {d q : ℕ}
    (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ]
    (v : Phase d q → Coord q) (j : Fin q) (x : Coord d) {t : ℝ} (ht : 0 < t) :
    let k := gaussianHeatObservation (q:=q) (Real.toNNReal t) (Real.toNNReal_pos.mpr ht).ne'
    realHeatSourceCoordinateDefect κ v j x t =
      (∫ y,(v (x,y) j)^2 ∂κ x) - ∫ z,(observationFlux k (κ x) (fun y ↦ v (x,y) j) z)^2 /
        observationDensity k (κ x) z := by
  dsimp only [realHeatSourceCoordinateDefect]
  simp_rw [realHeatDensity_eq_observation (κ x) ht]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    have E : realHeatSourceFlux κ v j x t z =
        observationFlux (gaussianHeatObservation (Real.toNNReal t)
          (Real.toNNReal_pos.mpr ht).ne') (κ x) (fun y ↦ v (x,y) j) z := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by
        change gaussianRealHeatKernel t y z * v (x,y) j =
          gaussianHeatDensity (Real.toNNReal t) (y,z) * v (x,y) j
        rw [← gaussianRealHeatKernel_agrees, Real.coe_toNNReal _ ht.le]
    simp only [E]


theorem gaussianCoordinateDefect_nonneg_le {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (Coord q)) [IsProbabilityMeasure μ]
    {f : Coord q → ℝ} (hf : Measurable f) (h2 : MemLp f 2 μ) :
    let k := gaussianHeatObservation (q:=q) s hs
    let e := ∫ y,f y^2 ∂μ
    let d := e - ∫ z,(observationFlux k μ f z)^2 / observationDensity k μ z
    0 ≤ d ∧ d ≤ e := by
  intro k e d
  refine ⟨?_,?_⟩
  · dsimp only [d,e]
    rw [observation_kinetic_defect _ μ hf h2 (gaussianMass_positive hs μ)]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · dsimp only [d]
    exact sub_le_self _ (integral_nonneg fun z ↦ div_nonneg (sq_nonneg _) (gaussianMass_positive hs μ z).le)

theorem realHeatSourceLabelPairing_sq_le {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (v : Fin d → Phase d q → Coord q) (i : Fin d) (x : Coord d) {t : ℝ} (ht : 0 < t)
    (mv : Measurable (v i)) (iv : ∀ j, Integrable (fun y ↦ v i (x,y) j) (μ x))
    (ivM : ∀ j, MemLp (fun y ↦ v i (x,y) j) 2 (equalMixture (μ x) (ν x)))
    {R : ℝ} (hM : ∀ᵐ y ∂equalMixture (μ x) (ν x), heatNormSq y ≤ R) :
    (realHeatSourceLabelPairing μ ν (v i) x t)^2 ≤
      realHeatLabelDissipation (μ x) (ν x) t *
      (∑ j : Fin q, realHeatSourceCoordinateDefect (equalKernel μ ν) (v i) j x t) := by
  let s := Real.toNNReal t
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let k := gaussianHeatObservation (q:=q) s hs
  let M := equalMixture (μ x) (ν x)
  let l := mixtureLabel (μ x) (ν x)
  have V (j : Fin q) : Measurable (fun y ↦ v i (x,y) j) :=
    (measurable_pi_apply j).comp (mv.comp (measurable_const.prodMk measurable_id))
  have W := gaussianActualLabel_sourceSlope_sq hs (μ x) (ν x) V iv ivM hM
  have hr (z) : realHeatDensity M t z = observationDensity k M z :=
    realHeatDensity_eq_observation M ht z
  have hh : realHeatLabelRatio (μ x) (ν x) t = observationPredictor k M l := by
    funext z
    rw [gaussianActualLabel_posterior hs (μ x) (ν x)]
    change (1/2:ℝ)*realHeatDensity (μ x) t z / realHeatDensity M t z = _
    rw [hr,realHeatDensity_eq_observation (μ x) ht]
  rw [realHeatSourceLabelPairing_agrees μ ν v i x ht]
  simp_rw [realHeatSourceCoordinateDefect_agrees _ _ _ _ ht, equalKernel_apply]
  unfold realHeatLabelDissipation gaussianSourceLabelFluxPairing
  simp_rw [show equalMixture (μ x) (ν x) = M from rfl, hr, hh]
  simp_rw [mul_assoc, integral_const_mul, ← Finset.mul_sum]
  exact W

#print axioms realHeatSourceCoordinateDefect_measurable
#print axioms gaussianCoordinateDefect_nonneg_le
#print axioms realHeatSourceLabelPairing_sq_le
end
end WassersteinHarmonicMapUniqueness
