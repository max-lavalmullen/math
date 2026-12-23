import MathProofs.WassersteinSingularDiskLaws
import MathProofs.WassersteinLocalAntipodalAction

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 850000
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "ℒ" => (volume : Measure E)
def diskCoordinatesToEuclidean : Coord 2 ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm

local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)

def SingularDiskScalarPair.coordAtom (p : SingularDiskScalarPair) (neg : Bool) (x : Coord 2) : Coord 2 :=
  signedAtom (p.u (T x)) (if neg then -p.v (T x) else p.v (T x))

theorem SingularDiskScalarPair.coordAtom_measurable (p : SingularDiskScalarPair) (neg : Bool) :
    Measurable (p.coordAtom neg) := by
  apply measurable_pi_lambda
  intro j
  cases neg <;> fin_cases j
  · exact p.ru.comp (T).continuous.measurable
  · exact p.rv.comp (T).continuous.measurable
  · exact p.ru.comp (T).continuous.measurable
  · exact (p.rv.comp (T).continuous.measurable).neg

theorem SingularDiskScalarPair.coordAtom_local_smooth (p : SingularDiskScalarPair) (neg : Bool) :
    ContDiffOn ℝ 1 (p.coordAtom neg) D := by
  have US : ContDiffOn ℝ 1 p.u Ω := fun x hx ↦ ((p.hu x hx).1.of_le (by norm_num)).contDiffWithinAt
  have VS : ContDiffOn ℝ 1 p.v Ω := fun x hx ↦ ((p.hv x hx).1.of_le (by norm_num)).contDiffWithinAt
  have A := US.comp (T).contDiff.contDiffOn (mapsTo_preimage _ _)
  have B := VS.comp (T).contDiff.contDiffOn (mapsTo_preimage _ _)
  apply contDiffOn_pi.mpr
  intro j
  cases neg <;> fin_cases j
  · exact A
  · exact B
  · exact A
  · exact B.neg

theorem coord_fderiv_eq_gradient_apply {u : E → ℝ} {x : Coord 2}
    (hu : DifferentiableAt ℝ u (T x)) (i : Fin 2) :
    fderiv ℝ (u ∘ T) x (Pi.single i 1) = gradient u (T x) i := by
  have d := hu.hasFDerivAt.comp x ((T).toContinuousLinearMap.hasFDerivAt (x := x))
  rw [d.fderiv]
  change fderiv ℝ u (T x) (T (Pi.single i 1)) = _
  have ei : T (Pi.single i (1:ℝ)) = EuclideanSpace.single i (1:ℝ) := by
    ext j
    rfl
  rw [ei, ← gradient_inner_eq_fderiv,EuclideanSpace.inner_single_right]
  simp

theorem SingularDiskScalarPair.coordAtom_density (p : SingularDiskScalarPair) (neg : Bool)
    {x : Coord 2} (hx : x ∈ D) :
    atomPathDensity (p.coordAtom neg) x = ‖gradient p.u (T x)‖^2 + ‖gradient p.v (T x)‖^2 := by
  have oD : IsOpen D := Metric.isOpen_ball.preimage (T).continuous
  have h : DifferentiableAt ℝ (p.coordAtom neg) x :=
    ((p.coordAtom_local_smooth neg x hx).contDiffAt (oD.mem_nhds hx)).differentiableAt le_rfl
  have u := (p.hu (T x) hx).1.differentiableAt (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have v := (p.hv (T x) hx).1.differentiableAt (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  unfold atomPathDensity
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H (j : Fin 2) : DifferentiableAt ℝ (fun y ↦ p.coordAtom neg y j) x :=
    (differentiableAt_pi.mp h) j
  rw [Fin.sum_univ_two,fderiv_pi H]
  simp only [ContinuousLinearMap.pi_apply]
  cases neg
  · change (fderiv ℝ (p.u ∘ T) x (Pi.single i 1))^2 +
      (fderiv ℝ (p.v ∘ T) x (Pi.single i 1))^2 =
      ‖gradient p.u (T x) i‖^2+‖gradient p.v (T x) i‖^2
    rw [coord_fderiv_eq_gradient_apply u,coord_fderiv_eq_gradient_apply v]
    simp [Real.norm_eq_abs,sq_abs]
  · change (fderiv ℝ (p.u ∘ T) x (Pi.single i 1))^2 +
      (fderiv ℝ (-(p.v ∘ T)) x (Pi.single i 1))^2 =
      ‖gradient p.u (T x) i‖^2+‖gradient p.v (T x) i‖^2
    rw [fderiv_neg,ContinuousLinearMap.neg_apply,neg_sq,coord_fderiv_eq_gradient_apply u,coord_fderiv_eq_gradient_apply v]
    simp [Real.norm_eq_abs,sq_abs]

theorem disk_coordinate_restrict_measurePreserving :
    MeasurePreserving T ((volume : Measure (Coord 2)).restrict D) ((ℒ).restrict Ω) := by
  have h : MeasurePreserving T := PiLp.volume_preserving_toLp (Fin 2)
  refine ⟨h.measurable,?_⟩
  rw [← Measure.restrict_map h.measurable Metric.isOpen_ball.measurableSet,h.map_eq]

theorem SingularDiskScalarPair.coordAtom_action_finite (p : SingularDiskScalarPair) (neg : Bool) :
    (∫⁻ x in D, ENNReal.ofReal (atomPathDensity (p.coordAtom neg) x)) < ⊤ := by
  have I :=
    (p.gu.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).add
      (p.gv.integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
  have J : Integrable (fun x : Coord 2 ↦ ‖gradient p.u (T x)‖^2 + ‖gradient p.v (T x)‖^2)
      ((volume : Measure (Coord 2)).restrict D) :=
    (disk_coordinate_restrict_measurePreserving.integrable_comp I.aestronglyMeasurable).mpr I
  rw [lintegral_congr_ae ((ae_restrict_mem
    (Metric.isOpen_ball.preimage (T).continuous).measurableSet).mono
      (fun x hx ↦ congrArg ENNReal.ofReal (p.coordAtom_density neg hx)))]
  rw [← ofReal_integral_eq_lintegral_ofReal J (ae_of_all _ (fun _ ↦ by positivity))]
  exact ENNReal.ofReal_lt_top

/-- Both actual signs have the explicit finite-action graph velocities in the
paper's kinetic formulation. Only the competitor lower bound remains. -/
theorem SingularDiskScalarPair.admissible_atom_velocity (p : SingularDiskScalarPair) (neg : Bool) :
    let a := p.coordAtom neg
    let κ := antipodalKernel a (p.coordAtom_measurable neg)
    AdmissibleVelocity D κ (atomVelocity a) ∧
      kineticAction D κ (atomVelocity a) =
        (1/2:ℝ≥0∞) * ∫⁻ x in Ω, ENNReal.ofReal (‖gradient p.u x‖^2 + ‖gradient p.v x‖^2) := by
  intro a κ
  have oD : IsOpen D := Metric.isOpen_ball.preimage (T).continuous
  have sep (x : Coord 2) (hx : x ∈ D) : a x ≠ -a x := by
    intro e
    have h := congrFun e (0:Fin 2)
    change p.u (T x) = -p.u (T x) at h
    have H : 0 < p.u (T x) := (p.positive (T x) hx).1
    linarith only [h,H]
  have ma := p.coordAtom_measurable neg
  refine ⟨atomVelocity_admissible_local oD ma (p.coordAtom_local_smooth neg) sep
    (p.coordAtom_action_finite neg),?_⟩
  change kineticAction D (antipodalKernel a ma) (atomVelocity a) = _
  rw [exact_antipodal_kineticAction_measurable oD.measurableSet ma sep]
  congr 1
  rw [lintegral_congr_ae ((ae_restrict_mem oD.measurableSet).mono
    (fun x hx ↦ congrArg ENNReal.ofReal (p.coordAtom_density neg hx)))]
  let F (x : E) := ENNReal.ofReal (‖gradient p.u x‖^2 + ‖gradient p.v x‖^2)
  have m : Measurable F := by
    refine ((?_ : Measurable (gradient p.u)).norm.pow_const 2 |>.add
      ((?_ : Measurable (gradient p.v)).norm.pow_const 2)).ennreal_ofReal
    all_goals
      unfold gradient
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  exact disk_coordinate_restrict_measurePreserving.lintegral_comp m

#print axioms SingularDiskScalarPair.coordAtom_local_smooth
#print axioms coord_fderiv_eq_gradient_apply
#print axioms SingularDiskScalarPair.coordAtom_density
#print axioms disk_coordinate_restrict_measurePreserving
#print axioms SingularDiskScalarPair.coordAtom_action_finite
#print axioms SingularDiskScalarPair.admissible_atom_velocity
end
end WassersteinHarmonicMapUniqueness
