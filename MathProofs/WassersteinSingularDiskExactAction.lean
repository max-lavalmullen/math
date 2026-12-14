import MathProofs.WassersteinSingularDiskKinetic
import MathProofs.WassersteinClassicalRMSKineticLower

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 700000
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "ℒ" => (volume : Measure E)
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)

theorem SingularDiskScalarPair.kinetic_dirichlet_exact (p : SingularDiskScalarPair) (neg : Bool) :
    let a := p.coordAtom neg
    let κ := antipodalKernel a (p.coordAtom_measurable neg)
    dirichletEnergy D κ =
      (1/2:ℝ≥0∞) * ∫⁻ x in Ω, ENNReal.ofReal (‖gradient p.u x‖^2 + ‖gradient p.v x‖^2) := by
  intro a κ
  have oD : IsOpen D := Metric.isOpen_ball.preimage (T).continuous
  have fin : (volume : Measure (Coord 2)) D < ⊤ := by
    have h := congrArg (fun ν : Measure E ↦ ν univ)
      disk_coordinate_restrict_measurePreserving.map_eq
    change Measure.map T ((volume : Measure (Coord 2)).restrict D) univ = ((ℒ).restrict Ω) univ at h
    rw [Measure.map_apply (T).continuous.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
    exact h.trans_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0:E) 1).measure_lt_top)
  have S (x : Coord 2) : κ x unitTargetSquareᶜ = 0 := by
    have u := (p.bounded (T x)).1
    have v := (p.bounded (T x)).2
    have ub : |p.u (T x)| ≤ 1 := by simpa only [abs_of_nonneg u.1] using u.2
    have vb : |if neg then -p.v (T x) else p.v (T x)| ≤ 1 := by
      cases neg <;> simp [abs_neg,abs_of_nonneg v.1,v.2]
    have B := signedAtom_in_unitSquare ub vb
    change (antipodalKernel a (p.coordAtom_measurable neg) x) unitTargetSquareᶜ = 0
    rw [antipodalKernel_apply]
    exact (antipodalLaw_supported isClosed_Icc.measurableSet B.1 B.2).2
  have P (x : Coord 2) (j : Fin 2) : coordinateRMS (κ x) j = p.coordAtom false x j := by
    change coordinateRMS (antipodalKernel a (p.coordAtom_measurable neg) x) j = _
    rw [antipodalKernel_apply,coordinateRMS_antipodalLaw]
    cases neg <;> fin_cases j <;>
      simp [a,SingularDiskScalarPair.coordAtom,signedAtom,
        abs_of_nonneg (p.bounded (T x)).1.1,abs_of_nonneg (p.bounded (T x)).2.1]
  have H := kinetic_ge_classical_rms oD fin κ (show IsCompact unitTargetSquare from isCompact_Icc)
    S (p.coordAtom_local_smooth false) P
  have o : ∀ᵐ x ∂(volume : Measure (Coord 2)).restrict D,
      ENNReal.ofReal (atomPathDensity (p.coordAtom false) x) =
        ENNReal.ofReal (atomPathDensity a x) :=
    (ae_restrict_mem oD.measurableSet).mono fun x hx ↦
      congrArg ENNReal.ofReal ((p.coordAtom_density false hx).trans (p.coordAtom_density neg hx).symm)
  rw [lintegral_congr_ae o] at H
  have V := p.admissible_atom_velocity neg
  have sep (x : Coord 2) (hx : x ∈ D) : a x ≠ -a x := by
    intro e
    have h := congrFun e (0:Fin 2)
    change p.u (T x) = -p.u (T x) at h
    have H : 0 < p.u (T x) := (p.positive (T x) hx).1
    linarith only [h,H]
  have VA := exact_antipodal_kineticAction_measurable oD.measurableSet (p.coordAtom_measurable neg) sep
  apply le_antisymm ((dirichletEnergy_le_action V.1).trans_eq V.2)
  exact (V.2.symm.trans VA).le.trans H

#print axioms SingularDiskScalarPair.kinetic_dirichlet_exact
end
end WassersteinHarmonicMapUniqueness
