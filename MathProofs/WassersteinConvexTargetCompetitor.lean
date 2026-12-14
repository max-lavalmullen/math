import MathProofs.WassersteinTargetMollifier
import MathProofs.WassersteinTransportedActionLimit
import MathProofs.WassersteinSmoothTargetAdmissible
import Mathlib.Analysis.SpecificLimits.Basic

/-! The compact-target projection is an actual admissible competitor
with no increase of the kinetic action. Its smooth approximants need not
fix the trace: the limiting retraction does. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem convex_coordinate_retraction_family {q : ℕ} {D : Set (Coord q)}
    (hn : D.Nonempty) (hc : IsCompact D) (hD : Convex ℝ D) :
    ∃ P : Coord q → Coord q, Continuous P ∧ (∀ y, P y ∈ D) ∧ (∀ y ∈ D, P y = y) ∧
      ∀ ε > (0 : ℝ), ∃ Q : Coord q → Coord q, ContDiff ℝ ∞ Q ∧
        (∃ M : ℝ, ∀ y, ‖fderiv ℝ Q y‖ ≤ M) ∧
        (∀ y w, (∑ j : Fin q,(fderiv ℝ Q y w j)^2) ≤ ∑ j : Fin q,(w j)^2) ∧
        (∀ y, ‖(euclideanCoordinates q).symm (Q y-P y)‖ ≤ ε) := by
  let A := euclideanCoordinates q
  let C := A ⁻¹' D
  have e : C = A.symm '' D := by
    ext z
    constructor
    · intro h
      exact ⟨A z,h,A.symm_apply_apply z⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [C] using hy
  have cc : IsCompact C := e ▸ hc.image A.symm.continuous
  have nn : C.Nonempty := e ▸ hn.image A.symm
  have cv : Convex ℝ C := hD.linear_preimage A.toLinearMap
  let U := convexTargetProjection nn cc.isComplete cv
  let P := euclideanTargetInCoords U
  have hU : ∀ y, U y ∈ C := convexTargetProjection_mem nn cc.isComplete cv
  have hL : LipschitzWith 1 U := convexTargetProjection_lipschitz nn cc.isComplete cv
  refine ⟨P,A.continuous.comp (hL.continuous.comp A.symm.continuous),
    (fun y ↦ hU (A.symm y)),?_,?_⟩
  · intro y hy
    have hY : A.symm y ∈ C := by simpa [C] using hy
    have E : U (A.symm y) = A.symm y := convexTargetProjection_on_set nn cc.isComplete cv hY
    change A (U (A.symm y)) = y
    rw [E,A.apply_symm_apply]
  · intro ε hε
    obtain ⟨R,hR,hRange,hLip,hErr,_⟩ := convex_target_smooth_approx cv cc.isClosed hU hL hε
    let Q := euclideanTargetInCoords R
    have hQ : ContDiff ℝ ∞ Q :=
      A.toContinuousLinearMap.contDiff.comp (hR.comp A.symm.toContinuousLinearMap.contDiff)
    have hDiff : Differentiable ℝ R := hR.differentiable (by simp)
    obtain ⟨M,_,hM⟩ := euclideanTargetInCoords_fderiv_bound hDiff hLip
    refine ⟨Q,hQ,⟨M,hM⟩,euclideanTargetInCoords_kinetic_contraction hDiff hLip,?_⟩
    intro y
    change ‖A.symm (A (R (A.symm y))-A (U (A.symm y)))‖ ≤ ε
    rw [map_sub,A.symm_apply_apply,A.symm_apply_apply]
    exact hErr (A.symm y)

set_option maxHeartbeats 800000 in
theorem convex_target_projection_competitor {d q : ℕ} {D : Set (Coord q)}
    (hn : D.Nonempty) (hc : IsCompact D) (hD : Convex ℝ D)
    {Ω : Set (Coord d)} {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    [IsFiniteMeasure (phaseMeasure Ω κ)] {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω κ v) :
    ∃ P : Coord q → Coord q, Continuous P ∧ (∀ y, P y ∈ D) ∧ (∀ y ∈ D, P y = y) ∧
      (∀ x, (κ.map P x) Dᶜ = 0) ∧
      (∀ x, κ x Dᶜ = 0 → κ.map P x = κ x) ∧
      ∃ w : Fin d → Phase d q → Coord q, AdmissibleVelocity Ω (κ.map P) w ∧
        kineticAction Ω (κ.map P) w ≤ kineticAction Ω κ v := by
  obtain ⟨P,cP,hP,fixP,F⟩ := convex_coordinate_retraction_family hn hc hD
  refine ⟨P,cP,hP,fixP,?_,?_,?_⟩
  · intro x
    rw [Kernel.map_apply _ cP.measurable,Measure.map_apply cP.measurable hc.isClosed.measurableSet.compl]
    have E : P ⁻¹' Dᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hy (hP y)
    rw [E,measure_empty]
  · intro x hx
    rw [Kernel.map_apply _ cP.measurable]
    have E : ∀ᵐ y ∂κ x, y ∈ D := ae_iff.mpr hx
    calc
      _ = (κ x).map id := Measure.map_congr (E.mono (fun y hy ↦ fixP y hy))
      _ = _ := Measure.map_id
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose Q hQ hM hK hNear using (fun n : ℕ ↦ F (ε n) (hε n))
  have cQ (n : ℕ) := (hQ n).continuous.measurable
  let ρ := phaseMeasure Ω κ
  let Sv (n : ℕ) (z : Phase d q) := (z.1,Q n z.2)
  let S₀ (z : Phase d q) := (z.1,P z.2)
  have H (n : ℕ) : MeasurePreserving (Sv n) ρ (phaseMeasure Ω (κ.map (Q n))) :=
    ⟨measurable_fst.prodMk ((cQ n).comp measurable_snd),(phaseMeasure_map_target (cQ n)).symm⟩
  have H₀ : MeasurePreserving S₀ ρ (phaseMeasure Ω (κ.map P)) :=
    ⟨measurable_fst.prodMk (cP.measurable.comp measurable_snd),(phaseMeasure_map_target cP.measurable).symm⟩
  haveI (n : ℕ) : IsFiniteMeasure (phaseMeasure Ω (κ.map (Q n))) := by
    rw [← (H n).map_eq]; infer_instance
  haveI : IsFiniteMeasure (phaseMeasure Ω (κ.map P)) := by
    rw [← H₀.map_eq]; infer_instance
  have conv (z : Phase d q) : Tendsto (fun n ↦ Sv n z) atTop (𝓝 (S₀ z)) := by
    let A := euclideanCoordinates q
    have hQ₁ : Tendsto (fun n ↦ A.symm (Q n z.2)) atTop (𝓝 (A.symm (P z.2))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun _ ↦ norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
      intro n
      rw [← map_sub]
      exact hNear n z.2
    have hP₀ : Tendsto (fun n ↦ Q n z.2) atTop (𝓝 (P z.2)) := by
      have G := (A.continuous.continuousAt (x := A.symm (P z.2))).tendsto.comp hQ₁
      simpa only [Function.comp_apply, A.apply_symm_apply] using G
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ z.1) atTop (𝓝 z.1)).prodMk_nhds hP₀
  let action₀ := kineticAction Ω κ v
  let R := Real.sqrt (2*action₀.toReal)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have eq : ENNReal.ofReal ((1/2 : ℝ)*R^2) = action₀ := by
    rw [show R^2 = 2*action₀.toReal from Real.sq_sqrt (by positivity),
      show (1/2:ℝ)*(2*action₀.toReal) = action₀.toReal by ring, ENNReal.ofReal_toReal hv.2.1.ne]
  change ∃ w, AdmissibleVelocity Ω (κ.map P) w ∧ kineticAction Ω (κ.map P) w ≤ action₀
  rw [← eq]
  refine phase_action_closed_along_pointwise_maps H H₀ conv hR ?_
  intro n
  obtain ⟨M,hBound⟩ := hM n
  rw [eq]
  exact smooth_target_map_admissible hv (hQ n) hBound (hK n)

#print axioms convex_target_projection_competitor
end
end WassersteinHarmonicMapUniqueness
