import MathProofs.WassersteinSobolevGraphDensity
import MathProofs.WassersteinPhaseObservableSobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Transport the global weak basis equations from product coordinates
to the actual Euclidean source used by the Sobolev chart theory. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 850000
variable {d q : ℕ}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => Phase d q
local notation "ℒ" => (volume : Measure E)

def phaseCoordinatesToEuclidean (d : ℕ) : Coord d ≃L[ℝ] SourceEuclidean d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm

local notation "T" => (phaseCoordinatesToEuclidean d)

theorem phase_coordinate_measurePreserving :
    MeasurePreserving (phaseCoordinatesToEuclidean d) (volume : Measure X) ℒ :=
  PiLp.volume_preserving_toLp (Fin d)

theorem phase_global_weak_of_basis {f : E → ℝ} {g : Fin d → E → ℝ}
    (mf : MemLp f 2 ℒ) (mg : ∀ i, MemLp (g i) 2 ℒ)
    (h : ∀ i, weakDirectionalDerivative ℒ Set.univ (T (Pi.single i 1)) f (g i)) :
    MemLp (fun x ↦ T (fun i ↦ g i x)) 2 ℒ ∧
      globalWeakGradient f (fun x ↦ T (fun i ↦ g i x)) := by
  refine ⟨?_,?_⟩
  · apply memLp_piLp_iff.mpr
    intro i
    exact mg i
  · intro z ψ ps pc pp
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have EI (i : Fin d) : T (Pi.single i (1:ℝ)) = e i := by
      rw [EuclideanSpace.basisFun_apply]
      ext j
      rfl
    have H (i : Fin d) := h i ψ ps pc pp
    simp_rw [EI] at H
    have Z : ∑ i : Fin d, z i • e i = z := by
      simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr z
    have df (x : E) : fderiv ℝ ψ x z = ∑ i : Fin d, z i * fderiv ℝ ψ x (e i) := by
      conv_lhs => rw [← Z]
      simp only [_root_.map_sum,map_smul,smul_eq_mul]
    have dg (x : E) : directionGrad (fun y ↦ T (fun i ↦ g i y)) z x =
        ∑ i : Fin d, z i * g i x := by
      rw [directionGrad, real_inner_comm, PiLp.inner_apply]
      simp [phaseCoordinatesToEuclidean, RCLike.inner_apply, mul_comm]
    have intf (i : Fin d) : Integrable
        (fun x ↦ f x * fderiv ℝ ψ x (e i)) ℒ := by
      have hcont : Continuous (fun x : E ↦ fderiv ℝ ψ x (e i)) :=
        (ps.continuous_fderiv (by simp)).clm_apply continuous_const
      have nh : MemLp (fun x : E ↦ fderiv ℝ ψ x (e i)) 2 ℒ :=
        hcont.memLp_of_hasCompactSupport (pc.fderiv_apply ℝ (e i))
      exact mf.integrable_mul nh
    have intg (i : Fin d) : Integrable (fun x ↦ g i x * ψ x) ℒ :=
      (mg i).integrable_mul (show MemLp ψ 2 ℒ from ps.continuous.memLp_of_hasCompactSupport pc)
    simp_rw [df,dg,Finset.mul_sum,Finset.sum_mul]
    simp_rw [show ∀ x i, f x * (z i * fderiv ℝ ψ x (e i)) =
        z i * (f x * fderiv ℝ ψ x (e i)) from fun x i ↦ by ring,
      show ∀ x i, z i * g i x * ψ x = z i * (g i x * ψ x) from fun x i ↦ by ring]
    rw [integral_finset_sum _ (fun i _ ↦ (intf i).const_mul _),
      integral_finset_sum _ (fun i _ ↦ (intg i).const_mul _)]
    simp_rw [integral_const_mul,H,mul_neg]
    simp

theorem weakDirectionalDerivative_coordinate_to_euclidean {a b : X → ℝ} (i : Fin d)
    (h : weakDirectionalDerivative volume (univ : Set X) (Pi.single i 1) a b) :
    weakDirectionalDerivative ℒ (univ : Set E) (T (Pi.single i 1)) (a ∘ (T).symm) (b ∘ (T).symm) := by
  intro ψ ps pc _
  have ps' : ContDiff ℝ ∞ (ψ ∘ T) := ps.comp (T).contDiff
  have pc' : HasCompactSupport (ψ ∘ T) := pc.comp_homeomorph (T).toHomeomorph
  have H := h (ψ ∘ T) ps' pc' (subset_univ _)
  have D (x : X) : fderiv ℝ (ψ ∘ T) x (Pi.single i 1) =
      fderiv ℝ ψ (T x) (T (Pi.single i 1)) := by
    have J := ((ps.differentiable (by simp) (T x)).hasFDerivAt.comp x
      ((T).toContinuousLinearMap.hasFDerivAt (x:=x))).fderiv
    rw [J] <;> rfl
  simp_rw [D] at H
  let L (x : E) := a ((T).symm x) * fderiv ℝ ψ x (T (Pi.single i 1))
  let R (x : E) := b ((T).symm x) * ψ x
  have mp := phase_coordinate_measurePreserving (d:=d)
  have em := (T).toHomeomorph.measurableEmbedding
  have l := mp.integral_comp em L
  have r := mp.integral_comp em R
  change (∫ x, L x ∂ℒ) = -(∫ x, R x ∂ℒ)
  rw [← l,← r]
  simpa only [L,R,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using H

theorem phase_observable_difference_euclidean_global_weakL2
    {U : Set X} {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin d → P → Y} (hv : AdmissibleVelocity U κ v) (hw : AdmissibleVelocity U η w)
    (mU : MeasurableSet U) (hU : volume U < ⊤)
    (h : PhaseSameBoundaryFunctional U κ η v w)
    {f : Y → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    let a := U.indicator (fun x ↦ (∫ y, f y ∂κ x) - ∫ y, f y ∂η x)
    let b (i : Fin d) := U.indicator (fun x ↦
      (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) - ∫ y, fderiv ℝ f y (w i (x,y)) ∂η x)
    let G (x : E) := T (fun i ↦ b i ((T).symm x))
    MemLp (a ∘ (T).symm) 2 ℒ ∧ MemLp G 2 ℒ ∧ globalWeakGradient (a ∘ (T).symm) G := by
  dsimp only
  let a := U.indicator (fun x ↦ (∫ y, f y ∂κ x) - ∫ y, f y ∂η x)
  let b (i : Fin d) := U.indicator (fun x ↦
    (∫ y, fderiv ℝ f y (v i (x,y)) ∂κ x) - ∫ y, fderiv ℝ f y (w i (x,y)) ∂η x)
  obtain ⟨ma,mb⟩ := phase_observable_difference_global_weakL2 hv hw mU hU h hf hfc
  have mp := (phase_coordinate_measurePreserving (d:=d)).symm (T).toHomeomorph.toMeasurableEquiv
  have L : MemLp (a ∘ (T).symm) 2 ℒ := ma.comp_measurePreserving mp
  have R (i : Fin d) : MemLp (b i ∘ (T).symm) 2 ℒ :=
    (mb i).1.comp_measurePreserving mp
  exact ⟨L,phase_global_weak_of_basis L R (fun i ↦
    weakDirectionalDerivative_coordinate_to_euclidean i (mb i).2)⟩

#print axioms phase_coordinate_measurePreserving
#print axioms phase_global_weak_of_basis
#print axioms weakDirectionalDerivative_coordinate_to_euclidean
#print axioms phase_observable_difference_euclidean_global_weakL2
end
end WassersteinHarmonicMapUniqueness
