import MathProofs.WassersteinEuclideanWeakPoisson
import MathProofs.WassersteinHarmonicMapUniqueness

/-! Exact transport of the competitor's projected weak derivatives
to the Euclidean disk, and the full scalar gradient rather than
only the separate coordinate weak identities. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology BigOperators InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "ℒ" => (volume : Measure E)
/-- The identification of product coordinates with the Euclidean disk. -/
def diskWeakCoordinatesToEuclidean : Coord 2 ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm

local notation "T" => diskWeakCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)

theorem diskWeak_transport_coordinate {f g : Coord 2 → ℝ} {z : Coord 2}
    (h : weakDirectionalDerivative volume D z f g) :
    weakDirectionalDerivative ℒ Ω (T z) (f ∘ (T).symm) (g ∘ (T).symm) := by
  intro ψ ps pc pp
  have ps' : ContDiff ℝ ∞ (ψ ∘ T) := ps.comp (T).contDiff
  have pc' : HasCompactSupport (ψ ∘ T) := pc.comp_homeomorph (T).toHomeomorph
  have pp' : tsupport (ψ ∘ T) ⊆ D := by
    change closure ((T).toHomeomorph ⁻¹' Function.support ψ) ⊆ (T).toHomeomorph ⁻¹' Ω
    rw [← (T).toHomeomorph.preimage_closure]
    exact preimage_mono pp
  have H := h (ψ ∘ T) ps' pc' pp'
  have A (x : Coord 2) : fderiv ℝ (ψ ∘ T) x z = fderiv ℝ ψ (T x) (T z) := by
    rw [fderiv_comp x (ps.differentiable (by simp) _) ((T).differentiableAt),
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv]
    rfl
  have mp : MeasurePreserving T (volume : Measure (Coord 2)) ℒ :=
    PiLp.volume_preserving_toLp (Fin 2)
  have L := mp.integral_comp (T).toHomeomorph.measurableEmbedding
    (fun y ↦ (f ∘ (T).symm) y * fderiv ℝ ψ y (T z))
  have R := mp.integral_comp (T).toHomeomorph.measurableEmbedding (fun y ↦ (g ∘ (T).symm) y * ψ y)
  simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] at L R
  change (∫ y : E, f ((T).symm y) * fderiv ℝ ψ y (T z)) =
    -(∫ y : E, g ((T).symm y)*ψ y)
  rw [← L,← R]
  simpa only [A,Function.comp_apply] using H

def diskRMSWeakGradient (G : Fin 2 → Coord 2 → ℝ) (x : E) : E :=
  T (fun i ↦ G i ((T).symm x))

theorem diskRMSWeakGradient_direction (G : Fin 2 → Coord 2 → ℝ) (x z : E) :
    directionGrad (diskRMSWeakGradient G) z x = ∑ i : Fin 2, z i * G i ((T).symm x) := by
  rw [directionGrad, real_inner_comm, PiLp.inner_apply]
  simp [diskRMSWeakGradient, diskWeakCoordinatesToEuclidean, RCLike.inner_apply, mul_comm]

theorem diskWeak_assemble {f : Coord 2 → ℝ} {G : Fin 2 → Coord 2 → ℝ}
    (mf : MemLp (f ∘ (T).symm) 2 ((ℒ).restrict Ω))
    (mg : ∀ i, MemLp (G i ∘ (T).symm) 2 ((ℒ).restrict Ω))
    (h : ∀ i, weakDirectionalDerivative volume D (Pi.single i 1) f (G i)) :
    ∀ z, weakDirectionalDerivative ℒ Ω z (f ∘ (T).symm) (directionGrad (diskRMSWeakGradient G) z) := by
  intro z ψ ps pc pp
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have EI (i : Fin 2) : T (Pi.single i (1:ℝ)) = e i := by
    rw [EuclideanSpace.basisFun_apply]
    ext j
    rfl
  have H (i : Fin 2) := diskWeak_transport_coordinate (h i) ψ ps pc pp
  simp_rw [EI] at H
  have Z : ∑ i : Fin 2, z i • e i = z := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr z
  have df (x : E) : fderiv ℝ ψ x z = ∑ i : Fin 2, z i * fderiv ℝ ψ x (e i) := by
    conv_lhs => rw [← Z]
    simp only [map_sum,map_smul,smul_eq_mul]
  have intf (i : Fin 2) : Integrable
      (fun x ↦ (f ∘ (T).symm) x * fderiv ℝ ψ x (e i)) ℒ := by
    have hcont : Continuous (fun x : E ↦ fderiv ℝ ψ x (e i)) :=
      (ps.continuous_fderiv (by simp)).clm_apply continuous_const
    have nh : MemLp (fun x : E ↦ fderiv ℝ ψ x (e i)) 2 ℒ :=
      hcont.memLp_of_hasCompactSupport (pc.fderiv_apply ℝ (e i))
    have J := mf.integrable_mul (nh.mono_measure Measure.restrict_le_self)
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp J
    intro x hx
    by_contra hc
    exact hx (by simp [fderiv_of_notMem_tsupport ℝ (fun q ↦ hc (pp q))])
  have intg (i : Fin 2) : Integrable (fun x ↦ (G i ∘ (T).symm) x * ψ x) ℒ := by
    have J := (mg i).integrable_mul ((smooth_test_l2 ps pc).mono_measure Measure.restrict_le_self)
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp J
    intro x hx
    by_contra hc
    exact hx (by simp [image_eq_zero_of_notMem_tsupport (fun q ↦ hc (pp q))])
  simp_rw [df,diskRMSWeakGradient_direction,Finset.mul_sum,Finset.sum_mul]
  simp_rw [show ∀ x i, (f ∘ (T).symm) x * (z i * fderiv ℝ ψ x (e i)) =
      z i * ((f ∘ (T).symm) x * fderiv ℝ ψ x (e i)) from fun x i ↦ by ring,
    show ∀ x i, z i * G i ((T).symm x) * ψ x = z i * ((G i ∘ (T).symm) x * ψ x) from fun x i ↦ by
      simp only [Function.comp_apply,mul_assoc]]
  rw [integral_finset_sum _ (fun i _ ↦ (intf i).const_mul _),
    integral_finset_sum _ (fun i _ ↦ (intg i).const_mul _)]
  simp_rw [integral_const_mul,H,mul_neg]
  simp

#print axioms diskWeak_transport_coordinate
#print axioms diskRMSWeakGradient_direction
#print axioms diskWeak_assemble
end
end WassersteinHarmonicMapUniqueness
