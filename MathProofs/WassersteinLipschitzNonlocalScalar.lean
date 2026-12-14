import MathProofs.WassersteinBoundedLipschitzExtension
import MathProofs.WassersteinSobolevGraphDensity

/-! On a bounded Lipschitz source the manuscript's normalized
nonlocal scalar pairing uses only actual interior weak gradients.
Global extension is constructed, not a hypothesis. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem lmtv_scalar_nonlocal_congr {Ω : Set E} {f g u v : E → ℝ}
    (ef : f =ᵐ[(ℒ).restrict Ω] u) (eg : g =ᵐ[(ℒ).restrict Ω] v) (t : ℝ) :
    lmtvScalarApprox Ω t f g = lmtvScalarApprox Ω t u v := by
  unfold lmtvScalarApprox
  congr 1
  apply integral_congr_ae
  filter_upwards [ef,eg] with x hx hy
  apply integral_congr_ae
  have le : (ℒ).restrict (Ω ∩ Metric.closedBall x t) ≤ (ℒ).restrict Ω :=
    Measure.restrict_mono_set _ inter_subset_left
  filter_upwards [ae_mono le ef,ae_mono le eg] with y y₁ y₂
  simp only [hx,hy,y₁,y₂]

theorem lmtv_scalar_limit_of_lipschitz_weak {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f g : E → ℝ} {G H : E → E}
    (mf : MemLp f 2 ℒ) (mg : MemLp g 2 ℒ) (mG : MemLp G 2 ℒ) (mH : MemLp H 2 ℒ)
    (wf : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    (wg : ∀ z : E, weakDirectionalDerivative ℒ Ω z g (directionGrad H z)) :
    Tendsto (fun t : ℝ ↦ lmtvScalarApprox Ω t f g)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, inner ℝ (G x) (H x))) := by
  obtain ⟨F,hF,hG⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mf mG wf
  obtain ⟨J,hJ,hH⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mg mH wg
  have Gi := (Lp.memLp F.val.2).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have Hi := (Lp.memLp J.val.2).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have L := lmtv_scalar_nonlocal_limit_of_global_weak (Nat.succ_pos d) oΩ
    (Lp.stronglyMeasurable F.val.1).measurable (Lp.stronglyMeasurable J.val.1).measurable
    (Lp.memLp F.val.1) (Lp.memLp J.val.1)
    (Lp.stronglyMeasurable F.val.2).measurable (Lp.stronglyMeasurable J.val.2).measurable
    Gi Hi (dirichletGraph_actual_weak_gradient F) (dirichletGraph_actual_weak_gradient J)
  have A : (∫ x in Ω, inner ℝ (F.val.2 x) (J.val.2 x)) = ∫ x in Ω, inner ℝ (G x) (H x) := by
    apply integral_congr_ae
    filter_upwards [hG,hH] with x hx hy
    simp only [hx,hy]
  rw [A] at L
  exact L.congr (fun t ↦ lmtv_scalar_nonlocal_congr hF hJ t)

#print axioms lmtv_scalar_nonlocal_congr
#print axioms lmtv_scalar_limit_of_lipschitz_weak
end
end WassersteinHarmonicMapUniqueness
