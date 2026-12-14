import MathProofs.WassersteinGlobalSobolevTrace
import MathProofs.WassersteinBilipCollarGeometry

/-! A common pointwise surface trace obtained from smooth
approximants agrees with the intrinsic scalar strip trace in every
two-sided plaque with a Lipschitz face projection. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1250000
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)

theorem surface_ae_on_bilip_plaque {Ω : Set E} (p : InwardBoundaryPlaque Ω)
    (pr : HasLipschitzFaceProjection p)
    (out : ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω)
    {Q : E → Prop} (h : ∀ᵐ x ∂sourceSurface Ω, Q x) :
    ∀ᵐ x ∂(volume : Measure X).restrict p.B, Q (p.A (x,p.g x)) :=
  (surface_ae_eq_on_bilip_plaque p pr out (a:=Q) (b:=fun _ ↦ True)
    (h.mono fun _ hx ↦ propext ⟨fun _ ↦ trivial,fun _ ↦ hx⟩)).mono fun _ hx ↦ hx.mpr trivial

theorem bilip_two_sided_plaque_base_bounded {Ω : Set E} (bΩ : Bornology.IsBounded Ω)
    (p : InwardBoundaryPlaque Ω) (pr : HasLipschitzFaceProjection p)
    (out : ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) :
    Bornology.IsBounded p.B := by
  obtain ⟨L,lp⟩ := pr
  apply (lp.isBounded_image (bΩ.closure.subset frontier_subset_closure)).subset
  intro x hx
  refine ⟨p.A (x,p.g x),two_sided_boundary_plaque_patch_subset_frontier p out ⟨x,hx,rfl⟩,?_⟩
  change (p.A.symm (p.A (x,p.g x))).1 = x
  rw [p.A.symm_apply_apply]

theorem bounded_weak_sobolev_trace_all_bilip_plaques {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {M : ℝ} (hM : 0 ≤ M) (bf : ∀ᵐ x ∂(ℒ).restrict Ω, ‖f x‖ ≤ M) :
    ∃ b : E → ℝ, Measurable b ∧ ∀ p : InwardBoundaryPlaque Ω, HasLipschitzFaceProjection p →
      (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) →
      ∃ v : Lp ℝ 2 ((volume : Measure X).restrict p.B),
        (fun x ↦ b (p.A (x,p.g x))) =ᵐ[(volume : Measure X).restrict p.B] (⇑v) ∧
        ChartStripTrace p.T (fun z ↦ f (p.A (z.1,z.2+p.g z.1))) v := by
  obtain ⟨w,a,hs,hc,_,_,k,b,ew,_,bd,L,_,hk,mb,_,pointwise,_⟩ :=
    bounded_weak_global_sobolev_trace oΩ bΩ ch mf mg weak hM bf
  refine ⟨b,mb,?_⟩
  intro p pr out
  let ρ := (volume : Measure X).restrict p.B
  letI : IsFiniteMeasure ρ := ⟨by
    change (volume : Measure X).restrict p.B univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (bilip_two_sided_plaque_base_bounded bΩ p pr out).measure_lt_top⟩
  let Xf (x : X) := p.A (x,p.g x)
  have fM : Measurable Xf := p.lip.continuous.measurable
  obtain ⟨v,m,_,LpLim,tr,_⟩ :=
    ambient_smooth_sequence_chart_trace_local oΩ w ew bf hs hc bd L
      p.preserving p.line p.mg p.mB p.Tpos p.inside
  have sL : TendstoInMeasure ρ (fun n ↦ a n ∘ Xf) atTop (⇑v) := by
    apply TendstoInMeasure.congr_left _ (tendstoInMeasure_of_tendsto_Lp LpLim)
    intro n
    exact (m n).coeFn_toLp
  have pw := surface_ae_on_bilip_plaque p pr out pointwise
  have L₂ : TendstoInMeasure ρ (fun n ↦ a (k n) ∘ Xf) atTop (b ∘ Xf) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hs (k n)).continuous.measurable.comp fM).aestronglyMeasurable) pw
  exact ⟨v,tendstoInMeasure_ae_unique L₂ (sL.comp hk.tendsto_atTop),tr⟩

#print axioms surface_ae_on_bilip_plaque
#print axioms bilip_two_sided_plaque_base_bounded
#print axioms bounded_weak_sobolev_trace_all_bilip_plaques
end
end WassersteinHarmonicMapUniqueness
