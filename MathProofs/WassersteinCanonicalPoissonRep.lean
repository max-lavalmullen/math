import MathProofs.WassersteinHarmonicKernel
import MathProofs.WassersteinGlobalPoissonLimit
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The canonical weak-lift measure supplies the exact smooth test
representation used for bounded Sobolev data. Only absolute continuity
of this same measure remains an input to that extension. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

def CanonicalWeakLiftKernel {Ω : Set E} (κ : Kernel Ω (frontier Ω)) : Prop :=
  ∀ (x : Ω) (r : C(frontier Ω,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω r v →
    (∫ z, r z ∂κ x) = v x

def ambientHarmonicFiber {Ω : Set E} (κ : Kernel Ω (frontier Ω)) (x : Ω) : Measure E :=
  (κ x).map Subtype.val

def ambientHarmonicKernel {Ω : Set E} (κ : Kernel Ω (frontier Ω)) : Kernel Ω E :=
  κ.map Subtype.val

theorem ambientHarmonicKernel_apply {Ω : Set E} (κ : Kernel Ω (frontier Ω)) (x : Ω) :
    ambientHarmonicKernel κ x = ambientHarmonicFiber κ x :=
  Kernel.map_apply κ measurable_subtype_coe x

instance {Ω : Set E} (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] :
    IsMarkovKernel (ambientHarmonicKernel κ) := by
  unfold ambientHarmonicKernel
  exact Kernel.IsMarkovKernel.map κ measurable_subtype_coe

theorem ambientHarmonicFiber_probability {Ω : Set E} (κ : Kernel Ω (frontier Ω))
    [IsMarkovKernel κ] (x : Ω) : IsProbabilityMeasure (ambientHarmonicFiber κ x) := by
  unfold ambientHarmonicFiber
  exact isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

theorem canonical_weak_lift_kernel_exists {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R) :
    ∃ κ : Kernel Ω (frontier Ω), IsMarkovKernel κ ∧ CanonicalWeakLiftKernel κ := by
  obtain ⟨_,κ,_,mk,_,rep⟩ := source_boundary_harmonic_kernel oΩ hR sub (Nat.succ_pos d)
  exact ⟨κ,mk,rep⟩

theorem canonical_weak_lift_smooth_rep {Ω : Set E} {κ : Kernel Ω (frontier Ω)}
    (rep : CanonicalWeakLiftKernel κ)
    (a : E → ℝ) (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (c : zeroDirichletGraph Ω) (v : E → ℝ)
    (cor : AmbientHarmonicCorrection (smoothAmbientGraph hs hc) c)
    (har : HarmonicOnNhd v Ω)
    (ve : v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph hs hc) c).val.1))
    (x : Ω) : v x = ∫ y, a y ∂ambientHarmonicFiber κ x := by
  let r : C(frontier Ω,ℝ) := ⟨fun p ↦ a p.val,hs.continuous.comp continuous_subtype_val⟩
  have hr : SmoothDirichletTrace Ω r v := ⟨a,hs,hc,c,fun _ ↦ rfl,cor,har,ve⟩
  rw [ambientHarmonicFiber,integral_map measurable_subtype_coe.aemeasurable
    hs.continuous.measurable.aestronglyMeasurable]
  exact (rep x r v hr).symm

theorem canonical_weak_lift_poisson_of_surface_ac {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {M : ℝ} (hM : 0 ≤ M) (bf : ∀ᵐ x ∂(ℒ).restrict Ω, ‖f x‖ ≤ M)
    {κ : Kernel Ω (frontier Ω)} [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (ac : ∀ x, ambientHarmonicFiber κ x ≪ sourceSurface Ω) :
    ∃ (w : A₀) (c : zeroDirichletGraph Ω) (v b : E → ℝ),
      (⇑w.val.1) =ᵐ[(ℒ).restrict Ω] f ∧ (⇑w.val.2) =ᵐ[(ℒ).restrict Ω] G ∧
      AmbientHarmonicCorrection w c ∧ HarmonicOnNhd v Ω ∧
      v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift w c).val.1) ∧
      Measurable b ∧ (∀ᵐ x ∂sourceSurface Ω, ‖b x‖ ≤ M) ∧
      (∀ x : Ω, v x = ∫ y, b y ∂ambientHarmonicFiber κ x) ∧
      (∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω)),
        frontier Ω ⊆ (⋃ j ∈ (s : Set (frontier Ω)), (p j).patch) ∧
        ∀ j ∈ s, ∃ q : Lp ℝ 2 (volume.restrict (p j).B),
          (fun x ↦ b ((p j).A (x,(p j).g x))) =ᵐ[volume.restrict (p j).B] (⇑q) ∧
          ChartStripTrace (p j).T (fun z ↦ f ((p j).A (z.1,z.2+(p j).g z.1))) q) := by
  have fin (x : Ω) : IsFiniteMeasure (ambientHarmonicFiber κ x) := by
    letI := ambientHarmonicFiber_probability κ x
    infer_instance
  exact weak_harmonic_poisson_representation_from_smooth_data oΩ bΩ ch hR sub mf mg weak hM bf
    (ambientHarmonicFiber κ) ac fin (canonical_weak_lift_smooth_rep rep)

#print axioms ambientHarmonicKernel_apply
#print axioms ambientHarmonicFiber_probability
#print axioms canonical_weak_lift_kernel_exists
#print axioms canonical_weak_lift_smooth_rep
#print axioms canonical_weak_lift_poisson_of_surface_ac
end
end WassersteinHarmonicMapUniqueness
