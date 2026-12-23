import MathProofs.WassersteinBoundedLipschitzExtension
import MathProofs.WassersteinVerticalTraceLocality
import MathProofs.WassersteinHarmonicLiftTrace

/-! A weak scalar state on the source has an intrinsic inward trace;
only the portion of each ray actually inside the source is used. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

def ChartStripTrace {B : Set X} (T : ℝ) (F : X × ℝ → ℝ) (b : Lp ℝ 2 (μ.restrict B)) : Prop :=
  ∀ᵐ x ∂μ.restrict B, ∃ P : ℝ → ℝ, ContinuousOn P (Icc 0 T) ∧ P 0 = b x ∧
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), F (x,t) = P t

theorem ChartStripTrace.unique {B : Set X} {F : X × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {b c : Lp ℝ 2 (μ.restrict B)} (a : ChartStripTrace T F b) (z : ChartStripTrace T F c) :
    b = c := by
  apply Lp.ext
  filter_upwards [a,z] with x ⟨P,cP,bP,p⟩ ⟨Q,cQ,cQ₀,q⟩
  rw [← bP,← cQ₀]
  apply vertical_continuous_trace_local hT cP cQ
  filter_upwards [p,q] with t h k
  exact h.symm.trans k

theorem local_lipschitz_weak_inward_trace {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    {T : ℝ} (hT : 0 < T)
    (inside : ∀ x ∈ B, ∀ t ∈ Ioc 0 T, A (x,t+g x) ∈ Ω) :
    ∃! b : Lp ℝ 2 (μ.restrict B), ChartStripTrace T (fun z ↦ f (A (z.1,z.2+g z.1))) b := by
  let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  obtain ⟨a,af,_⟩ := bounded_lipschitz_global_weak_extension oΩ bΩ ch mf mg weak
  obtain ⟨b,R,_⟩ := ambient_graph_chart_trace a hA line hg hB
  have pair : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 T), a.val.1 (H z) = f (H z) := by
    apply (ae_restrict_iff' (hB.prod measurableSet_Ioc)).2
    have p := hH.quasiMeasurePreserving.ae ((ae_restrict_iff' oΩ.measurableSet).1 af)
    filter_upwards [p] with z hz h
    exact hz (inside z.1 h.1 z.2 h.2)
  rw [← Measure.prod_restrict] at pair
  have fibers := ae_ae_of_ae_prod pair
  have result : ChartStripTrace T (fun z ↦ f (H z)) b := by
    filter_upwards [R,fibers] with x h ef
    let P (s : ℝ) := b x + (∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e)
    have i : Icc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1
    have j : Ioc (0:ℝ) T ⊆ Ici 0 := fun _ h ↦ h.1.le
    refine ⟨P,h.1.mono i,h.2.1,?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono_set _ j) h.2.2,ef] with t ht eq
    exact eq.symm.trans ht
  exact ⟨b,result,fun _ h ↦ ChartStripTrace.unique hT h result⟩

#print axioms ChartStripTrace.unique
#print axioms local_lipschitz_weak_inward_trace
end
end WassersteinHarmonicMapUniqueness
