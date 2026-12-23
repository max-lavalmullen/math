import MathProofs.WassersteinAmbientGraphTrace
import MathProofs.WassersteinVerticalTraceLocality
import MathProofs.WassersteinJointSobolevDensity

/-! An ambient Sobolev state that vanishes on the exterior side of a
boundary graph has zero interior trace. We identify the two traces
from one common smooth approximation, rather than comparing possibly
unrelated pointwise representatives at the graph. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 650000
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem ambient_graph_zero_trace_of_reflected_zero (a : zeroDirichletGraph (Set.univ : Set E))
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    {s : ℝ} (hs : 0 < s)
    (zero_outside : ∀ᵐ z ∂(ν).restrict (B ×ˢ Ioc 0 s), a.val.1 (A (z.1,g z.1-z.2)) = 0) :
    ∀ᵐ x ∂μ.restrict B, ∃ v : ℝ → ℝ, ContinuousOn v (Ici 0) ∧ v 0 = 0 ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), a.val.1 (A (x,t+g x)) = v t := by
  let R (z : X × ℝ) := (z.1,-z.2)
  have hR : MeasurePreserving R ν ν :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  let C := A ∘ R
  have hC : MeasurePreserving C ν ℒ := hA.comp hR
  have lc (x : X) (t : ℝ) : C (x,t) = C (x,0) + t • (-e) := by
    change A (x,-t) = A (x,-0)+t • (-e)
    rw [neg_zero,line x (-t),neg_smul,smul_neg]
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (show
    a.val ∈ closure (smoothScalarGradientGraph (Set.univ : Set E) : Set (Lp ℝ 2 ℒ × Lp E 2 ℒ)) from a.property)
  choose f fs fc fΩ fe using hu
  have H := lim.congr fe
  obtain ⟨b,bm,bl,be⟩ := ambient_graph_chart_trace_of_smooth_sequence a fs fc H hA line hg hB
  obtain ⟨c,cm,cl,ce⟩ := ambient_graph_chart_trace_of_smooth_sequence a fs fc H hC lc hg.neg hB
  have bEq (n : ℕ) : (bm n).toLp (fun x ↦ f n (A (x,g x))) =
      (cm n).toLp (fun x ↦ f n (C (x,-g x))) := by
    apply Lp.ext
    filter_upwards [(bm n).coeFn_toLp,(cm n).coeFn_toLp] with x bx cx
    rw [bx,cx]
    change f n (A (x,g x)) = f n (A (x,-(-g x)))
    rw [neg_neg]
  have bc : b = c := tendsto_nhds_unique (bl.congr bEq) cl
  rw [← Measure.prod_restrict] at zero_outside
  have out := ae_ae_of_ae_prod zero_outside
  filter_upwards [be,ce,out] with x hi ho hx
  let v (t : ℝ) := b x + (∫ u in 0..t, inner ℝ (a.val.2 (A (x,u+g x))) e)
  let w (t : ℝ) := c x + (∫ u in 0..t, inner ℝ (a.val.2 (C (x,u+(-g x)))) (-e))
  change ContinuousOn v (Ici 0) ∧ v 0 = b x ∧ _ at hi
  change ContinuousOn w (Ici 0) ∧ w 0 = c x ∧ _ at ho
  have hZ : w =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 s)] (fun _ ↦ 0) := by
    have sub : Ioc 0 s ⊆ Ici (0:ℝ) := fun _ h ↦ h.1.le
    filter_upwards [ae_mono (Measure.restrict_mono_set _ sub) ho.2.2,hx] with t ht ez
    change a.val.1 (C (x,t + -g x)) = w t at ht
    rw [← ht]
    change a.val.1 (A (x,-(t + -g x))) = 0
    rw [show -(t + -g x) = g x-t by ring]
    exact ez
  have wc : w 0 = 0 :=
    vertical_continuous_trace_local hs (ho.1.mono (fun _ ht ↦ ht.1)) continuousOn_const hZ
  refine ⟨v,hi.1,?_,hi.2.2⟩
  exact hi.2.1.trans ((congrArg (fun y : Lp ℝ 2 (μ.restrict B) ↦ y x) bc).trans (ho.2.1.symm.trans wc))

#print axioms ambient_graph_zero_trace_of_reflected_zero
end
end WassersteinHarmonicMapUniqueness
