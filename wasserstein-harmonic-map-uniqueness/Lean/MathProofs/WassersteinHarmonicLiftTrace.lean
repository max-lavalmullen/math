import MathProofs.WassersteinAmbientGraphTrace
import MathProofs.WassersteinVerticalDirichletTrace

/-! Adding an actual zero-Dirichlet correction preserves the
boundary value along the genuine graph chart slices. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem zeroDirichletGraph_mono {Ω D : Set E} (h : Ω ⊆ D) :
    zeroDirichletGraph Ω ≤ zeroDirichletGraph D := by
  apply Submodule.topologicalClosure_mono
  intro a ha
  rcases ha with ⟨f,hf,hc,ht,e⟩
  exact ⟨f,hf,hc,ht.trans h,e⟩

def ambientCorrectedLift {Ω : Set E}
    (u : zeroDirichletGraph (Set.univ : Set E)) (a : zeroDirichletGraph Ω) :
    zeroDirichletGraph (Set.univ : Set E) :=
  u + ⟨a.val, zeroDirichletGraph_mono (subset_univ Ω) a.property⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

def ChartInwardScalarTrace {B : Set X} (F : X × ℝ → ℝ) (b : Lp ℝ 2 (μ.restrict B)) : Prop :=
  ∀ᵐ x ∂μ.restrict B, ∃ P : ℝ → ℝ, ContinuousOn P (Ici 0) ∧ P 0 = b x ∧
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0), F (x,t) = P t

theorem ChartInwardScalarTrace.unique {B : Set X} {F : X × ℝ → ℝ} {a b : Lp ℝ 2 (μ.restrict B)}
    (ha : ChartInwardScalarTrace F a) (hb : ChartInwardScalarTrace F b) : a = b := by
  apply Lp.ext
  filter_upwards [ha,hb] with x ⟨P,cP,zP,p⟩ ⟨Q,cQ,zQ,q⟩
  rw [← zP,← zQ]
  apply vertical_continuous_trace_unique cP cQ
  filter_upwards [p,q] with t hp hq
  exact hp.symm.trans hq

theorem corrected_lift_preserves_chart_trace {Ω : Set E}
    (u : zeroDirichletGraph (Set.univ : Set E)) (a : zeroDirichletGraph Ω)
    {A : X × ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    {g : X → ℝ} (hg : Measurable g) {B : Set X} (hB : MeasurableSet B)
    (bd : ∀ x ∈ B, A (x,g x) ∉ Ω) :
    ∃! b : Lp ℝ 2 (μ.restrict B),
      ChartInwardScalarTrace (fun z ↦ u.val.1 (A (z.1,z.2+g z.1))) b ∧
      ChartInwardScalarTrace (fun z ↦ (ambientCorrectedLift u a).val.1 (A (z.1,z.2+g z.1))) b := by
  let H := fun z : X × ℝ ↦ A (z.1,z.2+g z.1)
  have hH : MeasurePreserving H ν ℒ := hA.comp (graphShear_measurePreserving μ hg)
  obtain ⟨b,hU,_⟩ := ambient_graph_chart_trace u hA line hg hB
  have hZ := (dirichlet_graph_chart_zero_trace a hA line hg hB bd (T := 1) (by norm_num)).2
  have hS₀ : ∀ᵐ z ∂ν, (ambientCorrectedLift u a).val.1 (H z) =
      u.val.1 (H z)+a.val.1 (H z) := by
    have ev := hH.quasiMeasurePreserving.ae (Lp.coeFn_add u.val.1 a.val.1)
    filter_upwards [ev] with z h
    exact h
  have hS := ae_mono (Measure.restrict_le_self (s := B)) (ae_ae_of_ae_prod hS₀)
  have hu : ChartInwardScalarTrace (fun z ↦ u.val.1 (H z)) b := by
    filter_upwards [hU] with x h
    exact ⟨_,h⟩
  have hw : ChartInwardScalarTrace (fun z ↦ (ambientCorrectedLift u a).val.1 (H z)) b := by
    filter_upwards [hu,hZ,hS] with x ⟨P,hP,zP,EP⟩ ⟨cQ,zQ,EQ⟩ S
    let Q (s : ℝ) := ∫ t in 0..s, inner ℝ (a.val.2 (H (x,t))) e
    refine ⟨fun t ↦ P t+Q t,hP.add cQ,?_,?_⟩
    · change P 0 + Q 0 = b x
      simp [zP,Q]
    · filter_upwards [EP,EQ,ae_mono Measure.restrict_le_self S] with t hp hq hs
      change (ambientCorrectedLift u a).val.1 (H (x,t)) = P t + Q t
      exact hs.trans (congrArg₂ (·+·) hp hq)
  exact ⟨b,⟨hu,hw⟩,fun _ h ↦ h.1.unique hu⟩

#print axioms zeroDirichletGraph_mono
#print axioms corrected_lift_preserves_chart_trace
end
end WassersteinHarmonicMapUniqueness
