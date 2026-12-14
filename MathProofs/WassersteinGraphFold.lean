import MathProofs.WassersteinGraphShear
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Reflection across a measurable graph preserves product measure.
The folded extension doubles the measure on the open epigraph. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*}
def graphEpigraph (g : X → ℝ) : Set (X × ℝ) := {z | g z.1 < z.2}
def graphReflect (g : X → ℝ) (z : X × ℝ) : X × ℝ := (z.1,-z.2+2*g z.1)
def graphFold (g : X → ℝ) (z : X × ℝ) : X × ℝ := (z.1,g z.1+|z.2-g z.1|)

theorem graphFold_lipschitz [PseudoMetricSpace X] {g : X → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K g) : LipschitzWith (max 1 (K+(1+K))) (graphFold g) := by
  have A := h.comp (LipschitzWith.prod_fst (α := X) (β := ℝ))
  have B := (LipschitzWith.prod_snd (α := X) (β := ℝ)).sub A
  have C : LipschitzWith 1 (fun t : ℝ ↦ |t|) := by
    simpa only [Real.norm_eq_abs] using (lipschitzWith_one_norm (E := ℝ))
  have D := A.add (C.comp B)
  simpa only [one_mul,mul_one,graphFold,Function.comp_def] using LipschitzWith.prod_fst.prodMk D

variable [MeasurableSpace X] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem graphReflect_preserving {g : X → ℝ} (m : Measurable g) :
    MeasurePreserving (graphReflect g) ν ν := by
  apply MeasurePreserving.skew_product (g := fun x t ↦ -t+2*g x) (MeasurePreserving.id μ)
    (measurable_snd.neg.add (measurable_const.mul (m.comp measurable_fst)))
  exact Eventually.of_forall fun x ↦ ((measurePreserving_add_right (volume : Measure ℝ) (2*g x)).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq

theorem graph_graph_is_null {g : X → ℝ} (m : Measurable g) :
    ν {z | z.2 = g z.1} = 0 := by
  have h : MeasurableSet {z : X × ℝ | z.2 = g z.1} :=
    measurableSet_eq_fun measurable_snd (m.comp measurable_fst)
  rw [measure_prod_null h]
  exact Eventually.of_forall fun x ↦ by
    change (volume : Measure ℝ) ({g x} : Set ℝ) = 0
    simp

theorem graphFold_measurable {g : X → ℝ} (m : Measurable g) :
    Measurable (graphFold g) :=
  by simpa only [graphFold,Real.norm_eq_abs] using
    measurable_fst.prodMk ((m.comp measurable_fst).add ((measurable_snd.sub (m.comp measurable_fst)).norm))

theorem graphFold_map {g : X → ℝ} (m : Measurable g) :
    (ν).map (graphFold g) = (2:ℝ≥0∞) • (ν).restrict (graphEpigraph g) := by
  let U := graphEpigraph g
  let L := {z : X × ℝ | z.2 < g z.1}
  let N := {z : X × ℝ | z.2 = g z.1}
  have hU : MeasurableSet U := measurableSet_lt (m.comp measurable_fst) measurable_snd
  have hL : MeasurableSet L := measurableSet_lt measurable_snd (m.comp measurable_fst)
  have hN : ν N = 0 := graph_graph_is_null m
  have na : ∀ᵐ z ∂ν, z ∉ N := ae_iff.mpr (by simpa only [not_not] using hN)
  ext B hB
  rw [Measure.map_apply (graphFold_measurable m) hB, Measure.smul_apply, Measure.restrict_apply hB, two_smul]
  have P : graphFold g ⁻¹' B =ᵐ[ν]
      (((B ∩ U) ∪ (graphReflect g ⁻¹' (B ∩ U))) : Set (X × ℝ)) := by
    filter_upwards [na] with z ez
    have ne : z.2 ≠ g z.1 := ez
    have eU : graphReflect g z ∈ U ↔ z ∈ L := by
      change g z.1 < -z.2+2*g z.1 ↔ z.2 < g z.1
      constructor <;> intro H <;> linarith
    apply propext
    change graphFold g z ∈ B ↔ z ∈ B ∩ U ∨ graphReflect g z ∈ B ∩ U
    rcases lt_or_gt_of_ne ne with h | h
    · have e : graphFold g z = graphReflect g z := by
        unfold graphFold graphReflect
        rw [abs_of_neg (sub_neg.mpr h)]
        congr 1
        ring
      have hu : z ∉ U := not_lt.mpr h.le
      have hr : graphReflect g z ∈ U := eU.mpr h
      simp [e,hu,hr]
    · have e : graphFold g z = z := by
        unfold graphFold
        rw [abs_of_pos (sub_pos.mpr h)]
        have E : g z.1 + (z.2-g z.1) = z.2 := by ring
        rw [E]
      have hu : z ∈ U := h
      have hr : graphReflect g z ∉ U := fun hx ↦ (not_lt.mpr h.le) (eU.mp hx)
      simp [e,hu,hr]
  rw [measure_congr P, measure_union]
  · have hr := graphReflect_preserving (μ := μ) m
    rw [show ν (graphReflect g ⁻¹' (B ∩ U)) = ν (B ∩ U) from
      by rw [← Measure.map_apply hr.measurable (hB.inter hU), hr.map_eq]]
  · rw [Set.disjoint_left]
    intro z hz hz'
    have hi : g z.1 < z.2 := hz.2
    have ho : g z.1 < -z.2+2*g z.1 := hz'.2
    linarith
  · exact (graphReflect_preserving (μ := μ) m).measurable (hB.inter hU)

#print axioms graphFold_lipschitz
#print axioms graphReflect_preserving
#print axioms graph_graph_is_null
#print axioms graphFold_map
end
end WassersteinHarmonicMapUniqueness
