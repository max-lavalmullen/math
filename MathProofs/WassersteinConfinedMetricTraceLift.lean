import MathProofs.WassersteinConfinedMetric
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A compact-law boundary trace is lifted from the actual ambient
transport cost. Exceptional inward times are patched, not mistaken
for pointwise compact support of the ambient representative. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K

theorem confinedLaw_injective_on_compact (hK : IsCompact K) :
    Function.Injective (confinedLaw (K:=K)) := by
  intro a b eq
  apply Subtype.ext
  have emb : MeasurableEmbedding (Subtype.val : K → Y) := .subtype_coe hK.measurableSet
  have H := congrArg (fun m : Measure Y ↦ m.comap (Subtype.val : K → Y)) eq
  simpa only [confinedLaw,emb.comap_map] using H

theorem confined_trace_lift_ae (hK : IsCompact K) (neK : K.Nonempty)
    {μ : Measure ℝ} {l : Filter ℝ} {F : ℝ → Measure Y} {a : ℝ → P} {g : P}
    (eq : F =ᵐ[μ] (fun t ↦ confinedLaw (a t)))
    (lim : Tendsto (fun t ↦ wassersteinSquared (F t) (confinedLaw g)) l (𝓝 0)) :
    ∃ w : ℝ → P, w =ᵐ[μ] a ∧ Tendsto w l (𝓝 g) := by
  classical
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  let w (t : ℝ) := if ht : ∃ p : P, confinedLaw p = F t then ht.choose else g
  have eqw (t : ℝ) (ht : ∃ p : P, confinedLaw p = F t) : confinedLaw (w t) = F t := by
    unfold w
    rw [dif_pos ht]
    exact ht.choose_spec
  refine ⟨w,eq.mono (fun t ht ↦ confinedLaw_injective_on_compact hK
    ((eqw t ⟨a t,ht.symm⟩).trans ht)),?_⟩
  have bound (t : ℝ) : ENNReal.ofReal (dist (w t) g ^ 2) ≤ wassersteinSquared (F t) (confinedLaw g) := by
    by_cases ht : ∃ p : P, confinedLaw p = F t
    · rw [show dist (w t) g = confinedProbabilityDist (w t) g from rfl,
        ← confined_wassersteinSquared_eq_ofReal hK,eqw t ht]
    · rw [show w t = g from dif_neg ht,dist_self]
      simp
  have W : Tendsto (fun t ↦ ENNReal.ofReal (dist (w t) g ^ 2)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ ↦ bot_le) bound
  have W' : Tendsto (fun t ↦ dist (w t) g ^ 2) l (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (sq_nonneg _)] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp W
  apply tendsto_iff_dist_tendsto_zero.mpr
  have J := (Real.continuous_sqrt.tendsto 0).comp W'
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using J

#print axioms confinedLaw_injective_on_compact
#print axioms confined_trace_lift_ae
end
end WassersteinHarmonicMapUniqueness
