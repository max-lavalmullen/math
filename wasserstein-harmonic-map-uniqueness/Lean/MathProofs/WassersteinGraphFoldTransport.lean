import MathProofs.WassersteinGraphFold
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact doubling, support preservation, and quantitative Lipschitz
control under transport of a graph fold to physical coordinates. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ]
local notation "ν" => (μ.prod (volume : Measure ℝ))

def physicalGraphFold (A : (X × ℝ) ≃ᵐ Y) (g : X → ℝ) (y : Y) :=
  A (graphFold g (A.symm y))

theorem physicalGraphFold_map {ρ : Measure Y} (A : (X × ℝ) ≃ᵐ Y)
    (hA : MeasurePreserving A ν ρ) {g : X → ℝ} (m : Measurable g) :
    ρ.map (physicalGraphFold A g) =
      (2:ℝ≥0∞) • ρ.restrict (A.symm ⁻¹' graphEpigraph g) := by
  have hm := graphFold_measurable m
  change ρ.map (A ∘ graphFold g ∘ A.symm) = _
  rw [← Measure.map_map A.measurable (hm.comp A.symm.measurable),
    ← Measure.map_map hm A.symm.measurable, (hA.symm).map_eq,
    graphFold_map m, Measure.map_smul]
  congr 1
  rw [← hA.map_eq, A.measurableEmbedding.restrict_map]
  have H : A ⁻¹' (A.symm ⁻¹' graphEpigraph g) = graphEpigraph g := by
    ext z
    change (A.symm (A z) ∈ graphEpigraph g) ↔ z ∈ graphEpigraph g
    rw [A.symm_apply_apply]
  rw [H]

theorem graphReflect_involutive (g : X → ℝ) : Function.Involutive (graphReflect g) := by
  intro z
  apply Prod.ext
  · rfl
  · change -(-z.2+2*g z.1)+2*g z.1 = z.2
    ring

theorem graphFold_eq_self_or_reflect (g : X → ℝ) (z : X × ℝ) :
    graphFold g z = z ∨ graphFold g z = graphReflect g z := by
  rcases le_total (g z.1) z.2 with h | h
  · left
    apply Prod.ext
    · rfl
    · change g z.1+|z.2-g z.1| = z.2
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  · right
    apply Prod.ext
    · rfl
    · change g z.1+|z.2-g z.1| = -z.2+2*g z.1
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring

variable [PseudoMetricSpace X] [MetricSpace Y]

theorem physicalGraphFold_lip {A : (X × ℝ) ≃ᵐ Y} {g : X → ℝ} {K K₁ K₂ : ℝ≥0}
    (hA : LipschitzWith K₁ A) (hAi : LipschitzWith K₂ A.symm) (hg : LipschitzWith K g) :
    LipschitzWith (K₁*(max 1 (K+(1+K))*K₂)) (physicalGraphFold A g) :=
  hA.comp ((graphFold_lipschitz hg).comp hAi)

theorem physicalGraphFold_compact_support {A : (X × ℝ) ≃ᵐ Y} {g : X → ℝ}
    {K K₁ K₂ : ℝ≥0} (hA : LipschitzWith K₁ A) (hAi : LipschitzWith K₂ A.symm)
    (hg : LipschitzWith K g) {f : Y → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ physicalGraphFold A g) := by
  let R : Y → Y := fun y ↦ A (graphReflect g (A.symm y))
  have Rinv : Function.Involutive R := by
    intro y
    change A (graphReflect g (A.symm (A (graphReflect g (A.symm y))))) = y
    rw [A.symm_apply_apply, graphReflect_involutive g, A.apply_symm_apply]
  have Rcont : Continuous R := by
    have Rg : Continuous (graphReflect g) :=
      continuous_fst.prodMk (continuous_snd.neg.add (continuous_const.mul (hg.continuous.comp continuous_fst)))
    exact hA.continuous.comp (Rg.comp hAi.continuous)
  have hS : IsCompact (tsupport f ∪ R '' tsupport f) :=
    hf.isCompact.union (hf.isCompact.image Rcont)
  apply hS.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hS.isClosed
  intro y hy
  have fry : f (physicalGraphFold A g y) ≠ 0 := hy
  rcases graphFold_eq_self_or_reflect g (A.symm y) with H | H
  · left
    have eq : physicalGraphFold A g y = y := by rw [physicalGraphFold,H,A.apply_symm_apply]
    exact subset_tsupport _ (eq ▸ fry)
  · right
    have eq : physicalGraphFold A g y = R y := congrArg A H
    exact ⟨R y,subset_tsupport _ (eq ▸ fry),Rinv y⟩

#print axioms physicalGraphFold_map
#print axioms physicalGraphFold_lip
#print axioms physicalGraphFold_compact_support
end
end WassersteinHarmonicMapUniqueness
