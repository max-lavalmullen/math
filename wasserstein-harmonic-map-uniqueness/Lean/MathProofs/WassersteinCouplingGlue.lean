import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! A genuine disintegration glues two arbitrary quadratic couplings.
It preserves the two exact two-coordinate marginals. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 800000

theorem glue_couplings {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (π σ : Measure (A × A)) [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (h : π.map Prod.snd = σ.map Prod.fst) :
    ∃ τ : Measure ((A × A) × A), τ.map Prod.fst = π ∧
      τ.map (fun z ↦ (z.1.2,z.2)) = σ := by
  let K : Kernel (A × A) A := Kernel.comap σ.condKernel Prod.snd measurable_snd
  let τ := π ⊗ₘ K
  refine ⟨τ,Measure.fst_compProd π K,?_⟩
  ext S mS
  have F : Measurable (fun z : (A × A) × A ↦ (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply F mS,Measure.compProd_apply (F mS)]
  have eq (a : A × A) :
      Prod.mk a ⁻¹' ((fun z : (A × A) × A ↦ (z.1.2,z.2)) ⁻¹' S) =
      Prod.mk a.2 ⁻¹' S := rfl
  simp only [eq,K,Kernel.comap_apply]
  have m : Measurable (fun b ↦ (σ.condKernel b) (Prod.mk b ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left mS
  rw [← lintegral_map m measurable_snd,h]
  change (∫⁻ b, (σ.condKernel b) (Prod.mk b ⁻¹' S) ∂σ.fst) = σ S
  rw [← Measure.compProd_apply mS,Measure.disintegrate σ σ.condKernel]

def quadraticCost {q : ℕ} (z : Coord q × Coord q) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ j : Fin q, (z.1 j-z.2 j)^2)

theorem quadraticCost_measurable (q : ℕ) : Measurable (@quadraticCost q) := by
  unfold quadraticCost
  fun_prop

theorem quadraticCost_relaxed_triangle {q : ℕ} (x y z : Coord q) :
    quadraticCost (x,z) ≤ 2 * (quadraticCost (x,y) + quadraticCost (y,z)) := by
  unfold quadraticCost
  have h (a b : Coord q) : 0 ≤ ∑ j : Fin q, (a j-b j)^2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_add (h x y) (h y z),← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [sq_nonneg ((x i-y i)-(y i-z i))]

theorem wassersteinSquared_symm {q : ℕ} (a b : Measure (Coord q)) :
    wassersteinSquared a b = wassersteinSquared b a := by
  suffices H : ∀ a b : Measure (Coord q), wassersteinSquared a b ≤ wassersteinSquared b a from
    le_antisymm (H a b) (H b a)
  clear a b
  intro a b
  unfold wassersteinSquared
  apply le_iInf
  intro π
  let τ := π.val.map Prod.swap
  have h₁ : τ.map Prod.fst = a := by
    rw [Measure.map_map measurable_fst measurable_swap]
    exact π.prop.2
  have h₂ : τ.map Prod.snd = b := by
    rw [Measure.map_map measurable_snd measurable_swap]
    exact π.prop.1
  refine (iInf_le _ ⟨τ,h₁,h₂⟩).trans_eq ?_
  change (∫⁻ z, quadraticCost z ∂τ) = ∫⁻ z, quadraticCost z ∂π.val
  rw [lintegral_map (quadraticCost_measurable q) measurable_swap]
  apply lintegral_congr
  intro z
  unfold quadraticCost
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

#print axioms wassersteinSquared_symm
#print axioms glue_couplings
#print axioms quadraticCost_relaxed_triangle
end
end WassersteinHarmonicMapUniqueness
