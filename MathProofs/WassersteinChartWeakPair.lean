import MathProofs.WassersteinChartWeakCutoff
import MathProofs.WassersteinActualAmbientGraph

/-! A compact smooth multiplier is a bounded operation on actual
weak pairs, including the derivative term. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def sobCutState (χ f : E → ℝ) : E → ℝ := fun x ↦ χ x*f x
def sobCutGradient (χ f : E → ℝ) (G : E → E) : E → E :=
  fun x ↦ χ x • G x + f x • gradient χ x

theorem sobCutState_memLp {χ f : E → ℝ} (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (mf : MemLp f 2 ℒ) : MemLp (sobCutState χ f) 2 ℒ := by
  obtain ⟨_,b⟩ := sm.continuous.bounded_above_of_compact_support cp
  exact w_l2_smul_mem sm.continuous.aestronglyMeasurable mf (Eventually.of_forall b)

theorem sobCutGradient_memLp {χ f : E → ℝ} {G : E → E}
    (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ) : MemLp (sobCutGradient χ f G) 2 ℒ := by
  obtain ⟨_,b⟩ := sm.continuous.bounded_above_of_compact_support cp
  have C := gradient_contDiff_supported sm cp
  obtain ⟨_,B⟩ := C.1.bounded_above_of_compact_support C.2
  exact (w_l2_smul_mem sm.continuous.aestronglyMeasurable mG (Eventually.of_forall b)).add
    (w_l2_vector_multiplier_mem C.1.aestronglyMeasurable mf (Eventually.of_forall B))

theorem sobCutGradient_weak {Ω D : Set E} {χ f : E → ℝ} {G : E → E}
    (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ) (s : tsupport χ ∩ D ⊆ Ω)
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ)
    (h : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z)) :
    ∀ z : E, weakDirectionalDerivative ℒ D z (sobCutState χ f)
      (directionGrad (sobCutGradient χ f G) z) := by
  intro z
  have mg : MemLp (directionGrad G z) 2 ℒ :=
    ((InnerProductSpace.toDual ℝ E) z).comp_memLp' mG |>.ae_eq (Eventually.of_forall
      (fun x ↦ InnerProductSpace.toDual_apply.trans (real_inner_comm (G x) z)))
  have H := weakDirectionalDerivative_chart_cutoff (mf.locallyIntegrable (by norm_num))
    (mg.locallyIntegrable (by norm_num)) (h z) sm cp s
  have eq : directionGrad (sobCutGradient χ f G) z =
      (fun x ↦ χ x * directionGrad G z x + fderiv ℝ χ x z * f x) := by
    funext x
    simp only [directionGrad,sobCutGradient,inner_add_left,real_inner_smul_left,gradient_inner_eq_fderiv]
    ring
  rw [eq]
  exact H

theorem gradient_zero_outside_support {χ : E → ℝ} {x : E} (h : x ∉ tsupport χ) :
    gradient χ x = 0 := by
  unfold gradient
  rw [fderiv_of_notMem_tsupport ℝ h,map_zero]

theorem sobCut_outside {χ f : E → ℝ} {G : E → E} {x : E} (h : x ∉ tsupport χ) :
    sobCutState χ f x = 0 ∧ sobCutGradient χ f G x = 0 := by
  have z : χ x = 0 := by by_contra N; exact h (subset_tsupport χ N)
  simp [sobCutState,sobCutGradient,z,gradient_zero_outside_support h]

theorem sobCut_identity {χ f : E → ℝ} {G : E → E} {x : E} (h : χ =ᶠ[𝓝 x] 1) :
    sobCutState χ f x = f x ∧ sobCutGradient χ f G x = G x := by
  have der : gradient χ x = 0 := by
    unfold gradient
    rw [h.fderiv_eq]
    simp
  simp [sobCutState,sobCutGradient,h.eq_of_nhds,der]

theorem sobCut_ambient_graph {χ f : E → ℝ} {G : E → E}
    (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ) (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (w : globalWeakGradient f G) :
    ((sobCutState_memLp sm cp mf).toLp _,(sobCutGradient_memLp sm cp mf mg).toLp _) ∈
      zeroDirichletGraph (Set.univ : Set E) := by
  exact ambient_graph_mem_of_compact_global_weak (sobCutState_memLp sm cp mf)
    (sobCutGradient_memLp sm cp mf mg) cp.mul_right
    (sobCutGradient_weak sm cp (subset_univ _) mf mg w)

#print axioms sobCutGradient_weak
#print axioms sobCut_outside
#print axioms sobCut_identity
#print axioms sobCut_ambient_graph
end
end WassersteinHarmonicMapUniqueness
