import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! The scalar weak Dirichlet problem on a closed function–gradient
graph. Poincaré transports the problem to the closed gradient space.
This includes the unique harmonic correction for prescribed boundary data. -/
open Set Function ContinuousLinearMap
open scoped InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def graphGradientMap (A : Submodule ℝ (U × V)) : A →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ U V).comp A.subtypeL

theorem graphGradientMap_closed (A : Submodule ℝ (U × V)) (hA : IsClosed (A : Set (U×V)))
    {T : ℝ} (hT : 1 ≤ T) (hb : ∀ x : A, ‖x.val.1‖ ≤ T * ‖x.val.2‖) :
    Injective (graphGradientMap A) ∧ IsClosed (range (graphGradientMap A)) := by
  letI : CompleteSpace A := hA.completeSpace_coe
  let K : ℝ≥0 := ⟨T, zero_le_one.trans hT⟩
  have h : AntilipschitzWith K (graphGradientMap A) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    change ‖x.val‖ ≤ T * ‖x.val.2‖
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hb x, le_mul_of_one_le_left (norm_nonneg _) hT⟩
  exact ⟨h.injective, h.isClosed_range (graphGradientMap A).uniformContinuous⟩

theorem scalar_graph_weak_poisson (A : Submodule ℝ (U × V)) (hA : IsClosed (A : Set (U×V)))
    {T : ℝ} (hT : 1 ≤ T) (hb : ∀ x : A, ‖x.val.1‖ ≤ T * ‖x.val.2‖)
    (B : A →L[ℝ] ℝ) :
    ∃! x : A, ∀ y : A, inner ℝ x.val.2 y.val.2 = B y := by
  let P := graphGradientMap A
  obtain ⟨hinj,hcl⟩ := graphGradientMap_closed A hA hT hb
  letI : CompleteSpace A := hA.completeSpace_coe
  let W := LinearMap.range P.toLinearMap
  have hw : IsClosed (W : Set V) := hcl
  letI : CompleteSpace W := hw.completeSpace_coe
  let Q : A ≃L[ℝ] W := P.equivRange hinj hcl
  let L : W →L[ℝ] ℝ := B.comp Q.symm.toContinuousLinearMap
  let z : W := (InnerProductSpace.toDual ℝ W).symm L
  let x : A := Q.symm z
  have hc (y : A) : (Q y : V) = y.val.2 := rfl
  have hx : ∀ y : A, inner ℝ x.val.2 y.val.2 = B y := by
    intro y
    rw [← hc x, ← hc y, ← W.coe_inner]
    have xq : Q x = z := Q.apply_symm_apply z
    rw [xq]
    change inner ℝ ((InnerProductSpace.toDual ℝ W).symm L) (Q y) = B y
    rw [InnerProductSpace.toDual_symm_apply]
    change B (Q.symm (Q y)) = B y
    rw [Q.symm_apply_apply]
  refine ⟨x,hx,?_⟩
  intro a ha
  have he : inner ℝ (a.val.2 - x.val.2) (a.val.2 - x.val.2) = 0 := by
    have H := ha (a-x)
    have I := hx (a-x)
    change inner ℝ a.val.2 (a.val.2-x.val.2) = _ at H
    change inner ℝ x.val.2 (a.val.2-x.val.2) = _ at I
    rw [inner_sub_left, H, I, sub_self]
  apply hinj
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

theorem scalar_graph_harmonic_correction (A : Submodule ℝ (U × V))
    (hA : IsClosed (A : Set (U×V)))
    {T : ℝ} (hT : 1 ≤ T) (hb : ∀ x : A, ‖x.val.1‖ ≤ T * ‖x.val.2‖)
    (G : V) :
    ∃ x : A, (∀ y : A, inner ℝ (G + x.val.2) y.val.2 = 0) ∧
      (∀ y : A, ‖G+y.val.2‖^2 = ‖G+x.val.2‖^2 + ‖y.val.2-x.val.2‖^2) := by
  let B : A →L[ℝ] ℝ := -((InnerProductSpace.toDual ℝ V G).comp (graphGradientMap A))
  obtain ⟨x,hx,_⟩ := scalar_graph_weak_poisson A hA hT hb B
  have orth (y : A) : inner ℝ (G + x.val.2) y.val.2 = 0 := by
    have eq := hx y
    change inner ℝ x.val.2 y.val.2 = -inner ℝ G y.val.2 at eq
    rw [inner_add_left, eq, add_neg_cancel]
  refine ⟨x,orth,?_⟩
  intro y
  have ort := orth (y-x)
  change inner ℝ (G+x.val.2) (y.val.2-x.val.2) = 0 at ort
  have e : G+y.val.2 = (G+x.val.2)+(y.val.2-x.val.2) := by abel
  conv_lhs => rw [e]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ort

#print axioms graphGradientMap_closed
#print axioms scalar_graph_weak_poisson
#print axioms scalar_graph_harmonic_correction
end
end WassersteinHarmonicMapUniqueness
