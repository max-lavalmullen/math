import MathProofs.WassersteinRadialKernelPrimitive
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! Divergence of a computed gradient, in exact Euclidean coordinates. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem laplacian_eq_gradient_trace {f : E → ℝ} (sm : ContDiff ℝ 2 f) (x : E) :
    Δ f x = ∑ i : Fin d, inner ℝ ((fderiv ℝ (gradient f) x) (EuclideanSpace.basisFun (Fin d) ℝ i))
      (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
  let J : E →L[ℝ] ℝ := innerSL ℝ (e i)
  have D : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (sm.contDiffAt.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have DD : DifferentiableAt ℝ (gradient f) x := by
    unfold gradient
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt.comp x D)
  have eq : L ∘ fderiv ℝ f = J ∘ gradient f := by
    funext y
    change fderiv ℝ f y (e i) = inner ℝ (e i) (gradient f y)
    rw [real_inner_comm,gradient_inner_eq_fderiv]
  have er := congrArg (fun g : E → ℝ ↦ fderiv ℝ g x (e i)) eq
  change fderiv ℝ (L ∘ fderiv ℝ f) x (e i) = fderiv ℝ (J ∘ gradient f) x (e i) at er
  rw [fderiv_comp x L.differentiableAt D,fderiv_comp x J.differentiableAt DD,
    L.fderiv,J.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at er
  change (fderiv ℝ (fderiv ℝ f) x (e i)) (e i) = _
  exact er.trans (show inner ℝ (e i) ((fderiv ℝ (gradient f) x) (e i)) =
    inner ℝ ((fderiv ℝ (gradient f) x) (e i)) (e i) from real_inner_comm _ _)

theorem laplacian_of_radial_vector_gradient {f g : E → ℝ} (sm : ContDiff ℝ 2 f)
    (dg : Differentiable ℝ g) (H : ∀ y, gradient f y = g y • y) (x : E) :
    Δ f x = (d:ℝ) * g x + fderiv ℝ g x x := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have de : HasFDerivAt (gradient f)
      ((fderiv ℝ g x).smulRight x + g x • ContinuousLinearMap.id ℝ E) x := by
    rw [show gradient f = fun y ↦ g y • y from funext H]
    simpa only [add_comm,id_eq] using (dg x).hasFDerivAt.smul (hasFDerivAt_id x)
  rw [laplacian_eq_gradient_trace sm,de.fderiv]
  change ∑ i : Fin d, inner ℝ (((fderiv ℝ g x).smulRight x + g x • ContinuousLinearMap.id ℝ E) (e i)) (e i) = _
  have eN (i : Fin d) : inner ℝ (e i) (e i) = 1 := by
    rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one,pow_two,one_mul]
  have row (i : Fin d) : inner ℝ (((fderiv ℝ g x).smulRight x + g x • ContinuousLinearMap.id ℝ E) (e i)) (e i) =
      fderiv ℝ g x (e i) * x i + g x := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,inner_add_left,
      real_inner_smul_left,eN,mul_one]
    rw [EuclideanSpace.inner_basisFun_real (Fin d) x i]
  simp_rw [row]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_comm]
  congr 1
  have decomp : ∑ i, x i • e i = x := by
    simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr x
  calc
    _ = ∑ i, fderiv ℝ g x (x i • e i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [← _root_.map_sum,decomp]

#print axioms laplacian_eq_gradient_trace
#print axioms laplacian_of_radial_vector_gradient
end
end WassersteinHarmonicMapUniqueness
