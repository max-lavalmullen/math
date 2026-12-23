import MathProofs.WassersteinLaplacianGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Constant-direction Rellich vector field. The exact pointwise
divergence identity and the cutoff error bound do not use a boundary
regularity or integration theorem. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

def sourceTraceDivergence (F : E → E) (x : E) : ℝ :=
  ∑ i : Fin d, inner ℝ (fderiv ℝ F x (e i)) (e i)

def sourceRellichField (u : E → ℝ) (b : E) (x : E) : E :=
  ‖gradient u x‖^2 • b - (2*inner ℝ (gradient u x) b) • gradient u x

theorem sourceGradient_derivative_pair {u : E → ℝ} {x : E}
    (sm : ContDiffAt ℝ 2 u x) (a b : E) :
    inner ℝ (fderiv ℝ (gradient u) x a) b = fderiv ℝ (fderiv ℝ u) x a b := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  let J : E →L[ℝ] ℝ := innerSL ℝ b
  have D : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (sm.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have DD : DifferentiableAt ℝ (gradient u) x := by
    unfold gradient
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt.comp x D)
  have eq : L ∘ fderiv ℝ u = J ∘ gradient u := by
    funext y
    change fderiv ℝ u y b = inner ℝ b (gradient u y)
    rw [real_inner_comm,gradient_inner_eq_fderiv]
  have er := congrArg (fun g : E → ℝ ↦ fderiv ℝ g x a) eq
  change fderiv ℝ (L ∘ fderiv ℝ u) x a = fderiv ℝ (J ∘ gradient u) x a at er
  rw [fderiv_comp x L.differentiableAt D,fderiv_comp x J.differentiableAt DD,
    L.fderiv,J.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at er
  change fderiv ℝ (fderiv ℝ u) x a b = inner ℝ b (fderiv ℝ (gradient u) x a) at er
  rw [er,real_inner_comm]

theorem sourceGradient_second_symm {u : E → ℝ} {x : E}
    (sm : ContDiffAt ℝ 2 u x) (a b : E) :
    inner ℝ (fderiv ℝ (gradient u) x a) b =
      inner ℝ (fderiv ℝ (gradient u) x b) a := by
  rw [sourceGradient_derivative_pair sm,sourceGradient_derivative_pair sm]
  exact (sm.isSymmSndFDerivAt (by simp)) a b

theorem sourceGradient_traceDivergence {u : E → ℝ} {x : E}
    (sm : ContDiffAt ℝ 2 u x) :
    sourceTraceDivergence (gradient u) x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceGradient_derivative_pair sm,iteratedFDeriv_two_apply]
  rfl

theorem source_basis_sum_real_inner (a : E) :
    (∑ i : Fin d, inner ℝ a (e i) • (e i)) = a := by
  let b := e
  have eq (i : Fin d) : inner ℝ a (e i) = b.repr a i := by
    rw [b.repr_apply_apply,real_inner_comm a (e i)]
  simp_rw [eq]
  exact b.sum_repr a

theorem source_trace_sum_pair_linear (A : E →L[ℝ] E) (a b : E) :
    (∑ i : Fin d, inner ℝ (A (e i)) a * inner ℝ b (e i)) = inner ℝ (A b) a := by
  have h (i : Fin d) :
      inner ℝ (A (e i)) a * inner ℝ b (e i) =
        inner ℝ (A (inner ℝ b (e i) • (e i))) a := by
    rw [map_smul,real_inner_smul_left,mul_comm]
  simp_rw [h]
  rw [← sum_inner,← _root_.map_sum,source_basis_sum_real_inner]

set_option maxHeartbeats 1400000 in
theorem sourceRellichField_divergence {u : E → ℝ} {x : E} (sm : ContDiffAt ℝ 2 u x) (b : E) :
    sourceTraceDivergence (sourceRellichField u b) x = -2*inner ℝ (gradient u x) b*Δ u x := by
  let G := gradient u
  let A := fderiv ℝ G x
  have gD : DifferentiableAt ℝ G x := by
    have D : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (sm.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
    unfold G gradient
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt.comp x D)
  let q (z : E) := inner ℝ (G z) (G z)
  let p (z : E) := 2*inner ℝ (G z) b
  have dq : DifferentiableAt ℝ q x := gD.inner ℝ gD
  have dp : DifferentiableAt ℝ p x :=
    (gD.inner ℝ (differentiableAt_const b)).const_mul _
  have eq : sourceRellichField u b = (fun z ↦ q z • b) - (fun z ↦ p z • G z) := by
    funext z
    simp only [sourceRellichField,q,p,G,Pi.sub_apply,real_inner_self_eq_norm_sq]
  have qD (z : E) : fderiv ℝ q x z = 2*inner ℝ (A z) (G x) := by
    unfold q
    rw [fderiv_inner_apply ℝ gD gD]
    change inner ℝ (G x) (A z)+inner ℝ (A z) (G x) = _
    rw [real_inner_comm (G x) (A z)]
    ring
  have pD (z : E) : fderiv ℝ p x z = 2*inner ℝ (A z) b := by
    unfold p
    rw [fderiv_const_mul (gD.inner ℝ (differentiableAt_const b)) 2]
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul, fderiv_inner_apply ℝ gD (differentiableAt_const b)]
    simp [A]
  have row (i : Fin d) :
      inner ℝ (fderiv ℝ (sourceRellichField u b) x (e i)) (e i) =
        2*(inner ℝ (A (e i)) (G x)*inner ℝ b (e i)) -
        2*(inner ℝ (A (e i)) b*inner ℝ (G x) (e i)) -
        p x*inner ℝ (A (e i)) (e i) := by
    have qs : DifferentiableAt ℝ (fun z ↦ q z • b) x := dq.smul (differentiableAt_const b)
    have ps : DifferentiableAt ℝ (fun z ↦ p z • G z) x := dp.smul gD
    rw [eq,fderiv_sub qs ps]
    rw [fderiv_fun_smul dq (differentiableAt_const b),fderiv_fun_smul dp gD]
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,inner_sub_left,
      inner_add_left,real_inner_smul_left,fderiv_const_apply,ContinuousLinearMap.zero_apply,
      inner_zero_left,mul_zero,zero_add,qD,pD,A]
    ring
  unfold sourceTraceDivergence
  simp_rw [row]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,source_trace_sum_pair_linear,source_trace_sum_pair_linear]
  have sym : inner ℝ (A b) (G x) = inner ℝ (A (G x)) b :=
    sourceGradient_second_symm sm b (G x)
  have lap : (∑ i : Fin d, inner ℝ (A (e i)) (e i)) = Δ u x :=
    sourceGradient_traceDivergence sm
  rw [sym,sub_self,zero_sub,lap]
  simp only [p,G]
  ring

theorem sourceTraceDivergence_smul {f : E → ℝ} {F : E → E} {x : E}
    (df : DifferentiableAt ℝ f x) (dF : DifferentiableAt ℝ F x) :
    sourceTraceDivergence (fun z ↦ f z • F z) x =
      fderiv ℝ f x (F x) + f x*sourceTraceDivergence F x := by
  unfold sourceTraceDivergence
  simp_rw [fderiv_fun_smul df dF,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,inner_add_left,real_inner_smul_left]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_comm]
  congr 1
  calc
    _ = ∑ i, fderiv ℝ f x (inner ℝ (F x) (e i) • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [← _root_.map_sum,source_basis_sum_real_inner]

theorem sourceRellichField_norm_le (u : E → ℝ) (b x : E) :
    ‖sourceRellichField u b x‖ ≤ 3*‖b‖*‖gradient u x‖^2 := by
  unfold sourceRellichField
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖gradient u x‖),abs_mul]
  norm_num
  have I : |inner ℝ (gradient u x) b| ≤ ‖gradient u x‖*‖b‖ := by simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜:=ℝ) (gradient u x) b)
  have J : (2*|inner ℝ (gradient u x) b|)*‖gradient u x‖ ≤
      (2*(‖gradient u x‖*‖b‖))*‖gradient u x‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left I (by norm_num : (0:ℝ) ≤ (2:ℝ)))
    (norm_nonneg (gradient u x))
  nlinarith only [J]

theorem sourceRellichField_boundary_normal (u : E → ℝ) (b x ν : E) (a : ℝ)
    (hν : ‖ν‖ = 1) (hG : gradient u x = a • ν) :
    inner ℝ (sourceRellichField u b x) ν = -a^2*inner ℝ b ν := by
  have U : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq,hν,one_pow]
  unfold sourceRellichField
  rw [hG,norm_smul,Real.norm_eq_abs,hν,mul_one,sq_abs,inner_sub_left]
  simp only [real_inner_smul_left,U,mul_one]
  rw [real_inner_comm ν b]
  ring

theorem sourceRellichField_cutoff_harmonic_bound {u φ : E → ℝ} {x b : E}
    (sm : ContDiffAt ℝ 2 u x) (h : Δ u x = 0) (df : DifferentiableAt ℝ φ x) :
    |sourceTraceDivergence (fun z ↦ φ z • sourceRellichField u b z) x| ≤
      (3*‖b‖*‖fderiv ℝ φ x‖)*‖gradient u x‖^2 := by
  have D : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (sm.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have gD : DifferentiableAt ℝ (gradient u) x := by
    unfold gradient
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt.comp x D)
  have Fr : DifferentiableAt ℝ (sourceRellichField u b) x := by
    have e' : sourceRellichField u b = fun z ↦
        inner ℝ (gradient u z) (gradient u z) • b -
          (2*inner ℝ (gradient u z) b) • gradient u z := by
      funext z
      simp [sourceRellichField,real_inner_self_eq_norm_sq]
    rw [e']
    exact (gD.inner ℝ gD |>.smul (differentiableAt_const b)).sub
      (((gD.inner ℝ (differentiableAt_const b)).const_mul 2).smul gD)
  rw [sourceTraceDivergence_smul df Fr, sourceRellichField_divergence sm, h]
  simp only [mul_zero,add_zero,← Real.norm_eq_abs]
  exact ((fderiv ℝ φ x).le_opNorm _).trans (by
    calc
      _ ≤ ‖fderiv ℝ φ x‖*(3*‖b‖*‖gradient u x‖^2) :=
        mul_le_mul_of_nonneg_left (sourceRellichField_norm_le u b x) (norm_nonneg _)
      _ = _ := by ring)

#print axioms sourceRellichField_divergence
#print axioms sourceRellichField_boundary_normal
#print axioms sourceRellichField_cutoff_harmonic_bound
end
end WassersteinHarmonicMapUniqueness
