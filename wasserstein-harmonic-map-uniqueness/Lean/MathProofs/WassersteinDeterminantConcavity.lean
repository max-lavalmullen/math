import MathProofs.WassersteinPowerJacobianInequality
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A formal determinant-root inequality for two real positive definite
matrices, as needed for the regular common-base transport argument.
Reduce by congruence, then use the finite positive eigenvalue inequality. -/
open Set Matrix
open scoped Matrix BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "M" => Matrix (Fin q) (Fin q) ℝ

theorem det_affine_identity_positive_matrix (A : M) (hA : A.PosDef) (t : ℝ) :
    Matrix.det ((1-t) • (1:M)+t • A) = ∏ i, ((1-t)+t*hA.1.eigenvalues i) := by
  let U : M := hA.1.eigenvectorUnitary
  let d : Fin q → ℝ := hA.1.eigenvalues
  have Uu : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.property
  have spec : A = U * Matrix.diagonal d * star U := by
    simpa only [U,d,RCLike.ofReal_real_eq_id,Function.id_comp] using hA.1.spectral_theorem
  have diag : Matrix.diagonal (fun i : Fin q ↦ (1-t)+t*d i) =
      (1-t) • (1:M) + t • Matrix.diagonal d := by
    rw [show (fun i : Fin q ↦ (1-t)+t*d i) =
      (1-t) • (fun _ : Fin q ↦ (1:ℝ)) + t • d by
      funext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one]]
    calc
      _ = Matrix.diagonal ((1-t) • (fun _ : Fin q ↦ (1:ℝ))) + Matrix.diagonal (t • d) :=
        (Matrix.diagonal_add ((1-t) • (fun _ : Fin q ↦ (1:ℝ))) (t • d)).symm
      _ = _ := by rw [Matrix.diagonal_smul,Matrix.diagonal_smul,Matrix.diagonal_one]
  have same : (1-t) • (1:M)+t • A = U * Matrix.diagonal (fun i : Fin q ↦ (1-t)+t*d i) * star U := by
    rw [diag,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,Uu,← spec]
  rw [same,Matrix.det_mul_right_comm, Uu,Matrix.det_mul,Matrix.det_one,one_mul,Matrix.det_diagonal]

theorem matrix_posDef_det_root_concave_nonneg (hq : 0 < q) (A B : M)
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ ((1-t) • A+t • B).det ∧
    (1-t)*A.det^(1/(q:ℝ))+t*B.det^(1/(q:ℝ)) ≤
      (((1-t) • A+t • B).det)^(1/(q:ℝ)) := by
  obtain ⟨D,Du,eA⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.mp hA
  let J := D⁻¹
  let C := Jᴴ * B * J
  have Ju : IsUnit J := Matrix.isUnit_nonsing_inv_iff.mpr Du
  have hC : C.PosDef := hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit Ju)
  have DJ : D*J = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp Du)
  have cb : Jᴴ*A*J = 1 := by
    rw [eA]
    calc
      _ = (D*J)ᴴ*(D*J) := by rw [Matrix.conjTranspose_mul]; noncomm_ring
      _ = _ := by rw [DJ,Matrix.conjTranspose_one,one_mul]
  have jc (U : M) : (Jᴴ*U*J).det = J.det^2*U.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,star_trivial]
    ring
  have jj : 0 < J.det^2 := sq_pos_of_ne_zero ((Matrix.isUnit_iff_isUnit_det J).mp Ju).ne_zero
  let N := (1-t) • A+t • B
  have jN : Jᴴ*N*J = (1-t) • (1:M)+t • C := by
    dsimp only [N,C]
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,cb]
  have DA := jc A
  rw [cb] at DA
  have DB := jc B
  change C.det = _ at DB
  have DN := jc N
  rw [jN] at DN
  have dp : 0 < ((1-t) • (1:M)+t • C).det := by
    rw [det_affine_identity_positive_matrix C hC]
    apply Finset.prod_pos
    intro i _
    by_cases nz : t = 0
    · simp [nz]
    · have d := mul_pos (lt_of_le_of_ne ht.1 (fun h ↦ nz h.symm)) (hC.eigenvalues_pos i)
      linarith [ht.2]
  have np : 0 ≤ N.det := by
    rw [DN] at dp
    exact (pos_of_mul_pos_right dp jj.le).le
  have CM : (1-t)+t*C.det^(1/(q:ℝ)) ≤
      (((1-t) • (1:M)+t • C).det)^(1/(q:ℝ)) := by
    rw [hC.1.det_eq_prod_eigenvalues,det_affine_identity_positive_matrix C hC]
    simpa only [RCLike.ofReal_real_eq_id,Function.id_comp,id_eq] using
      positive_product_root_mix_one hq hC.1.eigenvalues hC.eigenvalues_pos ht
  have E : (1-t)*((1:M).det)^(1/(q:ℝ))+t*C.det^(1/(q:ℝ)) ≤
      (((1-t) • (1:M)+t • C).det)^(1/(q:ℝ)) := by
    simpa only [Matrix.det_one,Real.one_rpow,mul_one] using CM
  rw [DA,DB,DN,Real.mul_rpow jj.le hA.det_pos.le,Real.mul_rpow jj.le hB.det_pos.le,
    Real.mul_rpow jj.le np] at E
  refine ⟨np,?_⟩
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos jj (1/(q:ℝ)))
  change (J.det^2)^(1/(q:ℝ))*((1-t)*A.det^(1/(q:ℝ))+t*B.det^(1/(q:ℝ))) ≤
    (J.det^2)^(1/(q:ℝ))*N.det^(1/(q:ℝ))
  linarith only [E]

theorem matrix_posDef_power_jacobian (hq : 0 < q) {β : ℝ} (b1 : β ≤ 1)
    (bc : (q:ℝ)*(1-β) ≤ 1) (A B : M) (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*A.det^(1-β)+t*B.det^(1-β) ≤ (((1-t) • A+t • B).det)^(1-β) := by
  have H := matrix_posDef_det_root_concave_nonneg hq A B hA hB ht
  exact power_jacobian_interpolation hq b1 bc hA.det_pos.le hB.det_pos.le H.1 ht H.2

#print axioms det_affine_identity_positive_matrix
#print axioms matrix_posDef_det_root_concave_nonneg
#print axioms matrix_posDef_power_jacobian
end
end WassersteinHarmonicMapUniqueness
