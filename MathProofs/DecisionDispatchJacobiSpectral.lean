import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Tactic
namespace DecisionDispatch
open Matrix Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Every diagonal spectral moment of a finite real symmetric matrix has
an atomic probability representation, including all powers simultaneously. -/
theorem matrix_diagonal_moment_law (A:Matrix J J ℝ) (hA:A.IsHermitian) (i:J):
    ∃ (w ev:J→ℝ),(∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
      ∀ p:ℕ,(A^p) i i=∑ j,w j*(ev j)^p:=by
  let U:Matrix J J ℝ:=hA.eigenvectorUnitary
  let ev:J→ℝ:=hA.eigenvalues
  let w:J→ℝ:=fun j=>(U i j)^2
  let D:Matrix J J ℝ:=diagonal ev
  have US:U*star U=1:=unitary.coe_mul_star_self hA.eigenvectorUnitary
  have SU:star U*U=1:=unitary.coe_star_mul_self hA.eigenvectorUnitary
  have E:A=U*D*star U:=by
    simpa [U,D,ev,Function.comp_def] using hA.spectral_theorem
  have P(p:ℕ):A^p=U*D^p*star U:=by
    induction p with
    | zero=>simp [US]
    | succ p ih=>
      rw [pow_succ,pow_succ,ih,E]
      calc
        _ = U*D^p*(star U*U)*D*star U:=by noncomm_ring
        _ = _:=by rw [SU,mul_one];noncomm_ring
  have Q(p:ℕ):(A^p) i i=∑ j,w j*(ev j)^p:=by
    rw [P]
    unfold D
    rw [diagonal_pow]
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [mul_diagonal,Matrix.star_apply,star_trivial]
    unfold w
    simp only [Pi.pow_apply]
    ring
  refine ⟨w,ev,fun j=>sq_nonneg _,?_,Q⟩
  have H:=Q 0
  simpa using H.symm
/-- Finite symmetric Jacobi matrix associated with the monic Hermite
recurrence. Rows and columns are numbered from zero. -/
def hermiteJacobi (m:ℕ):Matrix (Fin m) (Fin m) ℝ:=fun i j=>
  if (i:ℕ)+1=(j:ℕ) then Real.sqrt (j:ℝ)
  else if (j:ℕ)+1=(i:ℕ) then Real.sqrt (i:ℝ) else 0
theorem hermite_jacobi_symmetric (m:ℕ):(hermiteJacobi m).IsHermitian:=by
  ext i j
  simp only [hermiteJacobi,Matrix.conjTranspose_apply,star_trivial]
  split_ifs <;> first | rfl | omega
theorem hermite_jacobi_moment_law (m:ℕ) (i:Fin m):
    ∃ (w ev:Fin m→ℝ),(∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
      ∀ p:ℕ,((hermiteJacobi m)^p) i i=∑ j,w j*(ev j)^p:=
  matrix_diagonal_moment_law _ (hermite_jacobi_symmetric m) i
#print axioms matrix_diagonal_moment_law
#print axioms hermite_jacobi_symmetric
#print axioms hermite_jacobi_moment_law
end
end DecisionDispatch
