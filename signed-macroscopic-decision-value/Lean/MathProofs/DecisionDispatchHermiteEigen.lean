import MathProofs.DecisionDispatchHermiteBridge
import MathProofs.DecisionDispatchHermitePoly
namespace DecisionDispatch
open Matrix Finset
noncomputable section
def hermiteEigenSeq (m:ℕ) (v:Fin m→ℝ) (j:ℕ):ℝ:=
  if h:j<m then Real.sqrt (j.factorial:ℝ)*v ⟨j,h⟩ else 0
theorem sqrt_factorial_succ (j:ℕ):
    Real.sqrt ((j+1).factorial:ℝ)=Real.sqrt ((j:ℝ)+1)*Real.sqrt (j.factorial:ℝ):=by
  rw [Nat.factorial_succ]
  push_cast
  exact Real.sqrt_mul (by positivity) _
theorem hermite_eigen_scaled_step (m:ℕ) (v:Fin m→ℝ) (x:ℝ)
    (hv:hermiteJacobi m *ᵥ v=x • v) (j:ℕ) (hj:j<m):
    hermiteEigenSeq m v (j+1)=x*hermiteEigenSeq m v j-(j:ℝ)*hermiteEigenSeq m v (j-1):=by
  let i:Fin m:=⟨j,hj⟩
  have E:=congrFun hv i
  rw [hermite_jacobi_mul_col] at E
  change (if h:j>0 then Real.sqrt (j:ℝ)*v ⟨j-1,by omega⟩ else 0)+
    (if h:j+1<m then Real.sqrt ((j:ℝ)+1)*v ⟨j+1,h⟩ else 0)=x*v i at E
  have P:=congrArg (fun z:ℝ=>Real.sqrt (j.factorial:ℝ)*z) E
  have U:Real.sqrt (j.factorial:ℝ)*(if h:j+1<m then Real.sqrt ((j:ℝ)+1)*v ⟨j+1,h⟩ else 0)=hermiteEigenSeq m v (j+1):=by
    unfold hermiteEigenSeq
    split_ifs with h
    · rw [sqrt_factorial_succ];ring
    · ring
  have D:Real.sqrt (j.factorial:ℝ)*(if h:j>0 then Real.sqrt (j:ℝ)*v ⟨j-1,by omega⟩ else 0)=
      (j:ℝ)*hermiteEigenSeq m v (j-1):=by
    by_cases h:j=0
    · subst j;simp [hermiteEigenSeq]
    · have h0:0<j:=by omega
      rw [dif_pos h0,hermiteEigenSeq,dif_pos (by omega : j-1<m)]
      have F:Real.sqrt (j.factorial:ℝ)=Real.sqrt (j:ℝ)*Real.sqrt ((j-1).factorial:ℝ):=by
        rw [show j=(j-1)+1 by omega,sqrt_factorial_succ]
        simp
      rw [F]
      calc
        _=(Real.sqrt (j:ℝ))^2*Real.sqrt ((j-1).factorial:ℝ)*v ⟨j-1,by omega⟩:=by ring
        _=_:=by rw [Real.sq_sqrt (by positivity)];ring
  change Real.sqrt (j.factorial:ℝ)*_ = Real.sqrt (j.factorial:ℝ)*(x*v i) at P
  rw [mul_add,D,U] at P
  have Q:hermiteEigenSeq m v j=Real.sqrt (j.factorial:ℝ)*v i:=by unfold hermiteEigenSeq;rw [dif_pos hj]
  rw [Q]
  linarith
/-- The scaled coordinates of every eigenvector are driven by the
Hermite recurrence, including the zero boundary coordinate at m. -/
theorem hermite_eigen_scaled_value (m:ℕ) (hm:0<m) (v:Fin m→ℝ) (x:ℝ)
    (hv:hermiteJacobi m *ᵥ v=x • v) (j:ℕ) (hj:j≤m):
    hermiteEigenSeq m v j=v ⟨0,hm⟩*hermiteValue j x:=by
  induction j using Nat.twoStepInduction with
  | zero=>simp [hermiteEigenSeq,hm,hermiteValue]
  | one=>
    have E:=hermite_eigen_scaled_step m v x hv 0 hm
    simp only [Nat.cast_zero,zero_mul,sub_zero] at E
    rw [E,hermiteEigenSeq,dif_pos hm,hermiteValue]
    simp
    ring
  | more j ih ih2=>
    have E:=hermite_eigen_scaled_step m v x hv (j+1) (by omega)
    rw [show j+1+1=j+2 by omega,show j+1-1=j by omega,ih (by omega),ih2 (by omega)] at E
    rw [E,hermite_value_recurrence]
    push_cast
    ring
/-- The first coordinate cannot vanish in a nonzero eigenvector. -/
theorem hermite_eigen_first_nonzero (m:ℕ) (hm:0<m) (v:Fin m→ℝ) (x:ℝ)
    (hv:hermiteJacobi m *ᵥ v=x • v) (hn:v≠0):v ⟨0,hm⟩≠0:=by
  intro h
  apply hn
  funext j
  have E:=hermite_eigen_scaled_value m hm v x hv (j:ℕ) j.isLt.le
  rw [h,zero_mul,hermiteEigenSeq,dif_pos j.isLt] at E
  have P:Real.sqrt ((j:ℕ).factorial:ℝ)≠0:=by positivity
  simpa using (mul_eq_zero.mp E).resolve_left P
theorem hermite_eigen_boundary (m:ℕ) (hm:0<m) (v:Fin m→ℝ) (x:ℝ)
    (hv:hermiteJacobi m *ᵥ v=x • v) (hn:v≠0):hermiteValue m x=0:=by
  have E:=hermite_eigen_scaled_value m hm v x hv m le_rfl
  rw [hermiteEigenSeq,dif_neg (not_lt_of_ge le_rfl)] at E
  exact (mul_eq_zero.mp E.symm).resolve_left (hermite_eigen_first_nonzero m hm v x hv hn)
/-- No two successive truncations can have eigenvalues with equal squares.
This gives disjoint squared residual supports without a root-count estimate. -/
theorem hermite_eigen_squared_disjoint (m:ℕ) (hm:0<m)
    (v:Fin m→ℝ) (w:Fin (m+1)→ℝ) (x y:ℝ)
    (hv:hermiteJacobi m *ᵥ v=x • v) (hw:hermiteJacobi (m+1) *ᵥ w=y • w)
    (hn:v≠0) (hnw:w≠0):x^2≠y^2:=
  hermite_value_no_squared_common m x y (hermite_eigen_boundary m hm v x hv hn)
    (hermite_eigen_boundary (m+1) (by omega) w y hw hnw)
#print axioms sqrt_factorial_succ
#print axioms hermite_eigen_scaled_step
#print axioms hermite_eigen_scaled_value
#print axioms hermite_eigen_first_nonzero
#print axioms hermite_eigen_boundary
#print axioms hermite_eigen_squared_disjoint
end
end DecisionDispatch
