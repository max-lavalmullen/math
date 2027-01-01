import MathProofs.DecisionDispatchHermiteSimple
import MathProofs.DecisionDispatchHermiteBridge
namespace DecisionDispatch
open Matrix Finset
noncomputable section
def spectralNode (m:ℕ) (i:Fin m):ℝ:=((hermite_jacobi_symmetric m).eigenvalues i)^2
def spectralWeight (m:ℕ) (hm:0<m) (i:Fin m):ℝ:=
  (((hermite_jacobi_symmetric m).eigenvectorUnitary:Matrix (Fin m) (Fin m) ℝ) ⟨0,hm⟩ i)^2
theorem spectral_weight_pos (m:ℕ) (hm:0<m) (i:Fin m):0<spectralWeight m hm i:=
  (hermite_spectral_positive_boundary m hm).1 i
theorem spectral_squared_moments (m:ℕ) (hm:0<m) (j:ℕ):
    (∑ i,spectralWeight m hm i*(spectralNode m i)^j)=(hermiteWalk m (2*j) 0:ℝ):=by
  let A:=hermiteJacobi m
  let hA:=hermite_jacobi_symmetric m
  let U:Matrix (Fin m) (Fin m) ℝ:=hA.eigenvectorUnitary
  let ev:=hA.eigenvalues
  let D:Matrix (Fin m) (Fin m) ℝ:=diagonal ev
  have US:U*star U=1:=unitary.coe_mul_star_self hA.eigenvectorUnitary
  have SU:star U*U=1:=unitary.coe_star_mul_self hA.eigenvectorUnitary
  have E:A=U*D*star U:=by simpa [U,D,ev,Function.comp_def] using hA.spectral_theorem
  have P(p:ℕ):A^p=U*D^p*star U:=by
    induction p with
    | zero=>simp [US]
    | succ p ih=>
      rw [pow_succ,pow_succ,ih,E]
      calc
        _ = U*D^p*(star U*U)*D*star U:=by noncomm_ring
        _ = _:=by rw [SU,mul_one];noncomm_ring
  have Q:((A^(2*j)) ⟨0,hm⟩ ⟨0,hm⟩)=∑ i,spectralWeight m hm i*(spectralNode m i)^j:=by
    rw [P]
    unfold D
    rw [diagonal_pow,Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    rw [mul_diagonal,Matrix.star_apply,star_trivial]
    unfold spectralWeight spectralNode
    simp only [Pi.pow_apply,←pow_mul]
    change U ⟨0,hm⟩ i*ev i^(2*j)*U ⟨0,hm⟩ i=U ⟨0,hm⟩ i^2*ev i^(2*j)
    ring
  rw [←Q,hermite_matrix_walk m hm (2*j) ⟨0,hm⟩]
  simp
def mixedNode (s:ℕ) : Fin s ⊕ Fin (s+1)→ℝ:=Sum.elim (spectralNode s) (spectralNode (s+1))
def mixedWeight (s:ℕ) (hs:0<s) (b:ℝ):Fin s ⊕ Fin (s+1)→ℝ:=
  Sum.elim (fun i=>b/(s.factorial:ℝ)*spectralWeight s hs i)
    (fun i=>(1-b/(s.factorial:ℝ))*spectralWeight (s+1) (by omega) i)
theorem mixed_weight_pos (s:ℕ) (hs:0<s) (b:ℝ) (hb:0<b) (hb1:b<(s.factorial:ℝ))
    (i:Fin s ⊕ Fin (s+1)):0<mixedWeight s hs b i:=by
  cases i with
  | inl i=>exact mul_pos (div_pos hb (by positivity)) (spectral_weight_pos s hs i)
  | inr i=>exact mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).2 hb1)) (spectral_weight_pos (s+1) (by omega) i)
theorem mixed_node_nonneg (s:ℕ) (i:Fin s ⊕ Fin (s+1)):0≤mixedNode s i:=by
  cases i <;> exact sq_nonneg _
theorem mixed_squared_moments (s:ℕ) (hs:0<s) (b:ℝ) (j:ℕ) (hj:j≤s):
    (∑ i,mixedWeight s hs b i*(mixedNode s i)^j)=
      (hermiteWalk (s+1) (2*j) 0:ℝ)-(if j=s then b else 0):=by
  rw [Fintype.sum_sum_type]
  simp only [mixedWeight,mixedNode,Sum.elim_inl,Sum.elim_inr,mul_assoc,←mul_sum,spectral_squared_moments]
  obtain ⟨A,B⟩:=hermite_walk_first_even_deficit s hs
  by_cases eq:j=s
  · subst j
    rw [if_pos rfl,B]
    push_cast
    field_simp
    ring
  · rw [if_neg eq,sub_zero,A (2*j) (by omega)]
    ring
#print axioms spectral_weight_pos
#print axioms spectral_squared_moments
#print axioms mixed_weight_pos
#print axioms mixed_node_nonneg
#print axioms mixed_squared_moments
end
end DecisionDispatch
