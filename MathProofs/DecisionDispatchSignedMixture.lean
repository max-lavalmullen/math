import MathProofs.DecisionDispatchSignedSpectra
namespace DecisionDispatch
open Matrix Finset
noncomputable section
theorem hermite_walk_odd_zero (m r j:ℕ) (h:Odd (r+j)):hermiteWalk m r j=0:=by
  induction r generalizing j with
  | zero=>
    have z:j≠0:=by rintro rfl;simp at h
    simp [hermiteWalk,z]
  | succ r ih=>
    rw [hermiteWalk]
    split_ifs with H Z
    · subst j
      rw [ih 1 (by simpa [Nat.add_assoc] using h)] <;> ring
    · rw [ih (j-1) (by obtain ⟨k,hk⟩:=h; refine ⟨k-1,?_⟩;omega),ih (j+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)]
      all_goals ring
    · rfl
def signedSpecNode (s:ℕ) (v:ℝ):((Fin s⊕Fin (s+1))⊕Fin (s+2))→ℝ:=
  Sum.elim (Sum.elim (fun i=>Real.sqrt v*(hermite_jacobi_symmetric s).eigenvalues i)
      (fun i=>Real.sqrt v*(hermite_jacobi_symmetric (s+1)).eigenvalues i))
    (fun i=>Real.sqrt v*(hermite_jacobi_symmetric (s+2)).eigenvalues i)
def signedSpecWeight (s:ℕ) (hs:0<s) (r:ℝ):((Fin s⊕Fin (s+1))⊕Fin (s+2))→ℝ:=
  Sum.elim (Sum.elim (fun i=>r*spectralWeight s hs i)
     (fun i=>((1-r)/2)*spectralWeight (s+1) (by omega) i))
    (fun i=>((1-r)/2)*spectralWeight (s+2) (by omega) i)
theorem signed_spec_weight_pos (s:ℕ) (hs:0<s) (r:ℝ) (hr:0<r) (hr1:r<1)
    (i:((Fin s⊕Fin (s+1))⊕Fin (s+2))):0<signedSpecWeight s hs r i:=by
  rcases i with (i|i)|i
  · exact mul_pos hr (spectral_weight_pos s hs i)
  · exact mul_pos (by linarith) (spectral_weight_pos (s+1) (by omega) i)
  · exact mul_pos (by linarith) (spectral_weight_pos (s+2) (by omega) i)
/-- Three adjacent spectral blocks realize the signed residual
Gaussian moments through the full odd order, with a strict deficit
at degree 2s only. -/
theorem signed_spec_moment (s:ℕ) (hs:0<s) (v r:ℝ) (hv:0≤v) (j:ℕ) (hj:j≤2*s+1):
    ∑ i,signedSpecWeight s hs r i*(signedSpecNode s v i)^j=
      (Real.sqrt v)^j*(hermiteWalk (s+1) j 0:ℝ)-
      (if j=2*s then r*(s.factorial:ℝ)*v^s else 0):=by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [signedSpecNode,signedSpecWeight,Sum.elim_inl,Sum.elim_inr,mul_pow]
  have E(m:ℕ)(hm:0<m)(a:ℝ):
      (∑ i:Fin m,a*spectralWeight m hm i*(Real.sqrt v^j*((hermite_jacobi_symmetric m).eigenvalues i)^j))=
        a*Real.sqrt v^j*(hermiteWalk m j 0:ℝ):=by
    rw [←spectral_signed_moments m hm j,mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E s hs r,E (s+1) (by omega),E (s+2) (by omega)]
  have A:=hermite_walk_agree (s+1) j 0 (by omega) (by omega) (by omega)
  rw [A]
  by_cases h:j<2*s
  · rw [if_neg (by omega),hermite_walk_agree s j 0 hs (by omega) (by omega) |>.symm]
    ring
  · have B:j=2*s∨j=2*s+1:=by omega
    rcases B with B|B
    · subst j
      simp only [if_pos rfl]
      have M:=hermite_walk_first_even_deficit s hs
      rw [M.2,Nat.cast_add,pow_mul (Real.sqrt v) 2 s,Real.sq_sqrt hv]
      simp;ring
    · subst j
      rw [if_neg (by omega),hermite_walk_odd_zero s _ 0 (by simp [Odd] <;> omega),hermite_walk_odd_zero (s+1) _ 0 (by simp [Odd] <;> omega)]
      push_cast;ring
#print axioms hermite_walk_odd_zero
#print axioms signed_spec_weight_pos
#print axioms signed_spec_moment
end
end DecisionDispatch
