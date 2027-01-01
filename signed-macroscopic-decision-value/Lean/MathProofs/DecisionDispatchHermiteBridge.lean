import MathProofs.DecisionDispatchJacobiSpectral
import MathProofs.DecisionDispatchHermiteWalk
namespace DecisionDispatch
open Matrix Finset
noncomputable section
/-- The two real symmetric matrix neighbors are the diagonal similarity
of the integer up/down weighted walk. -/
theorem hermite_jacobi_mul_col (m:ℕ) (j:Fin m) (v:Fin m→ℝ):
    (hermiteJacobi m *ᵥ v) j =
      (if h:(j:ℕ)>0 then Real.sqrt (j:ℝ)*v ⟨(j:ℕ)-1,by omega⟩ else 0)+
      (if h:(j:ℕ)+1<m then Real.sqrt ((j:ℝ)+1)*v ⟨(j:ℕ)+1,h⟩ else 0):=by
  classical
  unfold Matrix.mulVec dotProduct hermiteJacobi
  have E(i:Fin m):
    (if (j:ℕ)+1=(i:ℕ) then Real.sqrt (i:ℝ) else if (i:ℕ)+1=(j:ℕ) then Real.sqrt (j:ℝ) else 0)*v i=
    (if (i:ℕ)+1=(j:ℕ) then Real.sqrt (j:ℝ)*v i else 0)+
    (if (j:ℕ)+1=(i:ℕ) then Real.sqrt (i:ℝ)*v i else 0):=by
      split_ifs <;> try ring <;> omega
  simp_rw [E,sum_add_distrib]
  congr 1
  · split_ifs with h
    · let i:Fin m:=⟨(j:ℕ)-1,by omega⟩
      rw [sum_eq_single i]
      · simp only [i,Fin.val_mk,if_pos (by omega : (j:ℕ)-1+1=(j:ℕ))]
      · intro k _ hk
        rw [if_neg]
        intro q;apply hk;apply Fin.ext;dsimp [i];omega
      · simp
    · apply sum_eq_zero
      intro k _
      rw [if_neg];omega
  · split_ifs with h
    · let i:Fin m:=⟨(j:ℕ)+1,h⟩
      rw [sum_eq_single i]
      · simp [i] <;> push_cast <;> ring
      · intro k _ hk
        rw [if_neg]
        intro q;apply hk;apply Fin.ext;dsimp [i];omega
      · simp
    · apply sum_eq_zero
      intro k _
      rw [if_neg]
      have hk:=k.isLt
      omega
/-- The exact integer path count and the symmetric Jacobi matrix power
differ only by the square root of the level factorial. -/
theorem hermite_matrix_walk (m:ℕ) (hm:0<m) (p:ℕ) (j:Fin m):
    ((hermiteJacobi m)^p) j ⟨0,hm⟩=
      (hermiteWalk m p (j:ℕ):ℝ)*Real.sqrt ((j:ℕ).factorial:ℝ):=by
  induction p generalizing j with
  | zero=>
    rw [pow_zero,hermiteWalk]
    by_cases h:(j:ℕ)=0
    · have E:j=⟨0,hm⟩:=Fin.ext h
      subst j
      simp
    · have E:j≠⟨0,hm⟩:=fun a=>h (congrArg Fin.val a)
      simp [Matrix.one_apply,E,h]
  | succ p ih=>
    rw [pow_succ',hermiteWalk,if_pos j.isLt]
    change (hermiteJacobi m *ᵥ fun i=>((hermiteJacobi m)^p) i ⟨0,hm⟩) j=_
    rw [hermite_jacobi_mul_col]
    simp_rw [ih]
    push_cast
    have D:(if h:(j:ℕ)>0 then Real.sqrt (j:ℝ)*((hermiteWalk m p ((j:ℕ)-1):ℝ)*Real.sqrt (((j:ℕ)-1).factorial:ℝ)) else 0)=
      ((if (j:ℕ)=0 then 0 else hermiteWalk m p ((j:ℕ)-1)):ℝ)*Real.sqrt ((j:ℕ).factorial:ℝ):=by
      by_cases h:(j:ℕ)=0
      · simp [h]
      · have hp:0<(j:ℕ):=by omega
        simp only [dif_pos hp,if_neg h]
        have E:Real.sqrt (j:ℝ)*Real.sqrt (((j:ℕ)-1).factorial:ℝ)=Real.sqrt ((j:ℕ).factorial:ℝ):=by
          rw [←Real.sqrt_mul (by positivity)]
          congr 1
          rw [show (j:ℕ)=((j:ℕ)-1)+1 by omega,Nat.factorial_succ]
          push_cast
          ring
        rw [←E]
        ring
    have U:(if h:(j:ℕ)+1<m then Real.sqrt ((j:ℝ)+1)*((hermiteWalk m p ((j:ℕ)+1):ℝ)*Real.sqrt (((j:ℕ)+1).factorial:ℝ)) else 0)=
      ((j:ℝ)+1)*(hermiteWalk m p ((j:ℕ)+1):ℝ)*Real.sqrt ((j:ℕ).factorial:ℝ):=by
      by_cases h:(j:ℕ)+1<m
      · simp only [dif_pos h]
        rw [Nat.factorial_succ]
        push_cast
        rw [Real.sqrt_mul (by positivity : 0≤(j:ℝ)+1)]
        calc
          _ = (Real.sqrt ((j:ℝ)+1))^2*(hermiteWalk m p ((j:ℕ)+1):ℝ)*Real.sqrt ((j:ℕ).factorial:ℝ):=by ring
          _ = _:=by rw [Real.sq_sqrt (by positivity : 0≤(j:ℝ)+1)]
      · rw [dif_neg h,hermite_walk_outside m p ((j:ℕ)+1) hm (by omega)]
        simp
    rw [D,U]
    ring
/-- The abstract spectral laws of two successive truncations match every
lower moment and differ by exactly m! at moment 2m. -/
theorem hermite_spectral_first_deficit (m:ℕ) (hm:0<m):
    ∃ (a α:Fin m→ℝ) (b β:Fin (m+1)→ℝ),
      (∀ i,0≤a i)∧(∑ i,a i=1)∧(∀ i,0≤b i)∧(∑ i,b i=1)∧
      (∀ p<2*m,(∑ i,b i*(β i)^p)=∑ i,a i*(α i)^p)∧
      (∑ i,b i*(β i)^(2*m))=(∑ i,a i*(α i)^(2*m))+(m.factorial:ℝ):=by
  obtain ⟨a,α,an,as,ha⟩:=hermite_jacobi_moment_law m ⟨0,hm⟩
  obtain ⟨b,β,bn,bs,hb⟩:=hermite_jacobi_moment_law (m+1) ⟨0,by omega⟩
  have E(p:ℕ):(∑ i,a i*(α i)^p)=(hermiteWalk m p 0:ℝ):=by
    rw [←ha p,hermite_matrix_walk m hm p ⟨0,hm⟩]
    simp
  have F(p:ℕ):(∑ i,b i*(β i)^p)=(hermiteWalk (m+1) p 0:ℝ):=by
    rw [←hb p,hermite_matrix_walk (m+1) (by omega) p ⟨0,by omega⟩]
    simp
  obtain ⟨H,G⟩:=hermite_walk_first_even_deficit m hm
  refine ⟨a,α,b,β,an,as,bn,bs,?_,?_⟩
  · intro p hp;rw [E,F,H p hp]
  · rw [F,E,G];push_cast;ring
#print axioms hermite_jacobi_mul_col
#print axioms hermite_matrix_walk
#print axioms hermite_spectral_first_deficit
end
end DecisionDispatch
