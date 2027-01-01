import MathProofs.DecisionDispatchParityTail
namespace DecisionDispatch
open Finset
noncomputable section
/-- A monotone active set has one cutoff, including the empty case. -/
theorem active_tail_exists (m:ℕ) (r d:ℝ) (hm:0 < m) (hr:0 ≤ r):
    ∃ L:ℕ,L < m ∧
      (∀ j:ℕ,0<j→j ≤ L→0 ≤ 1-2*d-2*r*(j:ℝ)) ∧
      (∀ j:ℕ,L<j→j < m→1-2*d-2*r*(j:ℝ) ≤ 0) := by
  classical
  let S:Finset ℕ:=(range m).filter fun j=>j=0 ∨ 0<1-2*d-2*r*(j:ℝ)
  have ne:S.Nonempty:=⟨0,by simp [S,hm]⟩
  let L:=S.max' ne
  have hL:L∈S:=max'_mem S ne
  have Lm:L < m:=(mem_range.mp (mem_filter.mp hL).1)
  refine ⟨L,Lm,?_,?_⟩
  · intro j jpos jL
    rcases (mem_filter.mp hL).2 with hz|hp
    · omega
    · have E:(j:ℝ) ≤ (L:ℝ):=by exact_mod_cast jL
      have H:=mul_le_mul_of_nonneg_left E hr
      linarith
  · intro j Lj jm
    by_contra! h
    have jS:j∈S:=mem_filter.mpr ⟨mem_range.mpr jm,Or.inr h⟩
    have J:j ≤ L:=le_max' S _ jS
    omega
/-- Exact finite-cell coefficient zero condition in the physical channel
normalization q=d+r. The cutoff includes boundary equalities. -/
theorem even_tail_zero_iff (N K:ℕ) (r d:ℝ) (hK:K ≤ N)
    (hn:4 ≤ N+3) (hu:2*(K+2) ≤ N+1)
    (mass:d+(N+3:ℕ)*r=1):
    altTail (N+3) (K+2) r d=0 ↔
      d+r=(((N+3:ℕ):ℝ)-2*(K+2:ℕ))/(2*(((N+3:ℕ):ℝ)-1-(K+2:ℕ))) := by
  rw [altTail_closed_succ N K hK]
  have h1:(-1:ℝ)^(K+2)≠0:=pow_ne_zero _ (by norm_num)
  have h2:((N+3:ℕ):ℝ)≠0:=by positivity
  have h3:(Nat.choose (N+1) (K+1):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega:K+1 ≤ N+1)).ne'
  rw [mul_eq_zero,or_iff_right (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  let n:ℝ:=(N+3:ℕ)
  let l:ℝ:=(K+2:ℕ)
  let q:=d+r
  have n4:4 ≤ n:=by unfold n;exact_mod_cast hn
  have l1:1 ≤ l:=by unfold l;exact_mod_cast (show 1 ≤ K+2 by omega)
  have ul:2*l ≤ n-2:=by
    have H:((2*(K+2)+2:ℕ):ℝ) ≤ ((N+3:ℕ):ℝ):=by exact_mod_cast (show 2*(K+2)+2 ≤ N+3 by omega)
    push_cast at H;unfold l n;push_cast;linarith
  have m:d+n*r=1:=by exact mass
  have p:n-1≠0:=by linarith
  have p2:n-2≠0:=by linarith
  have rr:r=(1-q)/(n-1):=by
    apply (eq_div_iff p).mpr
    dsimp [q];nlinarith
  have E:1-2*d-2*r*(((N+2:ℕ):ℝ)*(K+1:ℕ)/(N+1:ℕ)+1)=
      (n+1-2*n*q-2*(1-q)*((n-1)*l-1)/(n-2))/(n-1):=by
    have A:((N+2:ℕ):ℝ)=n-1:=by unfold n;push_cast;ring
    have B:((N+1:ℕ):ℝ)=n-2:=by unfold n;push_cast;ring
    have C:((K+1:ℕ):ℝ)=l-1:=by unfold l;push_cast;ring
    rw [A,B,C]
    have dd:d=q-r:=by dsimp [q];ring
    rw [dd,rr]
    field_simp
    ring
  rw [E]
  have H:=parity_cell_root n l q n4 l1 ul
  constructor
  · intro Z
    exact H.mp ((div_eq_zero_iff.mp Z).resolve_right p)
  · intro Z
    rw [H.mpr Z,zero_div]
#print axioms active_tail_exists
#print axioms even_tail_zero_iff
end
end DecisionDispatch
