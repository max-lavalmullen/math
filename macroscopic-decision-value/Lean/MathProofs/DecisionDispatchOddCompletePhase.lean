import MathProofs.DecisionDispatchOddClosedTail
import MathProofs.DecisionDispatchEvenComplete
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem odd_coefficient_zero_of_cutoff (m L:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m+1) (hm:2 ≤ m)
    (hr:0 ≤ r) (hd:0 ≤ d) (mass:d+(2*m+1:ℕ)*r=1) (hL:L ≤ m)
    (ins:∀ j:ℕ,0 < j→j ≤ L→0 ≤ 1-2*d-2*r*(j:ℝ))
    (outs:∀ j:ℕ,L < j→j ≤ m→1-2*d-2*r*(j:ℝ) ≤ 0) (i:J):
    walshCoeff (factScore r d) (omitSet i)=0 ↔ oddTail (2*m+1) L r d=0:=by
  have H:=odd_top_coefficient_tail m L r d hn hm hr hd mass hL ins outs i
  have P:(Fintype.card J:ℝ)≠0:=by exact_mod_cast (show Fintype.card J≠0 by omega)
  have N:((2*m+1:ℕ):ℝ)≠0:=by positivity
  have T:(4:ℝ)/(2*m+1:ℕ)≠0:=div_ne_zero (by norm_num) N
  have D:(2:ℝ)^(2*m+1)≠0:=pow_ne_zero _ (by norm_num)
  constructor
  · intro Z
    rw [Z,mul_zero] at H
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp H.symm).resolve_right D)).resolve_left T
  · intro Z
    rw [Z,mul_zero,zero_div] at H
    exact (mul_eq_zero.mp H).resolve_left P
theorem odd_tail_q_expression (n:ℕ) (l r d:ℝ) (mass:d+(n:ℝ)*r=1):
    ((1-2*d)*oddX n l-2*r*oddY n l)*((n:ℝ)-1)=
      oddX n l*((n:ℝ)+1-2*(n:ℝ)*(d+r))-2*(1-(d+r))*oddY n l:=by
  have A:(1-2*d)*((n:ℝ)-1)=(n:ℝ)+1-2*(n:ℝ)*(d+r):=by nlinarith
  have B:r*((n:ℝ)-1)=1-(d+r):=by nlinarith
  calc
    _= oddX n l*((1-2*d)*((n:ℝ)-1))-2*(r*((n:ℝ)-1))*oddY n l:=by ring
    _=_:=by rw [A,B]
theorem odd_tail_zero_general (m L:ℕ) (r d:ℝ) (hm:2 ≤ m) (hL:2 ≤ L) (hLm:L ≤ m)
    (mass:d+(2*m+1:ℕ)*r=1):
    oddTail (2*m+1) L r d=0 ↔ L < m ∧ d+r=oddRoot (2*m+1:ℕ) L:=by
  let n:=2*m+1
  have N:5 ≤ n:=by dsimp [n];omega
  have H5:(5:ℝ) ≤ (n:ℝ):=by exact_mod_cast N
  have P:(n:ℝ)-1≠0:=by linarith
  have A:=alt_moments_closed (r:=r) (d:=d) n L (by omega) hL (by dsimp [n];omega)
  have B:=alt_base_ne n L (by omega) (by dsimp [n];omega) (by omega)
  have E:=odd_tail_q_expression n L r d mass
  change oddTail n L r d=0 ↔ _
  rw [A,mul_eq_zero]
  have T:((1-2*d)*oddX n L-2*r*oddY n L)=0 ↔
    oddX n L*((n:ℝ)+1-2*(n:ℝ)*(d+r))-2*(1-(d+r))*oddY n L=0:=by
    rw [←E,mul_eq_zero];simp [P]
  rw [or_iff_right B,T]
  by_cases h:L < m
  · have N7:(7:ℝ) ≤ (n:ℝ):=by exact_mod_cast (show 7 ≤ n by dsimp [n];omega)
    have L2:(2:ℝ) ≤ (L:ℝ):=by exact_mod_cast hL
    have U:(2:ℝ)*L ≤ (n:ℝ)-3:=by
      have Z:((2*L+3:ℕ):ℝ) ≤ (n:ℝ):=by exact_mod_cast (show 2*L+3 ≤ n by dsimp [n];omega)
      push_cast at Z;linarith
    simpa [h,n] using odd_interior_cell_root (n:ℝ) L (d+r) N7 L2 U
  · have U:2*(L:ℝ)=(n:ℝ)-1:=by
      have Z:((2*L+1:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast (show 2*L+1=n by dsimp [n];omega)
      push_cast at Z;linarith
    rw [odd_last_cell_nonzero (n:ℝ) L (d+r) (by exact_mod_cast N) U]
    have Z:-( (n:ℝ)-1)/((n:ℝ)-2)≠0:=div_ne_zero (neg_ne_zero.mpr P) (by linarith)
    exact ⟨fun hz=>False.elim (Z hz),fun hz=>False.elim (h hz.1)⟩
theorem odd_tail_one (n:ℕ) (r d:ℝ):
    oddTail n 1 r d=-(n:ℝ)*((n:ℝ)-2)*(1-2*d-2*r):=by simp [oddTail]
theorem odd_root_cutoff (m L:ℕ) (r d:ℝ) (hL:2 ≤ L) (hLm:L < m) (hr:0 ≤ r)
    (mass:d+(2*m+1:ℕ)*r=1) (root:d+r=oddRoot (2*m+1:ℕ) L):
    (∀ j:ℕ,0 < j→j ≤ L→0 ≤ 1-2*d-2*r*(j:ℝ))∧
    (∀ j:ℕ,L < j→j ≤ m→1-2*d-2*r*(j:ℝ) ≤ 0):=by
  let n:ℝ:=(2*m+1:ℕ)
  let l:ℝ:=L
  have n7:7 ≤ n:=by dsimp [n];exact_mod_cast (show 7 ≤ 2*m+1 by omega)
  have l2:2 ≤ l:=by dsimp [l];exact_mod_cast hL
  have U:2*l ≤ n-3:=by
    have Z:((2*L+3:ℕ):ℝ) ≤ ((2*m+1:ℕ):ℝ):=by exact_mod_cast (show 2*L+3 ≤ 2*m+1 by omega)
    dsimp [l,n];push_cast at *;linarith
  obtain ⟨A,B⟩:=odd_root_inside_cell n l n7 l2 U
  change d+r=oddRoot n l at root
  rw [←root] at A B
  have a:= (div_lt_iff₀ (show 0 < 2*(n-l-1) by linarith)).mp A
  have b:= (lt_div_iff₀ (show 0 < 2*(n-l) by linarith)).mp B
  change d+n*r=1 at mass
  have E: (n+1-2*n*(d+r)-2*(1-(d+r))*l)=(n-1)*(1-2*d-2*r*l):=by
    have H:=congrArg (fun t:ℝ=> t*l) mass
    have G:=congrArg (fun t:ℝ=> t*n) mass
    nlinarith
  have F: (n+1-2*n*(d+r)-2*(1-(d+r))*(l+1))=(n-1)*(1-2*d-2*r*(l+1)):=by
    have H:=congrArg (fun t:ℝ=> t*(l+1)) mass
    have G:=congrArg (fun t:ℝ=> t*n) mass
    nlinarith
  have P:0 ≤ 1-2*d-2*r*l:=by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < n-1)
    rw [←E];nlinarith
  have Q:1-2*d-2*r*(l+1) ≤ 0:=by
    apply nonpos_of_mul_nonpos_right _ (by linarith : 0 < n-1)
    rw [←F];nlinarith
  constructor
  · intro j _ hj
    have H:(j:ℝ) ≤ l:=by dsimp [l];exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left H hr]
  · intro j hj _
    have H:l+1 ≤ (j:ℝ):=by dsimp [l];exact_mod_cast (show L+1 ≤ j by omega)
    nlinarith [mul_le_mul_of_nonneg_left H hr]
/-- Complete odd high-order phase diagram. -/
theorem odd_top_coefficient_zero_iff (m:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m+1) (hm:2 ≤ m)
    (hr:0 ≤ r) (hd:0 ≤ d) (mass:d+(2*m+1:ℕ)*r=1) (i:J):
    walshCoeff (factScore r d) (omitSet i)=0 ↔
      1/2 ≤ d+r ∨ ∃ L:ℕ,2 ≤ L ∧ L < m ∧ d+r=oddRoot (2*m+1:ℕ) L:=by
  constructor
  · intro H
    by_cases q:1/2 ≤ d+r
    · exact Or.inl q
    · right
      obtain ⟨L,Lm,ins,outs⟩:=active_tail_exists (m+1) r d (by omega) hr
      have out:∀ j:ℕ,L < j → j ≤ m → 1-2*d-2*r*(j:ℝ) ≤ 0:=by intro j hj hjm;exact outs j hj (by omega)
      have Z:oddTail (2*m+1) L r d=0:=(odd_coefficient_zero_of_cutoff m L r d hn hm hr hd mass (by omega) ins out i).mp H
      have Lp:0 < L:=by
        by_contra! h
        have C:=out 1 (by omega) (by omega)
        push_cast at C;linarith
      have L2:2 ≤ L:=by
        by_contra! h
        have E:L=1:=by omega
        rw [E,odd_tail_one] at Z
        have P:((2*m+1:ℕ):ℝ)≠0:=by positivity
        have Q:((2*m+1:ℕ):ℝ)-2≠0:=by
          have h:((5:ℕ):ℝ)≤((2*m+1:ℕ):ℝ):=by exact_mod_cast (show 5≤2*m+1 by omega)
          push_cast at h ⊢;linarith
        have Z':1-2*d-2*r=0:=(mul_eq_zero.mp Z).resolve_left (mul_ne_zero (neg_ne_zero.mpr P) Q)
        linarith
      obtain ⟨A,B⟩:=(odd_tail_zero_general m L r d hm L2 (by omega) mass).mp Z
      exact ⟨L,L2,A,B⟩
  · rintro (q|⟨L,L2,Lm,root⟩)
    · apply (odd_coefficient_zero_of_cutoff m 0 r d hn hm hr hd mass (by omega) (by omega) ?_ i).mpr
      · simp [oddTail]
      · intro j hj _
        have J:1 ≤ (j:ℝ):=by exact_mod_cast (show 1≤j by omega)
        nlinarith [mul_nonneg hr (sub_nonneg.mpr J)]
    · obtain ⟨ins,outs⟩:=odd_root_cutoff m L r d L2 Lm hr mass root
      exact (odd_coefficient_zero_of_cutoff m L r d hn hm hr hd mass (by omega) ins outs i).mpr
        ((odd_tail_zero_general m L r d hm L2 (by omega) mass).mpr ⟨Lm,root⟩)
#print axioms odd_top_coefficient_zero_iff
#print axioms odd_coefficient_zero_of_cutoff
#print axioms odd_tail_q_expression
#print axioms odd_tail_zero_general
#print axioms odd_tail_one
#print axioms odd_root_cutoff
end
end DecisionDispatch
