import MathProofs.DecisionDispatchEvenReadout
import MathProofs.DecisionDispatchEvenPhase
import MathProofs.DecisionDispatchHighOrder
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem even_coefficient_zero_of_cutoff (m L:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m) (hm:2 ≤ m)
    (hr:0 ≤ r) (hd:0 ≤ d) (mass:d+(2*m:ℕ)*r=1) (hL:L < m)
    (inside:∀ j:ℕ,0<j→j ≤ L→0 ≤ 1-2*d-2*r*(j:ℝ))
    (outside:∀ j:ℕ,L<j→j < m→1-2*d-2*r*(j:ℝ) ≤ 0):
    walshCoeff (factScore (J:=J) r d) univ=0 ↔ altTail (2*m) L r d=0 := by
  rw [even_top_coefficient_tail m L r d hn hm hr hd mass hL inside outside]
  have N:((2*m:ℕ):ℝ)≠0:=by positivity
  have T:(4:ℝ)/(2*m:ℕ)≠0:=div_ne_zero (by norm_num) N
  have P:(2:ℝ)^(2*m)≠0:=pow_ne_zero _ (by norm_num)
  constructor
  · intro H
    have Z:= (div_eq_zero_iff.mp H).resolve_right P
    exact (mul_eq_zero.mp Z).resolve_left T
  · intro H;rw [H,mul_zero,zero_div]
theorem even_tail_zero_general (m L:ℕ) (r d:ℝ) (hm:2 ≤ m) (hL:2 ≤ L) (hLm:L < m)
    (mass:d+(2*m:ℕ)*r=1):
    altTail (2*m) L r d=0 ↔
    d+r=(((2*m:ℕ):ℝ)-2*(L:ℝ))/(2*(((2*m:ℕ):ℝ)-1-(L:ℝ))) := by
  let N:=2*m-3
  let K:=L-2
  have E:N+3=2*m:=by dsimp [N];omega
  have F:K+2=L:=by dsimp [K];omega
  have kn:K ≤ N:=by dsimp [K,N];omega
  have hn:4 ≤ N+3:=by omega
  have hu:2*(K+2) ≤ N+1:=by omega
  have H:=even_tail_zero_iff N K r d kn hn hu (by rw [E];exact mass)
  rwa [E,F] at H
theorem even_root_cutoff (m L:ℕ) (r d:ℝ) (hm:2 ≤ m) (hL:2 ≤ L) (hLm:L < m)
    (hr:0 ≤ r) (mass:d+(2*m:ℕ)*r=1)
    (root:d+r=(((2*m:ℕ):ℝ)-2*(L:ℝ))/(2*(((2*m:ℕ):ℝ)-1-(L:ℝ)))):
    (∀ j:ℕ,0<j→j ≤ L→0 ≤ 1-2*d-2*r*(j:ℝ)) ∧
    (∀ j:ℕ,L<j→j < m→1-2*d-2*r*(j:ℝ) ≤ 0) := by
  let n:ℝ:=(2*m:ℕ)
  let l:ℝ:=L
  have n4:4 ≤ n:=by dsimp [n];exact_mod_cast (show 4 ≤ 2*m by omega)
  have l2:2 ≤ l:=by dsimp [l];exact_mod_cast hL
  have ul:2*l ≤ n-2:=by
    have H:((2*L+2:ℕ):ℝ) ≤ ((2*m:ℕ):ℝ):=by exact_mod_cast (show 2*L+2 ≤ 2*m by omega)
    push_cast at H;dsimp [l,n];push_cast;linarith
  have P:n-1≠0:=by linarith
  have P2:n-2≠0:=by linarith
  have rr:r*(n-1)=1-(d+r):=by change d+n*r=1 at mass;nlinarith
  have B:1-2*d-2*r*((n-1)*l-1)/(n-2)=0:=by
    have A: n+1-2*n*(d+r)-2*(1-(d+r))*((n-1)*l-1)/(n-2)=0:=
      (parity_cell_root n l (d+r) n4 (by linarith) ul).mpr root
    have E: (1-2*d-2*r*((n-1)*l-1)/(n-2))*(n-1)=
      n+1-2*n*(d+r)-2*(1-(d+r))*((n-1)*l-1)/(n-2):=by
      rw [←rr]
      field_simp
      change d+n*r=1 at mass
      nlinarith [congrArg (fun t:ℝ=>t*n) mass]
    rw [A] at E
    exact (mul_eq_zero.mp E).resolve_right P
  have T:((n-1)*l-1)/(n-2)=l+(l-1)/(n-2):=by field_simp;ring
  have low:l ≤ ((n-1)*l-1)/(n-2):=by rw [T];exact le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith))
  have high:((n-1)*l-1)/(n-2) ≤ l+1:=by
    rw [T]
    have H:(l-1)/(n-2) ≤ 1:=(div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have Z:1-2*d=2*r*(((n-1)*l-1)/(n-2)):=by rw [←mul_div_assoc];linarith [B]
  constructor
  · intro j jp jL
    have jl:(j:ℝ) ≤ l:=by dsimp [l];exact_mod_cast jL
    have H:=mul_le_mul_of_nonneg_left (jl.trans low) (show 0 ≤ 2*r by linarith)
    linarith
  · intro j Lj jm
    have jl:l+1 ≤ (j:ℝ):=by dsimp [l];exact_mod_cast (show L+1≤j by omega)
    have H:=mul_le_mul_of_nonneg_left (high.trans jl) (show 0 ≤ 2*r by linarith)
    linarith
/-- Complete, unconditional classification of all reentrant zeros of the
even top Fourier coefficient in the admissible symmetric channel. -/
theorem even_top_coefficient_zero_iff (m:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m) (hm:2 ≤ m)
    (hr:0 ≤ r) (hd:0 ≤ d) (mass:d+(2*m:ℕ)*r=1):
    walshCoeff (factScore (J:=J) r d) univ=0 ↔
      1/2 ≤ d+r ∨ ∃ L:ℕ,2 ≤ L ∧ L < m ∧
        d+r=(((2*m:ℕ):ℝ)-2*(L:ℝ))/(2*(((2*m:ℕ):ℝ)-1-(L:ℝ))) := by
  constructor
  · intro H
    by_cases q:1/2 ≤ d+r
    · exact Or.inl q
    · right
      obtain ⟨L,Lm,ins,outs⟩:=active_tail_exists m r d (by omega) hr
      have Z:altTail (2*m) L r d=0:=(even_coefficient_zero_of_cutoff m L r d hn hm hr hd mass Lm ins outs).mp H
      have Lp:0<L:=by
        by_contra! h
        have C:=outs 1 (by omega) (by omega)
        push_cast at C;linarith
      have L2:2 ≤ L:=by
        by_contra! h
        have E:L=1:=by omega
        rw [E,altTail_one] at Z
        have P:((2*m:ℕ):ℝ)≠0:=by positivity
        have Z':1-2*d-2*r=0:=(mul_eq_zero.mp Z).resolve_left (neg_ne_zero.mpr P)
        linarith
      exact ⟨L,L2,Lm,(even_tail_zero_general m L r d hm L2 Lm mass).mp Z⟩
  · rintro (q|⟨L,L2,Lm,root⟩)
    · apply (even_coefficient_zero_of_cutoff m 0 r d hn hm hr hd mass (by omega) (by omega) ?_).mpr
      · simp [altTail]
      · intro j hj _
        have J:1 ≤ (j:ℝ):=by exact_mod_cast (show 1≤j by omega)
        nlinarith [mul_nonneg hr (sub_nonneg.mpr J)]
    · obtain ⟨ins,outs⟩:=even_root_cutoff m L r d hm L2 Lm hr mass root
      exact (even_coefficient_zero_of_cutoff m L r d hn hm hr hd mass Lm ins outs).mpr
        ((even_tail_zero_general m L r d hm L2 Lm mass).mpr root)
#print axioms even_coefficient_zero_of_cutoff
#print axioms even_tail_zero_general
#print axioms even_root_cutoff
#print axioms even_top_coefficient_zero_iff
end
end DecisionDispatch
