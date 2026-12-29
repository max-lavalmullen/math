import MathProofs.CorrelationGapTwoSureAffineEqualMainPanel
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

theorem above_sum_shift (r n:ℕ)(α:ℝ)(α0:0 ≤ α)(α1:α ≤ 1):
    aboveSum (r+n) ((r:ℝ)+α)=
      (n:ℝ)*((n:ℝ)+1)/2-α*(n:ℝ):=by
  induction n with
  | zero=>
    rw [Nat.add_zero,above_sum_zero r _ (by linarith only [α0])]
    norm_num
  | succ n ih=>
    unfold aboveSum at ih ⊢
    rw [show r+(n+1)+1=(r+n+1)+1 by omega,sum_range_succ]
    have E:(∑j∈range (r+n+1),max ((j:ℝ)-((r:ℝ)+α)) 0)=
        (n:ℝ)*((n:ℝ)+1)/2-α*(n:ℝ):=ih
    rw [E]
    push_cast
    rw [max_eq_left (show 0 ≤ (r:ℝ)+(n:ℝ)+1-((r:ℝ)+α) by linarith only [α1,show 0 ≤ (n:ℝ) by positivity])]
    ring

theorem triangular_above_shift (r n:ℕ)(α:ℝ)(α0:0 ≤ α)(α1:α ≤ 1):
    triangularAbove (r+n) ((r:ℝ)+α)=
      (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)/6-α*(n:ℝ)*((n:ℝ)+1)/2:=by
  induction n with
  | zero=>
    rw [Nat.add_zero]
    unfold triangularAbove
    have E:(∑m∈range (r+1),aboveSum m ((r:ℝ)+α))=0:=by
      apply sum_eq_zero
      intro m hm
      have M:(m:ℝ) ≤ (r:ℝ):=by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hm)
      exact above_sum_zero m _ (by linarith)
    rw [E]
    norm_num
  | succ n ih=>
    unfold triangularAbove at ih ⊢
    rw [show r+(n+1)+1=(r+n+1)+1 by omega,sum_range_succ,ih]
    have E:=above_sum_shift r (n+1) α α0 α1
    rw [show r+n+1=r+(n+1) by omega,E]
    push_cast
    ring

theorem half_above_shift (r n:ℕ)(α:ℝ)(α0:0 ≤ α)(α1:α ≤ 1):
    halfAbove (r+n) (((r:ℝ)+α)/2)=
      (n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)/12+
      ((r:ℝ)+1-α)*(n:ℝ)*((n:ℝ)+1)/4-
      α*((r:ℝ)+1)*(n:ℝ)/2:=by
  induction n with
  | zero=>
    rw [Nat.add_zero]
    unfold halfAbove
    have E:(∑m∈range (r+1),((m:ℝ)+1)*max ((m:ℝ)/2-((r:ℝ)+α)/2) 0)=0:=by
      apply sum_eq_zero
      intro m hm
      have M:(m:ℝ) ≤ (r:ℝ):=by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [max_eq_right (by linarith only [M,α0]),mul_zero]
    rw [E]
    norm_num
  | succ n ih=>
    unfold halfAbove at ih ⊢
    rw [show r+(n+1)+1=(r+n+1)+1 by omega,sum_range_succ,ih]
    push_cast
    rw [max_eq_left (show 0 ≤ ((r:ℝ)+(n:ℝ)+1)/2-((r:ℝ)+α)/2 by linarith only [α1,show 0 ≤ (n:ℝ) by positivity])]
    ring

#print axioms above_sum_shift
#print axioms triangular_above_shift
#print axioms half_above_shift
end
end MathProofs.TwoSureAffineEnvelope
