import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
namespace DecisionDispatch
open Finset
noncomputable section
/-- Alternating partial binomial sum, including endpoints. -/
theorem partial_alt_choose (N L:ℕ) (h:L≤N):
    (∑ j ∈ range (L+1),(-1:ℝ)^j*(Nat.choose (N+1) j:ℝ))=
      (-1:ℝ)^L*(Nat.choose N L:ℝ) := by
  induction L with
  | zero => simp
  | succ L IH =>
    rw [sum_range_succ,IH (by omega),Nat.choose_succ_succ,pow_succ]
    push_cast
    ring
/-- Analytic root of the top-parity slope within a fixed active-tail cell. -/
theorem parity_cell_root (n L q:ℝ) (hn:4≤n) (hL:1≤L) (hU:2*L≤n-2):
    (n+1-2*n*q-2*(1-q)*((n-1)*L-1)/(n-2)=0) ↔
      q=(n-2*L)/(2*(n-1-L)) := by
  have P:n-2≠0:=by linarith
  have H:0<2*(n-1-L):=by linarith
  have E:(n+1-2*n*q-2*(1-q)*((n-1)*L-1)/(n-2))*(n-2)=
      (n-1)*((n-2*L)-2*(n-1-L)*q):=by field_simp;ring
  constructor
  · intro Z
    rw [Z,zero_mul] at E
    have T:((n-2*L)-2*(n-1-L)*q)=0:=by
      exact (mul_eq_zero.mp E.symm).resolve_left (by linarith)
    apply (eq_div_iff H.ne').mpr
    linarith
  · intro Q
    have T:2*(n-1-L)*q=n-2*L:=by
      rw [Q];field_simp
    rw [T,sub_self,mul_zero] at E
    exact (mul_eq_zero.mp E).resolve_right P
theorem parity_root_inside_cell (n L:ℝ) (hn:4≤n) (hL:2≤L) (hU:2*L≤n-2):
    (n-2*L-1)/(2*(n-L-1)) < (n-2*L)/(2*(n-1-L)) ∧
      (n-2*L)/(2*(n-1-L)) < (n-2*L+1)/(2*(n-L)) := by
  have A:0<2*(n-L-1):=by linarith
  have B:0<2*(n-L):=by linarith
  have C:0<2*(n-1-L):=by linarith
  constructor
  · rw [show n-L-1=n-1-L by ring]
    exact (div_lt_div_iff_of_pos_right C).mpr (by linarith)
  · apply (div_lt_div_iff₀ C B).mpr
    nlinarith
#print axioms partial_alt_choose
#print axioms parity_cell_root
#print axioms parity_root_inside_cell
end
end DecisionDispatch
