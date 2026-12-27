import MathProofs.CorrelationGapBlockFiniteMomentCompression
namespace MathProofs.FiniteMomentCompression
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α:Type*} [Fintype α] [DecidableEq α]

def dotMoment {k:ℕ}(w:Fin k → ℝ)(z:Fin k → ℝ):ℝ:=∑j,w j*z j

theorem expected_dot {k:ℕ}(p:α → ℝ)(φ:α → Fin k → ℝ)(w m:Fin k → ℝ)
    (M:∀j,∑i,p i*φ i j=m j):
    ∑i,p i*dotMoment w (φ i)=dotMoment w m:=by
  unfold dotMoment
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [show ∀i,p i*(w j*φ i j)=w j*(p i*φ i j) by intro i;ring,←mul_sum,M j]

/-- At a breakpoint, an exact exposed moment face cuts the raw optimal
support down to its feasible support. -/
theorem expose_support {k:ℕ}(p:α → ℝ)(φ:α → Fin k → ℝ)(w m:Fin k → ℝ)(S U:Finset α)
    (pn:∀i,0 ≤ p i)(supp:posSupport p ⊆ S)
    (M:∀j,∑i,p i*φ i j=m j)
    (Z:dotMoment w m=0)
    (N:∀i∈S,0 ≤ dotMoment w (φ i))
    (P:∀i∈S,i∉U→0 < dotMoment w (φ i)):
    posSupport p ⊆ U:=by
  have E:=expected_dot p φ w m M
  rw [Z] at E
  have nonneg (i:α):0 ≤ p i*dotMoment w (φ i):=by
    by_cases H:i∈S
    · exact mul_nonneg (pn i) (N i H)
    · have I:p i=0:=by
        by_contra D
        exact H (supp ((mem_posSupport p i).mpr (lt_of_le_of_ne (pn i) (Ne.symm D))))
      rw [I,zero_mul]
  intro i hi
  by_contra H
  have T:=single_le_sum (fun j _=>nonneg j) (mem_univ i)
  rw [E] at T
  have U':0 < p i*dotMoment w (φ i):=mul_pos ((mem_posSupport p i).mp hi) (P i (supp hi) H)
  exact (not_lt_of_ge T) U'

/-- A Farkas witness rules out an entire raw dual face. -/
theorem exclude_support {k:ℕ}(p:α → ℝ)(φ:α → Fin k → ℝ)(w m:Fin k → ℝ)(S:Finset α)
    (pn:∀i,0 ≤ p i)(supp:posSupport p ⊆ S)
    (M:∀j,∑i,p i*φ i j=m j)
    (Z:dotMoment w m<0)
    (N:∀i∈S,0 ≤ dotMoment w (φ i)):False:=by
  have E:=expected_dot p φ w m M
  have nonneg (i:α):0 ≤ p i*dotMoment w (φ i):=by
    by_cases H:i∈S
    · exact mul_nonneg (pn i) (N i H)
    · have I:p i=0:=by
        by_contra D
        exact H (supp ((mem_posSupport p i).mpr (lt_of_le_of_ne (pn i) (Ne.symm D))))
      rw [I,zero_mul]
  have C:0 ≤ ∑i,p i*dotMoment w (φ i):=sum_nonneg fun i _=>nonneg i
  rw [E] at C
  exact (not_lt_of_ge C) Z

#print axioms expected_dot
#print axioms expose_support
#print axioms exclude_support
end
end MathProofs.FiniteMomentCompression
