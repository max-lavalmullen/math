import MathProofs.CorrelationGapTwoSureAffineEqualFloor
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

theorem pos_interp_integer (j r:ℕ)(a:ℝ)(A0:0 ≤ a)(A1:a ≤ 1):
    max ((j:ℝ)-((r:ℝ)+a)) 0=
      (1-a)*max ((j:ℝ)-(r:ℝ)) 0+a*max ((j:ℝ)-((r:ℝ)+1)) 0:=by
  by_cases J:j ≤ r
  · have E:(j:ℝ) ≤ (r:ℝ):=by exact_mod_cast J
    rw [max_eq_right (by linarith only [E,A0]),max_eq_right (by linarith only [E]),
        max_eq_right (by linarith only [E])]
    ring
  · have E:(r:ℝ)+1 ≤ (j:ℝ):=by exact_mod_cast (show r+1 ≤ j by omega)
    rw [max_eq_left (by linarith only [E,A1]),max_eq_left (by linarith only [E]),
        max_eq_left (by linarith only [E])]
    ring

theorem above_sum_interp_integer (m r:ℕ)(a:ℝ)(A0:0 ≤ a)(A1:a ≤ 1):
    aboveSum m ((r:ℝ)+a)=(1-a)*aboveSum m r+a*aboveSum m ((r:ℝ)+1):=by
  unfold aboveSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  exact pos_interp_integer j r a A0 A1

theorem triangle_interp_integer (k r:ℕ)(a:ℝ)(A0:0 ≤ a)(A1:a ≤ 1):
    triangularAbove k ((r:ℝ)+a)=(1-a)*triangularAbove k r+a*triangularAbove k ((r:ℝ)+1):=by
  unfold triangularAbove
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  exact above_sum_interp_integer m r a A0 A1

theorem half_pos_interp (j r:ℕ)(a:ℝ)(A0:0 ≤ a)(A1:a ≤ 1):
    max ((j:ℝ)/2-((r:ℝ)+a)/2) 0=
      (1-a)*max ((j:ℝ)/2-(r:ℝ)/2) 0+a*max ((j:ℝ)/2-((r:ℝ)+1)/2) 0:=by
  by_cases J:j ≤ r
  · have E:(j:ℝ) ≤ (r:ℝ):=by exact_mod_cast J
    rw [max_eq_right (by linarith only [E,A0]),max_eq_right (by linarith only [E]),
        max_eq_right (by linarith only [E])]
    ring
  · have E:(r:ℝ)+1 ≤ (j:ℝ):=by exact_mod_cast (show r+1 ≤ j by omega)
    rw [max_eq_left (by linarith only [E,A1]),max_eq_left (by linarith only [E]),
        max_eq_left (by linarith only [E])]
    ring

theorem half_interp (k r:ℕ)(a:ℝ)(A0:0 ≤ a)(A1:a ≤ 1):
    halfAbove k (((r:ℝ)+a)/2)=(1-a)*halfAbove k ((r:ℝ)/2)+a*halfAbove k (((r:ℝ)+1)/2):=by
  unfold halfAbove
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [half_pos_interp j r a A0 A1]
  ring

/-- The same half-grid segment lies inside an integer-grid segment for A. -/
theorem triangle_interp_half (k r:ℕ)(a:ℝ)(A0:0 ≤ a)(A1:a ≤ 1):
    triangularAbove k (((r:ℝ)+a)/2)=
      (1-a)*triangularAbove k ((r:ℝ)/2)+a*triangularAbove k (((r:ℝ)+1)/2):=by
  unfold triangularAbove aboveSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have H:=half_pos_interp (2*j) r a A0 A1
  push_cast at H
  have E:(2*(j:ℝ))/2=(j:ℝ):=by ring
  rwa [E] at H

def gridObjective (k:ℕ)(r U D:ℝ):ℝ:=
    (1-r)*triangularAbove k D-halfAbove k D-triangularAbove k U-
      r*countNorm k*((k:ℝ)/2+U+D)

theorem grid_rectangle_interp (k p q:ℕ)(r a b:ℝ)
    (A0:0 ≤ a)(A1:a ≤ 1)(B0:0 ≤ b)(B1:b ≤ 1):
    gridObjective k r ((p:ℝ)+a) (((q:ℝ)+b)/2)=
      (1-a)*(1-b)*gridObjective k r p ((q:ℝ)/2)+
      a*(1-b)*gridObjective k r ((p:ℝ)+1) ((q:ℝ)/2)+
      (1-a)*b*gridObjective k r p (((q:ℝ)+1)/2)+
      a*b*gridObjective k r ((p:ℝ)+1) (((q:ℝ)+1)/2):=by
  unfold gridObjective
  rw [triangle_interp_integer k p a A0 A1,triangle_interp_half k q b B0 B1,half_interp k q b B0 B1]
  ring

theorem grid_corner_nonneg (k p q:ℕ)(r a b:ℝ)(A0:0 ≤ a)(A1:a ≤ 1)(B0:0 ≤ b)(B1:b ≤ 1)
    (H:0 ≤ gridObjective k r ((p:ℝ)+a) (((q:ℝ)+b)/2)):
    0 ≤ gridObjective k r p ((q:ℝ)/2) ∨
      0 ≤ gridObjective k r ((p:ℝ)+1) ((q:ℝ)/2) ∨
      0 ≤ gridObjective k r p (((q:ℝ)+1)/2) ∨
      0 ≤ gridObjective k r ((p:ℝ)+1) (((q:ℝ)+1)/2):=by
  rw [grid_rectangle_interp k p q r a b A0 A1 B0 B1] at H
  by_contra N
  push_neg at N
  obtain ⟨N1,N2,N3,N4⟩:=N
  let w1:ℝ:=(1-a)*(1-b)
  let w2:ℝ:=a*(1-b)
  let w3:ℝ:=(1-a)*b
  let w4:ℝ:=a*b
  have W1:0 ≤ w1:=mul_nonneg (sub_nonneg.mpr A1) (sub_nonneg.mpr B1)
  have W2:0 ≤ w2:=mul_nonneg A0 (sub_nonneg.mpr B1)
  have W3:0 ≤ w3:=mul_nonneg (sub_nonneg.mpr A1) B0
  have W4:0 ≤ w4:=mul_nonneg A0 B0
  have W:w1+w2+w3+w4=1:=by unfold w1 w2 w3 w4;ring
  let t:=max (max (gridObjective k r p ((q:ℝ)/2)) (gridObjective k r ((p:ℝ)+1) ((q:ℝ)/2)))
      (max (gridObjective k r p (((q:ℝ)+1)/2)) (gridObjective k r ((p:ℝ)+1) (((q:ℝ)+1)/2)))
  have T:t < 0:=max_lt (max_lt N1 N2) (max_lt N3 N4)
  have M1:=mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _) :
      gridObjective k r p ((q:ℝ)/2) ≤ t) W1
  have M2:=mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _) :
      gridObjective k r ((p:ℝ)+1) ((q:ℝ)/2) ≤ t) W2
  have M3:=mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _) :
      gridObjective k r p (((q:ℝ)+1)/2) ≤ t) W3
  have M4:=mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _) :
      gridObjective k r ((p:ℝ)+1) (((q:ℝ)+1)/2) ≤ t) W4
  change 0 ≤ w1*gridObjective k r p ((q:ℝ)/2)+w2*gridObjective k r ((p:ℝ)+1) ((q:ℝ)/2)+
    w3*gridObjective k r p (((q:ℝ)+1)/2)+w4*gridObjective k r ((p:ℝ)+1) (((q:ℝ)+1)/2) at H
  nlinarith only [H,W,T,M1,M2,M3,M4]

#print axioms triangle_interp_integer
#print axioms half_interp
#print axioms triangle_interp_half
#print axioms grid_rectangle_interp
#print axioms grid_corner_nonneg
end
end MathProofs.TwoSureAffineEnvelope
