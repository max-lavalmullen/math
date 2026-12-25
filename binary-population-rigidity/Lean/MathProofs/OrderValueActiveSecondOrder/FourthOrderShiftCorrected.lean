import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedAlgebra
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- Scalar fourth-order cost of a candidate mesoscopic threshold shift.
This is the algebraic optimization; it does not assert that the
candidate expansion holds for any panel. -/
def fourthShiftCorrectedCost (b α s:ℝ):ℝ:=
  13/25-1/(5*b*α^2)+(2/5)*(s^2/(2*b)-α*s/b^2)

theorem fourthShiftCorrectedCost_square (b α s:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b):
    fourthShiftCorrectedCost b α s = -12/25+(s-α/b)^2/(5*b):=by
  unfold fourthShiftCorrectedCost
  have E:s^2/(2*b)-α*s/b^2=(s-α/b)^2/(2*b)-α^2/(2*b^3):=by
    field_simp [bp.ne'] <;> ring
  rw [E,a2]
  have F:(2/5)*(b/(2*b^3))=1/(5*b^2):=by field_simp [bp.ne'] <;> ring
  have G:1/(5*b^2)=1/2:=by rw [b2];norm_num
  rw [mul_sub,F,G]
  ring_nf at G ⊢
  linarith only [G]

theorem fourthShiftCorrectedCost_minimum (b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b):
    fourthShiftCorrectedCost b α (α/b) = -12/25 ∧
    ∀ s:ℝ,-12/25≤fourthShiftCorrectedCost b α s ∧ (fourthShiftCorrectedCost b α s=-12/25 ↔ s=α/b):=by
  refine ⟨?_,?_⟩
  · rw [fourthShiftCorrectedCost_square b α _ bp ap b2 a2];ring
  · intro s
    rw [fourthShiftCorrectedCost_square b α s bp ap b2 a2]
    have N:0≤(s-α/b)^2/(5*b):=by positivity
    constructor
    · linarith
    · constructor
      · intro H
        have E:(s-α/b)^2/(5*b)=0:=by linarith
        have Z:(s-α/b)^2=0:=(div_eq_zero_iff.mp E).resolve_right (by positivity)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp Z)
      · intro H
        rw [H];ring

#print axioms fourthShiftCorrectedCost_square
#print axioms fourthShiftCorrectedCost_minimum
end
end HeterogeneousSure
end OrderValue
