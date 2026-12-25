import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericOptimal
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Preserve both exact nonnegative terms in the fourth-order cost. -/
theorem fourth_global_scalar_exact (b α u v h g4 d4:ℝ)
    (bp:0<b)(ap:0<α)(up:0<u)(vp:0<v)(hp:0<h)(b2:b^2=2/5)(a2:α^2=b)
    (Dp:0<5/2+u^2/(2*v)+(5/2)*h/v*u^3+d4*u^4):
    let G:=1-v*u^2/2-u^3/h+g4*u^4
    let D:=5/2+u^2/(2*v)+(5/2)*h/v*u^3+d4*u^4
    (((v-b)/u-h/b)^2/(2*v)+(h-α)^2/(b*h*u)+fourthLowerNumerator b α u v h g4 d4-((2*b/5)*u+(4/(5*α))*u^2)*(5/2)*h/v)/D=
      (2/5-G/D-(2*b/5)*u^2-(4/(5*α))*u^3)/u^4:=by
  dsimp only
  let G:=1-v*u^2/2-(1/h+h/v)*u^3+g4*u^4
  let D:=5/2+u^2/(2*v)+d4*u^4
  let D1:=D+(5/2)*h/v*u^3
  have E:=fourth_exact_normalized_expansion b α u v h g4 d4 bp ap up vp hp b2 a2
  dsimp only at E
  change ((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D-G)/u^4=_ at E
  have Id:((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D1-(G+h/v*u^3))/u^4=
      ((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D-G)/u^4-((2*b/5)*u+(4/(5*α))*u^2)*(5/2)*h/v:=by
    dsimp [D1];field_simp [up.ne',vp.ne',ap.ne'] <;> ring
  have J:(2/5-(G+h/v*u^3)/D1-(2*b/5)*u^2-(4/(5*α))*u^3)/u^4=
      (((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D1-(G+h/v*u^3))/u^4)/D1:=by
    have H:0<D1:=by dsimp [D1,D];convert Dp using 1 <;> ring
    field_simp [up.ne',H.ne'] <;> ring
  have H:0<D1:=by dsimp [D1,D];convert Dp using 1 <;> ring
  have GM: G+h/v*u^3=1-v*u^2/2-u^3/h+g4*u^4:=by dsimp [G];ring
  have DM:D1=5/2+u^2/(2*v)+(5/2)*h/v*u^3+d4*u^4:=by dsimp [D1,D];ring
  rw [←GM,←DM,J,Id,E]
  congr 1
  unfold fourthLowerNumerator
  have K:((v-b)/u)^2/(2*v)-h*((v-b)/u)/(v*b)+h^2/(2*v*b^2)=((v-b)/u-h/b)^2/(2*v):=by
    field_simp [up.ne',vp.ne',bp.ne'] <;> ring
  linarith only [K]


#print axioms fourth_global_scalar_exact
end
end HeterogeneousSure
end OrderValue
