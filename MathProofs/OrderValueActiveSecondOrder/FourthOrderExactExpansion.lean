import MathProofs.OrderValueActiveSecondOrder.FourthOrderShiftCorrected
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Stable fourth-order cancellation in normalized variables. The
quadratic residual in the high-label fraction is explicit, rather than
hidden inside a formal series. -/
theorem fourth_exact_normalized_expansion (b α u v h g4 d4:ℝ)
    (bp:0<b)(ap:0<α)(up:0<u)(vp:0<v)(hp:0<h)(b2:b^2=2/5)(a2:α^2=b):
    let G:ℝ:=1-v*u^2/2-(1/h+h/v)*u^3+g4*u^4
    let D:ℝ:=5/2+u^2/(2*v)+d4*u^4
    ((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D-G)/u^4 =
      ((v-b)/u)^2/(2*v)+(h-α)^2/(b*h*u)-h*((v-b)/u)/(v*b)+
      (2/5)*d4-g4-b/(5*v)-2*u/(5*α*v)-((2*b/5)*u^2+(4/(5*α))*u^3)*d4:=by
  dsimp only
  have E:v/2+1/(5*v)-b=(v-b)^2/(2*v):=by
    rw [show 1/(5*v)=b^2/(2*v) by rw [b2];ring]
    field_simp [vp.ne'] <;> ring
  have F:1/h+h/v-2/α=(h-α)^2/(b*h)-h*(v-b)/(v*b):=by
    have H:α≠0:=ap.ne'
    field_simp [hp.ne',vp.ne',bp.ne',H]
    rw [←a2]
    ring
  calc
    _=(v/2+1/(5*v)-b)/u^2+(1/h+h/v-2/α)/u+
      (2/5)*d4-g4-b/(5*v)-2*u/(5*α*v)-((2*b/5)*u^2+(4/(5*α))*u^3)*d4:=by
        field_simp [up.ne',hp.ne',vp.ne',ap.ne'] <;> ring
    _=_:=by rw [E,F];field_simp [up.ne',hp.ne',vp.ne',bp.ne'] <;> ring

/-- The limiting numerator, divided by the limiting revealed value.
This exact algebra is independent of the convergence proof. -/
theorem fourth_limit_scalar (b α s:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b):
    (s^2/(2*b)-α*s/(b*b)+(2/5)*(15/2)-(3/2+1/(2*b*α^2))-b/(5*b))/(5/2)=
      fourthShiftCorrectedCost b α s:=by
  unfold fourthShiftCorrectedCost
  field_simp [bp.ne',ap.ne'] <;> ring

/-- The normalized expansion transfers any verified witness remainder
limits to the exact fourth-order cost. In particular, bounded rounding
errors in the threshold are harmless; the crossing shift survives. -/
theorem fourth_normalized_limit {ι:Type*}{l:Filter ι}
    (b α s:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (u v h g4 d4:ι→ℝ)
    (U:Tendsto u l (𝓝 0))(V:Tendsto v l (𝓝 b))(H:Tendsto h l (𝓝 α))
    (S:Tendsto (fun n=>(v n-b)/u n) l (𝓝 s))
    (W:Tendsto (fun n=>(h n-α)^2/u n) l (𝓝 0))
    (G:Tendsto g4 l (𝓝 (3/2+1/(2*b*α^2))))(D:Tendsto d4 l (𝓝 (15/2)))
    (pos:∀ᶠ n in l,0<u n ∧ 0<v n ∧ 0<h n):
    Tendsto (fun n=>(2/5-(1-v n*(u n)^2/2-(1/h n+h n/v n)*(u n)^3+g4 n*(u n)^4)/
      (5/2+(u n)^2/(2*v n)+d4 n*(u n)^4)-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4)
      l (𝓝 (fourthShiftCorrectedCost b α s)):=by
  have K1:Tendsto (fun n=>((v n-b)/u n)^2/(2*v n)) l (𝓝 (s^2/(2*b))):=
    (S.pow 2).div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity)
  have K2:Tendsto (fun n=>(h n-α)^2/(b*h n*u n)) l (𝓝 0):=by
    have X:=W.div ((tendsto_const_nhds (x:=b)).mul H) (by positivity)
    apply (show Tendsto (fun n=>(h n-α)^2/u n/(b*h n)) l (𝓝 0) by simpa using X).congr'
    exact Filter.Eventually.of_forall (fun n=>by change (h n-α)^2/u n/(b*h n)=(h n-α)^2/(b*h n*u n);rw [div_div];congr 1;ring)
  have K3:Tendsto (fun n=>h n*((v n-b)/u n)/(v n*b)) l (𝓝 (α*s/(b*b))):=
    (H.mul S).div (V.mul (tendsto_const_nhds (x:=b))) (by positivity)
  have K4:Tendsto (fun n=>(2/5:ℝ)*d4 n) l (𝓝 ((2/5)*(15/2))):=(tendsto_const_nhds (x:=(2/5:ℝ))).mul D
  have K5:Tendsto (fun n=>b/(5*v n)) l (𝓝 (b/(5*b))):=
    (tendsto_const_nhds (x:=b)).div ((tendsto_const_nhds (x:=(5:ℝ))).mul V) (by positivity)
  have K6:Tendsto (fun n=>2*u n/(5*α*v n)) l (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul U).div ((tendsto_const_nhds (x:=5*α)).mul V) (by positivity)
  have K7:Tendsto (fun n=>((2*b/5)*(u n)^2+(4/(5*α))*(u n)^3)*d4 n) l (𝓝 0):=by
    simpa using ((((tendsto_const_nhds (x:=2*b/5)).mul (U.pow 2)).add ((tendsto_const_nhds (x:=4/(5*α))).mul (U.pow 3))).mul D)
  have DEN:Tendsto (fun n=>5/2+(u n)^2/(2*v n)+d4 n*(u n)^4) l (𝓝 (5/2:ℝ)):=by
    simpa using (((tendsto_const_nhds (x:=(5/2:ℝ))).add ((U.pow 2).div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity))).add (D.mul (U.pow 4)))
  have NUM:=((((((K1.add K2).sub K3).add K4).sub G).sub K5).sub K6).sub K7
  have Q:=NUM.div DEN (by norm_num)
  rw [show (s^2/(2*b)+0-α*s/(b*b)+(2/5)*(15/2)-(3/2+1/(2*b*α^2))-b/(5*b)-0-0)/(5/2)=fourthShiftCorrectedCost b α s by
    simpa only [add_zero,sub_zero] using fourth_limit_scalar b α s bp ap b2 a2] at Q
  apply Q.congr'
  have nz:∀ᶠ n in l,5/2+(u n)^2/(2*v n)+d4 n*(u n)^4≠0:=DEN.eventually_ne (by norm_num)
  filter_upwards [pos,nz] with n hn dn
  have L:=fourth_exact_normalized_expansion b α (u n) (v n) (h n) (g4 n) (d4 n) bp ap hn.1 hn.2.1 hn.2.2 b2 a2
  dsimp only at L
  dsimp only [Pi.div_apply] 
  rw [←L]
  let Z:ℝ:=5/2+(u n)^2/(2*v n)+d4 n*(u n)^4
  change ((2/5-2*b/5*(u n)^2-4/(5*α)*(u n)^3)*Z-_)/(u n)^4/Z=_
  rw [div_div,mul_comm ((u n)^4) Z,←div_div,sub_div,mul_div_cancel_right₀ _ dn]
  ring

#print axioms fourth_normalized_limit
#print axioms fourth_exact_normalized_expansion
#print axioms fourth_limit_scalar
end
end HeterogeneousSure
end OrderValue
