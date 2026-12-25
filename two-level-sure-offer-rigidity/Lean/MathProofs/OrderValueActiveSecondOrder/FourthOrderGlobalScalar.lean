import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericOptimal
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- In a normalized arbitrary panel the mean-surplus price cost is in
the base (denominator), not in the numerator as for the unnormalized
two-level witness. The fourth-order cancellation is unchanged. -/
theorem fourth_global_scalar_lower (b α u v h g4 d4:ℝ)
    (bp:0<b)(ap:0<α)(up:0<u)(vp:0<v)(hp:0<h)(b2:b^2=2/5)(a2:α^2=b)
    (Dp:0<5/2+u^2/(2*v)+(5/2)*h/v*u^3+d4*u^4):
    let G:=1-v*u^2/2-u^3/h+g4*u^4
    let D:=5/2+u^2/(2*v)+(5/2)*h/v*u^3+d4*u^4
    (fourthLowerNumerator b α u v h g4 d4-((2*b/5)*u+(4/(5*α))*u^2)*(5/2)*h/v)/D≤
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
  apply div_le_div_of_nonneg_right _ H.le
  unfold fourthLowerNumerator
  have K:((v-b)/u)^2/(2*v)-h*((v-b)/u)/(v*b)+h^2/(2*v*b^2)=((v-b)/u-h/b)^2/(2*v):=by
    field_simp [up.ne',vp.ne',bp.ne'] <;> ring
  have Q:0≤((v-b)/u-h/b)^2/(2*v):=by positivity
  have R:0≤(h-α)^2/(b*h*u):=by positivity
  linarith only [K,Q,R]

/-- Every sequence with a certified normalized numerator upper bound and
denominator lower bound has fourth-order liminf at least -12/25. -/
theorem fourth_global_scalar_eventual (u v h g4 d4 price:ℕ→ℝ)(b α:ℝ)
    (bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (U:Tendsto u atTop (𝓝 0))(V:Tendsto v atTop (𝓝 b))(H:Tendsto h atTop (𝓝 α))
    (G:Tendsto g4 atTop (𝓝 (3/2+1/(2*b*α^2))))(D:Tendsto d4 atTop (𝓝 (15/2)))
    (up:∀ᶠ n in atTop,0<u n)
    (bound:∀ᶠ n in atTop,price n≤
      (1-v n*(u n)^2/2-(u n)^3/h n+g4 n*(u n)^4)/
      (5/2+(u n)^2/(2*v n)+(5/2)*h n/v n*(u n)^3+d4 n*(u n)^4))
    (ε:ℝ)(ep:0<ε):
    ∀ᶠ n in atTop,-12/25-ε<
      (2/5-price n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4:=by
  let den:=fun n=>5/2+(u n)^2/(2*v n)+(5/2)*h n/v n*(u n)^3+d4 n*(u n)^4
  let low:=fun n=>(fourthLowerNumerator b α (u n) (v n) (h n) (g4 n) (d4 n)-
     ((2*b/5)*u n+(4/(5*α))*(u n)^2)*(5/2)*h n/v n)/den n
  have DEN:Tendsto den atTop (𝓝 (5/2:ℝ)):=by
    have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ=>5/2+x.1^2/(2*x.2.1)+(5/2)*x.2.2.1/x.2.1*x.1^3+x.2.2.2*x.1^4) (0,b,α,15/2):=by
      fun_prop (disch:=norm_num [bp.ne'])
    simpa [den,Function.comp_def] using A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds D)))
  have L:Tendsto low atTop (𝓝 (-12/25)):=by
    have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ=>(fourthLowerNumerator b α x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2-
      ((2*b/5)*x.1+(4/(5*α))*x.1^2)*(5/2)*x.2.2.1/x.2.1)/
      (5/2+x.1^2/(2*x.2.1)+(5/2)*x.2.2.1/x.2.1*x.1^3+x.2.2.2.2*x.1^4)) (0,b,α,3/2+1/(2*b*α^2),15/2):=by
      unfold fourthLowerNumerator
      fun_prop (disch:=norm_num [bp.ne',ap.ne'])
    have Z:=A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds (G.prodMk_nhds D))))
    convert Z using 1
    simp [fourthLowerNumerator]
    have C:=fourth_limit_scalar b α (α/b) bp ap b2 a2
    rw [(fourthShiftCorrectedCost_minimum b α bp ap b2 a2).1] at C
    ring_nf at C ⊢
    linarith only [C]
  filter_upwards [L.eventually_const_lt (show -12/25-ε<(-12/25:ℝ) by linarith),DEN.eventually_const_lt (show (0:ℝ)<5/2 by norm_num),
    V.eventually_const_lt bp,H.eventually_const_lt ap,up,bound] with n Ln Dn vp hp un B
  have Q:=fourth_global_scalar_lower b α (u n) (v n) (h n) (g4 n) (d4 n) bp ap un vp hp b2 a2 Dn
  dsimp only at Q
  apply Ln.trans_le
  apply Q.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg un.le _)
  linarith only [B]

#print axioms fourth_global_scalar_lower
#print axioms fourth_global_scalar_eventual
end
end HeterogeneousSure
end OrderValue
