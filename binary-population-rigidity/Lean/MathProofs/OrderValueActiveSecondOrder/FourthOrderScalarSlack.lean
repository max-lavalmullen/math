import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalScalar
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- At the sharp fourth-order cost, the rational upper bound is attained
to o(u^4), and the actual normalized price tends to 2/5. -/
theorem fourth_scalar_price_slack (u v h g4 d4 price:ℕ→ℝ)(b α:ℝ)
    (bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (U:Tendsto u atTop (𝓝 0))(V:Tendsto v atTop (𝓝 b))(H:Tendsto h atTop (𝓝 α))
    (G:Tendsto g4 atTop (𝓝 (3/2+1/(2*b*α^2))))(D:Tendsto d4 atTop (𝓝 (15/2)))
    (up:∀ᶠ n in atTop,0<u n)
    (bound:∀ᶠ n in atTop,price n≤
      (1-v n*(u n)^2/2-(u n)^3/h n+g4 n*(u n)^4)/
      (5/2+(u n)^2/(2*v n)+(5/2)*h n/v n*(u n)^3+d4 n*(u n)^4))
    (sharp:Tendsto (fun n=>(2/5-price n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4) atTop (𝓝 (-12/25))):
    let num n:=1-v n*(u n)^2/2-(u n)^3/h n+g4 n*(u n)^4
    let den n:=5/2+(u n)^2/(2*v n)+(5/2)*h n/v n*(u n)^3+d4 n*(u n)^4
    Tendsto (fun n=>(num n-price n*den n)/(u n)^4) atTop (𝓝 0) ∧ Tendsto price atTop (𝓝 (2/5)):=by
  dsimp only
  let num n:=1-v n*(u n)^2/2-(u n)^3/h n+g4 n*(u n)^4
  let den n:=5/2+(u n)^2/(2*v n)+(5/2)*h n/v n*(u n)^3+d4 n*(u n)^4
  let A n:= (2/5-num n/den n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4
  let C n:= (2/5-price n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4
  have DEN:Tendsto den atTop (𝓝 (5/2:ℝ)):=by
    have B:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ=>5/2+x.1^2/(2*x.2.1)+(5/2)*x.2.2.1/x.2.1*x.1^3+x.2.2.2*x.1^4) (0,b,α,15/2):=by
      fun_prop (disch:=norm_num [bp.ne'])
    simpa [den,Function.comp_def] using B.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds D)))
  have AC:∀ᶠ n in atTop,A n≤C n:=by
    filter_upwards [bound,up] with n Q un
    dsimp [A,C,num,den]
    apply div_le_div_of_nonneg_right _ (pow_nonneg un.le _)
    linarith only [Q]
  have AT:Tendsto A atTop (𝓝 (-12/25)):=by
    apply tendsto_order.2
    constructor
    · intro r hr
      have ep:0<(-12/25:ℝ)-r:=by linarith
      have E:=fourth_global_scalar_eventual u v h g4 d4 (fun n=>num n/den n) b α bp ap b2 a2 U V H G D up (Eventually.of_forall fun _=>le_rfl) _ ep
      filter_upwards [E] with n Q
      change -12/25-(-12/25-r)<A n at Q
      linarith
    · intro r hr
      filter_upwards [AC,sharp.eventually_lt_const hr] with n Q S
      exact Q.trans_lt S
  have CT:Tendsto C atTop (𝓝 (-12/25)):=sharp
  have E:Tendsto (fun n=>(C n-A n)*den n) atTop (𝓝 0):=by simpa using (CT.sub AT).mul DEN
  have S:Tendsto (fun n=>(num n-price n*den n)/(u n)^4) atTop (𝓝 0):=by
    apply E.congr'
    filter_upwards [up,DEN.eventually_const_lt (show (0:ℝ)<5/2 by norm_num)] with n un dn
    dsimp [C,A];field_simp [un.ne',dn.ne'];ring
  have priceT:Tendsto price atTop (𝓝 (2/5)):=by
    have F:ContinuousAt (fun x:ℝ×ℝ=>2/5-(2*b/5)*x.1^2-(4/(5*α))*x.1^3-x.2*x.1^4) (0,-12/25):=by fun_prop
    have J:Tendsto (fun n=>2/5-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3-C n*(u n)^4) atTop (𝓝 (2/5)):=by simpa [Function.comp_def] using F.tendsto.comp (U.prodMk_nhds CT)
    apply J.congr'
    filter_upwards [up] with n un
    dsimp [C];field_simp [un.ne'];ring
  exact ⟨S,priceT⟩

#print axioms fourth_scalar_price_slack
end
end HeterogeneousSure
end OrderValue
