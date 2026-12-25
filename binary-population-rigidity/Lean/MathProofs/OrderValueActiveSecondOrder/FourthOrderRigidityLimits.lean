import MathProofs.OrderValueActiveSecondOrder.FourthOrderRigidityScalar
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_global_scalar_rigidity (u v h g4 d4 price:ℕ→ℝ)(b α:ℝ)
    (bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (U:Tendsto u atTop (𝓝 0))(V:Tendsto v atTop (𝓝 b))(H:Tendsto h atTop (𝓝 α))
    (G:Tendsto g4 atTop (𝓝 (3/2+1/(2*b*α^2))))(D:Tendsto d4 atTop (𝓝 (15/2)))
    (up:∀ᶠ n in atTop,0<u n)
    (bound:∀ᶠ n in atTop,price n≤
      (1-v n*(u n)^2/2-(u n)^3/h n+g4 n*(u n)^4)/
      (5/2+(u n)^2/(2*v n)+(5/2)*h n/v n*(u n)^3+d4 n*(u n)^4))
    (sharp:Tendsto (fun n=>(2/5-price n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4) atTop (𝓝 (-12/25))):
    Tendsto (fun n=>((v n-b)/u n-h n/b)^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>(h n-α)^2/u n) atTop (𝓝 0):=by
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
  let C:=fun n=>(2/5-price n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3)/(u n)^4
  let s1:=fun n=>((v n-b)/u n-h n/b)^2/(2*v n)
  let s2:=fun n=>(h n-α)^2/(b*h n*u n)
  have R:Tendsto (fun n=>den n*(C n-low n)) atTop (𝓝 0):=by
    simpa [C] using DEN.mul (sharp.sub L)
  have E:∀ᶠ n in atTop,0≤s1 n ∧ 0≤s2 n ∧ s1 n+s2 n≤den n*(C n-low n):=by
    filter_upwards [DEN.eventually_const_lt (show (0:ℝ)<5/2 by norm_num),V.eventually_const_lt bp,H.eventually_const_lt ap,up,bound] with n Dn vp hp un B
    have Q:=fourth_global_scalar_exact b α (u n) (v n) (h n) (g4 n) (d4 n) bp ap un vp hp b2 a2 Dn
    dsimp only at Q
    have E: (s1 n+s2 n)/den n+low n≤C n:=by
      have W:=div_le_div_of_nonneg_right (show 2/5-(1-v n*(u n)^2/2-(u n)^3/h n+g4 n*(u n)^4)/den n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3≤
        2/5-price n-(2*b/5)*(u n)^2-(4/(5*α))*(u n)^3 by linarith only [B]) (pow_nonneg un.le 4)
      dsimp [den] at W
      rw [←Q] at W
      convert W using 1
      dsimp [s1,s2,low,den]
      ring
    have A:0≤s1 n:=by dsimp [s1];positivity
    have B0:0≤s2 n:=by dsimp [s2];positivity
    have I: (s1 n+s2 n)/den n≤C n-low n:=by linarith only [E]
    exact ⟨A,B0,(div_le_iff₀ Dn).mp I |>.trans_eq (mul_comm _ _)⟩
  have S1:Tendsto s1 atTop (𝓝 0):=squeeze_zero' (E.mono fun _ I=>I.1) (E.mono fun _ I=>by linarith only [I.2.1,I.2.2]) R
  have S2:Tendsto s2 atTop (𝓝 0):=squeeze_zero' (E.mono fun _ I=>I.2.1) (E.mono fun _ I=>by linarith only [I.1,I.2.2]) R
  constructor
  · apply (show Tendsto (fun n=>s1 n*(2*v n)) atTop (𝓝 0) by simpa using S1.mul ((tendsto_const_nhds (x:=(2:ℝ))).mul V)).congr'
    filter_upwards [V.eventually_const_lt bp] with n vp
    dsimp [s1];field_simp [vp.ne'] <;> ring
  · apply (show Tendsto (fun n=>s2 n*(b*h n)) atTop (𝓝 0) by simpa using S2.mul ((tendsto_const_nhds (x:=b)).mul H)).congr'
    filter_upwards [H.eventually_const_lt ap,up] with n hp un
    dsimp [s2];field_simp [bp.ne',hp.ne',un.ne'] <;> ring

#print axioms fourth_global_scalar_rigidity
end
end HeterogeneousSure
end OrderValue
