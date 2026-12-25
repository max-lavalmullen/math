import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericPrice
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthLowerNumerator (b α u v h g4 d4:ℝ):ℝ:=
  -(h^2/(2*v*b^2))+(2/5)*d4-g4-b/(5*v)-2*u/(5*α*v)-
    ((2*b/5)*u^2+(4/(5*α))*u^3)*d4

/-- Completion of the square yields a uniform lower bound, even if the
rescaled crossing displacement diverges. No bounded-shift assumption. -/
theorem fourth_normalized_lower (b α u v h g4 d4:ℝ)
    (bp:0<b)(ap:0<α)(up:0<u)(vp:0<v)(hp:0<h)(b2:b^2=2/5)(a2:α^2=b)
    (dp:0<5/2+u^2/(2*v)+d4*u^4):
    let G:=1-v*u^2/2-(1/h+h/v)*u^3+g4*u^4
    let D:=5/2+u^2/(2*v)+d4*u^4
    fourthLowerNumerator b α u v h g4 d4/D≤
      (2/5-G/D-(2*b/5)*u^2-(4/(5*α))*u^3)/u^4:=by
  dsimp only
  let G:=1-v*u^2/2-(1/h+h/v)*u^3+g4*u^4
  let D:=5/2+u^2/(2*v)+d4*u^4
  have E:=fourth_exact_normalized_expansion b α u v h g4 d4 bp ap up vp hp b2 a2
  dsimp only at E
  change ((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D-G)/u^4=_ at E
  have J:(2/5-G/D-(2*b/5)*u^2-(4/(5*α))*u^3)/u^4=
      (((2/5-(2*b/5)*u^2-(4/(5*α))*u^3)*D-G)/u^4)/D:=by field_simp [up.ne',dp.ne'] <;> ring
  change fourthLowerNumerator b α u v h g4 d4/D≤_
  rw [J,E]
  apply div_le_div_of_nonneg_right _ dp.le
  unfold fourthLowerNumerator
  have K:((v-b)/u)^2/(2*v)-h*((v-b)/u)/(v*b)+h^2/(2*v*b^2)=((v-b)/u-h/b)^2/(2*v):=by
    field_simp [up.ne',vp.ne',bp.ne'] <;> ring
  have Q:0≤((v-b)/u-h/b)^2/(2*v):=by positivity
  have R:0≤(h-α)^2/(b*h*u):=by positivity
  linarith only [K,Q,R]

theorem fourth_lower_numerator_limit {ι:Type*}{l:Filter ι}
    (b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (u v h g4 d4:ι→ℝ)
    (U:Tendsto u l (𝓝 0))(V:Tendsto v l (𝓝 b))(H:Tendsto h l (𝓝 α))
    (G:Tendsto g4 l (𝓝 (3/2+1/(2*b*α^2))))(D:Tendsto d4 l (𝓝 (15/2))):
    Tendsto (fun n=>fourthLowerNumerator b α (u n) (v n) (h n) (g4 n) (d4 n)/
      (5/2+(u n)^2/(2*v n)+d4 n*(u n)^4)) l (𝓝 (-12/25)):=by
  have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ=>fourthLowerNumerator b α x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2/
       (5/2+x.1^2/(2*x.2.1)+x.2.2.2.2*x.1^4)) (0,b,α,3/2+1/(2*b*α^2),15/2):=by
    unfold fourthLowerNumerator
    fun_prop (disch:=norm_num [bp.ne',ap.ne'])
  have Z:=A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds (G.prodMk_nhds D))))
  convert Z using 1
  simp [fourthLowerNumerator]
  have C:=fourth_limit_scalar b α (α/b) bp ap b2 a2
  rw [(fourthShiftCorrectedCost_minimum b α bp ap b2 a2).1] at C
  have E:(α/b)^2/(2*b)-α*(α/b)/(b*b)= -(α^2/(2*b*b^2)):=by field_simp [bp.ne'];ring
  rw [←E]
  ring_nf at C ⊢
  linarith only [C]

/-- Among all integer parameter sequences with the leading optimal width
and high-label density, the fourth-order cost of the two-level family
cannot beat -12/25. This includes arbitrary unbounded rescaled shifts. -/
theorem fourthGeneric_eventual_lower (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α))
    (ε:ℝ)(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,-12/25-ε<fourthGenericCost t a b α m:=by
  let u:=fourthU
  let v:=fourthGenericV t
  let h:=fourthGenericH a
  let g4:=fourthGenericG4 t a
  let d4:=fourthGenericD4 t a
  have U:=fourthU_limit
  have ⟨G,D⟩:=fourthGeneric_remainders_limit t a b α bp ap V H
  have L:=fourth_lower_numerator_limit b α bp ap b2 a2 u v h g4 d4 U V H G D
  have DEN:Tendsto (fun m=>5/2+u m^2/(2*v m)+d4 m*u m^4) atTop (𝓝 (5/2:ℝ)):=by
    simpa using (((tendsto_const_nhds (x:=(5/2:ℝ))).add ((U.pow 2).div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity))).add (D.mul (U.pow 4)))
  filter_upwards [L.eventually_const_lt (show -12/25-ε<(-12/25:ℝ) by linarith),DEN.eventually_const_lt (show (0:ℝ)<5/2 by norm_num),
    fourth_generic_parameters t a b α bp ap V H,V.eventually_const_lt bp,H.eventually_const_lt ap] with m Lm Dm hm vm hh
  have up:0<u m:=by dsimp [u,fourthU];have:=fourthW_pos m hm.1;positivity
  have E:=fourthGeneric_cost_exact t a m hm.1 (by omega) (by omega) hm.2.2.1 hm.2.2.2.1
  have B:=fourth_normalized_lower b α (u m) (v m) (h m) (g4 m) (d4 m) bp ap up vm hh b2 a2 Dm
  dsimp only at B
  apply Lm.trans_le
  unfold fourthGenericCost
  rw [E]
  exact B

#print axioms fourth_normalized_lower
#print axioms fourth_lower_numerator_limit
#print axioms fourthGeneric_eventual_lower
end
end HeterogeneousSure
end OrderValue
