import MathProofs.OrderValueActiveSecondOrder.FourthOrderPanelPrice
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact scalar price represented by an actual nonnegative two-point
random offer and the prescribed two-level sure panel. -/
theorem fourthPanel_actual_price (b α s:ℝ)(m:ℕ)(hm:0<m)(t4:4≤fourthPanelT b s m)
    (tm:fourthPanelT b s m≤m)(am:fourthPanelA α m<m)(ep:0<fourthU m^8)(eL:fourthU m^8≤1/2):
    ∃ (X:Law 2)(B:NNReal)(c:Fin (m+2)→NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let k:Fin (m+2):=⟨1,by omega⟩
      let G:=oneRandomStages (stop X) c x
      c k=B ∧ (∀ i,i≠x→c i≤B) ∧ 0<revealedOrder G ∧
      (activeSet (stop X) B c (fourthPanelU m)).card=m ∧
      (m:ℝ)*(1-hiddenOrder G/revealedOrder G)=fourthPanelPrice b α s m:=by
  obtain ⟨X,B,c,cb,up,Rpos,act,_,_,Gap,Rev⟩:=
    heterogeneous_group_exact_every m (fourthPanelT b s m) (fourthPanelA α m) t4 tm am (fourthU m^8) ep eL
  let x:Fin (m+2):=⟨0,by omega⟩
  let G:=oneRandomStages (stop X) c x
  let N:ℝ:=((m:ℝ)+1)*((m:ℝ)+2)
  change N*(revealedOrder G-hiddenOrder G)=fourthPanelGap m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m) at Gap
  have E:revealedOrder G=fourthPanelR b α s m:=by
    unfold fourthPanelR fourthPanelRev
    have N0:0<N:=by dsimp [N];positivity
    change N*(revealedOrder G-(1+fourthPanelQ m+1+fourthPanelQ m*(1+fourthPanelQ m))/2)=
      (∑ j∈range m,subsetAvg (fourthPanelU m) (j+1) (fun T=>(((j:ℝ)+2)*fourthPanelQ m*(1/(fourthPanelT b s m:ℝ))*(groupCount (fourthPanelP (fourthPanelA α m)) T:ℝ))/((groupCount (fourthPanelP (fourthPanelA α m)) T:ℝ)+1))) at Rev
    rw [←Rev,show ((m:ℝ)+1)*((m:ℝ)+2)=N from rfl,mul_div_cancel_left₀ _ N0.ne']
    ring
  refine ⟨X,B,c,cb,up,Rpos,act,?_⟩
  unfold fourthPanelPrice
  rw [←E,←Gap]
  change (m:ℝ)*(1-hiddenOrder G/revealedOrder G)=(m:ℝ)*(N*(revealedOrder G-hiddenOrder G))/(N*revealedOrder G)
  have N0:0<N:=by dsimp [N];positivity
  field_simp [N0.ne',Rpos.ne'] <;> ring

/-- For every positive error tolerance and all sufficiently large integer
active horizons, an actual panel realizes the exact fourth-order
coefficient of the optimally shifted two-level family. -/
theorem actual_fourth_order_matching (ε:ℝ)(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,
    ∃ (X:Law 2)(B:NNReal)(c:Fin (m+2)→NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let k:Fin (m+2):=⟨1,by omega⟩
      let G:=oneRandomStages (stop X) c x
      let u:=fourthU m
      c k=B ∧ (∀ i,i≠x→c i≤B) ∧ 0<revealedOrder G ∧
      (activeSet (stop X) B c (fourthPanelU m)).card=m ∧
      |(2/5-(m:ℝ)*(1-hiddenOrder G/revealedOrder G)-2*Real.sqrt (2/5)/5*u^2-
        4/(5*Real.sqrt (Real.sqrt (2/5)))*u^3)/u^4+12/25|<ε:=by
  let b:ℝ:=Real.sqrt (2/5)
  let α:ℝ:=Real.sqrt b
  let s:ℝ:=α/b
  have bp:0<b:=Real.sqrt_pos.2 (by norm_num)
  have ap:0<α:=Real.sqrt_pos.2 bp
  have s0:0≤s:=by positivity
  have b2:b^2=2/5:=Real.sq_sqrt (by norm_num)
  have a2:α^2=b:=Real.sq_sqrt bp.le
  have L:=fourthPanel_cost_limit b α s bp ap s0 b2 a2
  rw [(fourthShiftCorrectedCost_minimum b α bp ap b2 a2).1] at L
  have H:=Metric.tendsto_nhds.mp L ε ep
  filter_upwards [fourth_parameters_eventually b α s bp ap s0,H] with m hm h
  dsimp only at hm
  obtain ⟨X,B,c,cb,up,Rpos,act,E⟩:=fourthPanel_actual_price b α s m hm.1 hm.2.1
    (by have J:=hm.2.2.2.2.1;change fourthPanelT b s m+fourthN m≤m at J;omega)
    hm.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1
  refine ⟨X,B,c,cb,up,Rpos,act,?_⟩
  rw [Real.dist_eq] at h
  change |fourthPanelCost b α s m-(-12/25)|<ε at h
  unfold fourthPanelCost at h
  rw [←E] at h
  rw [show (-12:ℝ)/25=-(12/25) by ring,sub_neg_eq_add] at h
  simpa [b,α] using h

#print axioms fourthPanel_actual_price
#print axioms actual_fourth_order_matching
end
end HeterogeneousSure
end OrderValue
