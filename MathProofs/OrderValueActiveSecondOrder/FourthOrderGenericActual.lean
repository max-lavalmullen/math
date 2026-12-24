import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericOptimal
import MathProofs.OrderValueActiveSecondOrder.GroupFourthWitnessShape
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem fourthGeneric_actual_price_shape (t a:ℕ→ℕ)(m:ℕ)(hm:0<m)(t4:4≤t m)
    (tm:t m≤m)(am:a m<m)(ep:0<fourthU m^8)(eL:fourthU m^8≤1/2):
    ∃ (X:Law 2)(B:NNReal)(c:Fin (m+2)→NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let k:Fin (m+2):=⟨1,by omega⟩
      let G:=oneRandomStages (stop X) c x
      X=spike (fourthU m^8) ep (by linarith) ∧ (B:ℝ)=2-fourthU m^8 ∧
      (∀ i∈fourthPanelU m,(c i:ℝ)=if fourthPanelP (a m) i then 1+1/(t m:ℝ) else 1) ∧
      c k=B ∧ (∀ i,i≠x→c i≤B) ∧ 0<revealedOrder G ∧
      (activeSet (stop X) B c (fourthPanelU m)).card=m ∧
      (m:ℝ)*(1-hiddenOrder G/revealedOrder G)=fourthGenericPrice t a m:=by
  obtain ⟨X,B,c,hX,hB,hc,cb,up,Rpos,act,_,_,Gap,Rev⟩:=
    heterogeneous_group_exact_shape m (t m) (a m) t4 tm am (fourthU m^8) ep eL
  let x:Fin (m+2):=⟨0,by omega⟩
  let G:=oneRandomStages (stop X) c x
  let N:ℝ:=((m:ℝ)+1)*((m:ℝ)+2)
  change N*(revealedOrder G-hiddenOrder G)=fourthPanelGap m (t m) (a m) (fourthPanelQ m) at Gap
  have E:revealedOrder G=fourthGenericR t a m:=by
    unfold fourthGenericR fourthPanelRev
    have N0:0<N:=by dsimp [N];positivity
    change N*(revealedOrder G-(1+fourthPanelQ m+1+fourthPanelQ m*(1+fourthPanelQ m))/2)=
      (∑ j∈range m,subsetAvg (fourthPanelU m) (j+1) (fun T=>(((j:ℝ)+2)*fourthPanelQ m*(1/(t m:ℝ))*(groupCount (fourthPanelP (a m)) T:ℝ))/((groupCount (fourthPanelP (a m)) T:ℝ)+1))) at Rev
    rw [←Rev,show ((m:ℝ)+1)*((m:ℝ)+2)=N from rfl,mul_div_cancel_left₀ _ N0.ne']
    ring
  refine ⟨X,B,c,hX,?_,hc,cb,up,Rpos,act,?_⟩
  · change (B:ℝ)=2-fourthU m^8
    linarith only [hB]
  · unfold fourthGenericPrice
    rw [←E,←Gap]
    change (m:ℝ)*(1-hiddenOrder G/revealedOrder G)=(m:ℝ)*(N*(revealedOrder G-hiddenOrder G))/(N*revealedOrder G)
    have N0:0<N:=by dsimp [N];positivity
    field_simp [N0.ne',Rpos.ne'] <;> ring

#print axioms fourthGeneric_actual_price_shape
end
end HeterogeneousSure
end OrderValue
