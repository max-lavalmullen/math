import MathProofs.OrderValueActiveSecondOrder.GroupFourthWitness
import MathProofs.OrderValueActiveSecondOrder.FourthOrderPanelParameters
import MathProofs.OrderValueActiveSecondOrder.FourthOrderRemainders
import MathProofs.OrderValueSureSymmetry.GroupNoHitTail
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthPanelU (m:ℕ):Finset (Fin (m+2)):=
  ((univ:Finset (Fin (m+2))).erase ⟨0,by omega⟩).erase ⟨1,by omega⟩
def fourthPanelP {m:ℕ}(a:ℕ)(i:Fin (m+2)):Prop:=i.val<a+2
instance {m:ℕ}(a:ℕ):DecidablePred (fourthPanelP (m:=m) a):=fun i=>inferInstanceAs (Decidable (i.val<a+2))
theorem fourthPanel_card (m:ℕ):(fourthPanelU m).card=m:=by
  unfold fourthPanelU
  have B:(⟨1,by omega⟩:Fin (m+2))≠⟨0,by omega⟩:=by intro H;have V:=congrArg Fin.val H;change 1=0 at V;omega
  rw [card_erase_of_mem (by simp [B]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega

theorem fourthPanel_group (m a:ℕ)(am:a<m):groupCount (fourthPanelP a) (fourthPanelU m)=a:=by
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let t:Fin (m+2):=⟨a+2,by omega⟩
  have bx:b≠x:=by intro H;have V:=congrArg Fin.val H;change 1=0 at V;omega
  unfold groupCount
  have hset:(fourthPanelU m).filter (fourthPanelP a)=((Iio t).erase x).erase b:=by
    ext i
    simp only [fourthPanelU,mem_filter,mem_erase,mem_univ,and_true,mem_Iio]
    change (i≠b ∧ i≠x) ∧ i.val<a+2 ↔ i≠b ∧ i≠x ∧ i<t
    change (i≠b ∧ i≠x) ∧ i.val<a+2 ↔ i≠b ∧ i≠x ∧ i.val<a+2
    tauto
  have xT:x∈Iio t:=by rw [mem_Iio];change 0<a+2;omega
  have bT:b∈(Iio t).erase x:=mem_erase.mpr ⟨bx,by rw [mem_Iio];change 1<a+2;omega⟩
  rw [hset,card_erase_of_mem bT,card_erase_of_mem xT,Fin.card_Iio]
  change a+2-1-1=a;omega

def fourthPanelLowClip (m t a:ℕ)(q:ℝ):ℝ:=
  ∑ j∈range t,lowClip (fourthPanelU m) (fourthPanelP a) q (j+1) t
def fourthPanelHighClip (m t a:ℕ)(q:ℝ):ℝ:=
  ∑ j∈range (m-t),highClip (fourthPanelU m) (fourthPanelP a) q (t+j+1) t
def fourthPanelClip (m t a:ℕ)(q:ℝ):ℝ:=fourthPanelLowClip m t a q+fourthPanelHighClip m t a q
def fourthPanelGap (m t a:ℕ)(q:ℝ):ℝ:=
  ∑ j∈range m,subsetAvg (fourthPanelU m) (j+1) (groupGap q (1/(t:ℝ)) (j+1) (fourthPanelP a))
def fourthPanelRev (m t a:ℕ)(q:ℝ):ℝ:=
  (1+q+1+q*(1+q))/2+
  (∑ j∈range m,subsetAvg (fourthPanelU m) (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(t:ℝ))*(groupCount (fourthPanelP a) T:ℝ))/((groupCount (fourthPanelP a) T:ℝ)+1)))/(((m:ℝ)+1)*((m:ℝ)+2))

theorem fourthPanel_gap_exact (m t a:ℕ)(tp:0<t)(tm:t≤m)(am:a<m)(q:ℝ):
    fourthPanelGap m t a q=q*((t:ℝ)+3)/2-q*((m:ℝ)+1)/((a:ℝ)+1)+
      q*((m:ℝ)+1)/((t:ℝ)*((a:ℝ)+1))*(∑ j∈range t,noHitLow (m-a) (m+1) (j+2))+
      ((m:ℝ)-t)*(q-(a:ℝ)/((t:ℝ)*(m:ℝ)))-fourthPanelClip m t a q:=by
  have C:=fourthPanel_card m
  have A:=fourthPanel_group m a am
  have L:((fourthPanelU m).filter (fun i=>¬fourthPanelP a i)).card=m-a:=by
    have H:=groupCount_add (fourthPanelP (m:=m) a) (fourthPanelU m)
    rw [C,A] at H
    change a+((fourthPanelU m).filter (fun i=>¬fourthPanelP a i)).card=m at H
    omega
  have E:=group_gap_exact_clipping (fourthPanelU m) (fourthPanelP a) q t tp (by rwa [C])
  dsimp only at E
  rw [C,A,L] at E
  unfold fourthPanelGap fourthPanelClip fourthPanelLowClip fourthPanelHighClip
  rw [E];ring

theorem fourthPanel_rev_exact (m t a:ℕ)(tp:0<t)(tm:t≤m)(am:a<m)(q:ℝ):
    fourthPanelRev m t a q=(1+q+1+q*(1+q))/2+
      (q*(m:ℝ)*((m:ℝ)+3)/(2*(t:ℝ))-q*(m:ℝ)*((m:ℝ)+1)/((t:ℝ)*((a:ℝ)+1))+
      q*((m:ℝ)+1)/((t:ℝ)*((a:ℝ)+1))*(∑ j∈range m,noHitLow (m-a) (m+1) (j+2)))/(((m:ℝ)+1)*((m:ℝ)+2)):=by
  have C:=fourthPanel_card m
  have A:=fourthPanel_group m a am
  have L:((fourthPanelU m).filter (fun i=>¬fourthPanelP a i)).card=m-a:=by
    have H:=groupCount_add (fourthPanelP (m:=m) a) (fourthPanelU m)
    rw [C,A] at H
    change a+((fourthPanelU m).filter (fun i=>¬fourthPanelP a i)).card=m at H
    omega
  have E:=group_unclipped_total (fourthPanelU m) (fourthPanelP a) q t tp (by rwa [C])
  dsimp only at E
  rw [C,A,L] at E
  unfold fourthPanelRev
  rw [E]

theorem fourthPanel_low_bound (m t a:ℕ)(tp:0<t)(tm:t≤m)(am:a<m)(q:ℝ)(q0:0≤q):
    0≤fourthPanelLowClip m t a q ∧ fourthPanelLowClip m t a q≤q/(t:ℝ)+(a:ℝ)/(m:ℝ):=by
  have E:=lowClip_sum (fourthPanelU m) (fourthPanelP a) q q0 t tp (by rw [fourthPanel_card];exact tm)
  rwa [fourthPanel_card,fourthPanel_group m a am] at E

/-- Finite-panel high clipping error with the integer window chosen
by the normalized width. -/
theorem fourthPanel_high_bound (m t a N:ℕ)(tp:0<t)(ap:0<a)(am:a<m)(tn:t+N≤m)
    (rat:(m:ℝ)/(a:ℝ)≤N+1)(q:ℝ)(qp:0<q)(ε:ℝ)(ep:0<ε):
    let S:ℝ:=q*m/(t*a)
    let η:ℝ:=(m:ℝ)/(a*t)
    let D:ℝ:=q/t
    let C:ℝ:=6*q*((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3)/(t*((a:ℝ)+1)*((a:ℝ)+2)*((a:ℝ)+3))
    |fourthPanelHighClip m t a q-S^2/(2*D)|≤(N:ℝ)*(S*(ε*(1+η)+η/(4*ε)+η)+(a:ℝ)/(t*m))+3/2*S+2*D+C/(N+1):=by
  dsimp only
  have C:=fourthPanel_card m
  have A:=fourthPanel_group m a am
  obtain ⟨k,kn,lo,hi⟩:=fourth_crossing_k m a N ap am.le rat
  have Dp:0<q/(t:ℝ):=by positivity
  have E:q/(t:ℝ)*((m:ℝ)/(a:ℝ))=q*m/(t*a):=by ring
  have H:=highClip_area_error (fourthPanelU m) (fourthPanelP a) q qp t N (m-t-N) k tp
      (by rw [C];omega) (by rwa [A]) ε ep kn
      (by rw [C,A,←E];exact mul_le_mul_of_nonneg_left lo Dp.le)
      (by rw [C,A,←E];exact mul_le_mul_of_nonneg_left hi Dp.le)
  dsimp only at H
  rw [A,C,show N+(m-t-N)=m-t by omega] at H
  unfold fourthPanelHighClip
  convert H using 1 <;> ring

#print axioms fourthPanel_card
#print axioms fourthPanel_group
#print axioms fourthPanel_gap_exact
#print axioms fourthPanel_rev_exact
#print axioms fourthPanel_low_bound
#print axioms fourthPanel_high_bound
end
end HeterogeneousSure
end OrderValue
