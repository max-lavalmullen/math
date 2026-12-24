import MathProofs.OrderValueSureSymmetry.GroupClippedSum
import MathProofs.OrderValueSureSymmetry.GroupExactFourthSums
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{U:Finset α}

/-- Exact, not merely one-sided, payoff identities for the two-level panel. -/
theorem group_actual_exact_payoffs (q:ℝ)(q0:0≤q)(q1:q≤1)
    (z:ℕ)(hz:0<z)(hm:z≤U.card)
    (p:α→Prop)[DecidablePred p]
    (a:NNReal)(ha:(a:ℝ)=1+1/(z:ℝ))
    (M:Recurrences F c (1+q) U)(hF:StageShape F)
    (hc:∀ i∈U,c i=if p i then a else 1)
    (h0:F 0=1)(h1:F 1=1+q)(hA:F a=1+q+q/(z:ℝ))
    (hB:F (1+q)=1+q*(1+q))(small:2*(1+1/(z:ℝ))≤2+q):
    let m:ℝ:=U.card
    let N:ℝ:=(m+1)*(m+2)
    N*(M.RB U-M.HB U)=
      (∑ j∈range U.card,subsetAvg U (j+1) (groupGap q (1/(z:ℝ)) (j+1) p)) ∧
    N*(M.RB U-(1+q+1+q*(1+q))/2)=
      (∑ j∈range U.card,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(z:ℝ))*(groupCount p T:ℝ))/((groupCount p T:ℝ)+1))):=by
  dsimp only
  let s:ℝ:=1/(z:ℝ)
  let B:ℝ:=1+q
  have sp:0<s:=by dsimp [s];positivity
  have zp:0<(z:ℝ):=by exact_mod_cast hz
  have a1:(1:NNReal)≤a:=by
    change (1:ℝ)≤(a:ℝ)
    rw [ha];linarith
  have aB:(a:ℝ)≤B:=by
    dsimp [B]
    rw [ha]
    linarith only [small,sp]
  have muB:F 0≤B:=by rw [h0];dsimp [B];linarith
  have lo:∀ i∈U,(1:ℝ)≤(c i:ℝ):=by
    intro i hi;rw [hc i hi];split
    · exact_mod_cast a1
    · norm_num
  have up:∀ i∈U,(c i:ℝ)≤(a:ℝ):=by
    intro i hi;rw [hc i hi];split
    · rfl
    · exact_mod_cast a1
  have bounds:∀ i∈U,(c i:ℝ)≤B:=fun i hi=>(up i hi).trans aB
  have act:∀ i∈U,B≤F (c i):=by
    intro i hi
    rw [←show F 1=B from h1]
    exact hF.mono (lo i hi)
  have dom:∀ T⊆U,T.Nonempty→∀ i∈U,(c i:ℝ)≤M.H T:=by
    intro T ht ne i hi
    apply (up i hi).trans
    apply hidden_nonempty_ge_cap M hF act lo aB _ T ht ne
    rw [ha]
    linarith only [small]
  have VV(T:Finset α)(ht:T⊆U):
      subsetV M T=((T.card:ℝ)+1)*q*s*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1):=by
    rw [subsetV_group_closed M p a 1 a1 hc muB hF (by simpa using h1) T ht,hA]
    dsimp [B,s]
    ring
  have XA(T:Finset α)(ht:T⊆U)(ne:T.Nonempty):
      xAvg F B c T=q-s*(groupCount p T:ℝ)/(T.card:ℝ):=by
    have rpos:0<(T.card:ℝ):=by exact_mod_cast card_pos.mpr ne
    unfold xAvg average
    have E:(∑ i∈T,deficit F B (c i))=
        (groupCount p T:ℝ)*(q-s)+(groupCount (fun i=>¬p i) T:ℝ)*q:=by
      apply group_sum p T
      · intro i hi hp
        unfold deficit
        rw [max_eq_left (by rw [h0];exact lo i (ht hi)),hc i (ht hi),if_pos hp,ha]
        dsimp [B,s];ring
      · intro i hi hp
        unfold deficit
        rw [max_eq_left (by rw [h0];exact lo i (ht hi)),hc i (ht hi),if_neg hp]
        dsimp [B];norm_num
    rw [E]
    have K:(groupCount p T:ℝ)+(groupCount (fun i=>¬p i) T:ℝ)=T.card:=by exact_mod_cast groupCount_add p T
    rw [←K]
    field_simp [show (groupCount p T:ℝ)+(groupCount (fun i=>¬p i) T:ℝ)≠0 by rw [K];exact rpos.ne']
    ring
  have Gavg (r:ℕ)(rp:0<r):
      subsetAvg U r (subsetG M)=subsetAvg U r (groupGap q s r p):=by
    apply subsetAvg_congr
    intro T ht
    obtain ⟨sub,card⟩:=mem_powersetCard.mp ht
    have ne:T.Nonempty:=card_pos.mp (by omega)
    rw [subsetG_eq_min M hF muB act dom T sub ne,VV T sub,XA T sub ne,card,groupGap]
  have D:=averaged_D_sum M hF muB bounds U.card le_rfl
  rw [subsetAvg_full] at D
  have Gsum:(∑ j∈range U.card,subsetAvg U (j+1) (subsetG M))=
      ∑ j∈range U.card,subsetAvg U (j+1) (groupGap q s (j+1) p):=by
    exact sum_congr rfl fun j _=>Gavg (j+1) (by omega)
  rw [Gsum] at D
  refine ⟨D,?_⟩
  have E:=averaged_E_sum M muB U.card le_rfl
  rw [subsetAvg_full] at E
  have Vsum:(∑ j∈range U.card,subsetAvg U (j+1) (subsetV M))=
      ∑ j∈range U.card,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(z:ℝ))*(groupCount p T:ℝ))/((groupCount p T:ℝ)+1)):=by
    apply sum_congr rfl
    intro j hj
    apply subsetAvg_congr
    intro T ht
    obtain ⟨sub,card⟩:=mem_powersetCard.mp ht
    rw [VV T sub,card]
    dsimp [s]
    push_cast
    ring
  rw [Vsum] at E
  unfold subsetE base at E
  rw [hB] at E
  convert E using 1 <;> ring

theorem group_actual_exact_payoffs_at (q:ℝ)(q0:0≤q)(q1:q≤1)
    (z:ℕ)(hz:0<z)(hm:z≤U.card)
    (p:α→Prop)[DecidablePred p]
    (a:NNReal)(ha:(a:ℝ)=1+1/(z:ℝ))
    {B:ℝ}(M:Recurrences F c B U)(hB0:B=1+q)(hF:StageShape F)
    (hc:∀ i∈U,c i=if p i then a else 1)
    (h0:F 0=1)(h1:F 1=1+q)(hA:F a=1+q+q/(z:ℝ))
    (hB:F (1+q)=1+q*(1+q))(small:2*(1+1/(z:ℝ))≤2+q):
    let m:ℝ:=U.card
    let N:ℝ:=(m+1)*(m+2)
    N*(M.RB U-M.HB U)=
      (∑ j∈range U.card,subsetAvg U (j+1) (groupGap q (1/(z:ℝ)) (j+1) p)) ∧
    N*(M.RB U-(1+q+1+q*(1+q))/2)=
      (∑ j∈range U.card,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(z:ℝ))*(groupCount p T:ℝ))/((groupCount p T:ℝ)+1))):=by
  subst B
  exact group_actual_exact_payoffs q q0 q1 z hz hm p a ha M hF hc h0 h1 hA hB small

#print axioms group_actual_exact_payoffs_at
#print axioms group_actual_exact_payoffs
end
end
end HeterogeneousSure
end OrderValue
