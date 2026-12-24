import MathProofs.OrderValueSureSymmetry.GroupClippedSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{U:Finset α}

/-- Payoff expression for a genuinely heterogeneous two-type lower panel.
The stage need only agree with the affine spike stage at three points. -/
theorem group_actual_clipped_estimates (q:ℝ)(q0:0≤q)(q1:q≤1)
    (z:ℕ)(hz:0<z)(hm:z≤U.card)(k:ℕ)(kn:k≤U.card-z)
    (p:α→Prop)[DecidablePred p]
    (a:NNReal)(ha:(a:ℝ)=1+1/(z:ℝ))
    (M:Recurrences F c (1+q) U)(hF:StageShape F)
    (hc:∀ i∈U,c i=if p i then a else 1)
    (h0:F 0=1)(h1:F 1=1+q)(hA:F a=1+q+q/(z:ℝ))
    (hB:F (1+q)≤1+q*(1+q))(small:2*(1+1/(z:ℝ))≤2+q):
    ((U.card:ℝ)+1)*((U.card:ℝ)+2)*(M.RB U-M.HB U)≥
      q*((U.card:ℝ)-((z:ℝ)-1)/2-((U.card:ℝ)+1)/((groupCount p U:ℝ)+1))-
        (k:ℝ)*(q*((U.card:ℝ)+1)/((z:ℝ)*((groupCount p U:ℝ)+1)))-
        6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
        ((z:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))/((k:ℝ)+1)-
        (groupCount p U:ℝ)/(z:ℝ) ∧
      M.RB U≤5/2+1/(2*(z:ℝ)):=by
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
  have GG:=groupGap_sum_clipped U p q q0 z hz hm k kn
  constructor
  · rw [←D] at GG
    exact GG
  · have VU (r:ℕ)(hr:r≤U.card):
        subsetAvg U r (subsetV M)≤(r:ℝ)*q*s:=by
      rw [←subsetAvg_const U r hr ((r:ℝ)*q*s)]
      apply subsetAvg_mono
      intro T ht
      obtain ⟨sub,card⟩:=mem_powersetCard.mp ht
      rw [VV T sub,card]
      apply (div_le_iff₀ (by positivity)).mpr
      have count:(groupCount p T:ℝ)≤r:=by
        exact_mod_cast (show groupCount p T≤r by rw [←card];exact card_filter_le _ _)
      have W:=mul_nonneg (mul_nonneg q0 sp.le) (sub_nonneg.mpr count)
      nlinarith only [W]
    have E:=averaged_E_sum M muB U.card le_rfl
    rw [subsetAvg_full] at E
    have W:(∑ j∈range U.card,subsetAvg U (j+1) (subsetV M))≤
        (∑ j∈range U.card,((j:ℝ)+1))*q*s:=by
      rw [sum_mul,sum_mul]
      apply sum_le_sum
      intro j hj
      simpa only [Nat.cast_succ] using VU (j+1) (Nat.succ_le_of_lt (mem_range.mp hj))
    rw [sum_succ_cast,←E] at W
    unfold subsetE base at W
    have b5:(F B+B)/2≤5/2:=by
      dsimp [B]
      have Q:=mul_nonneg (sub_nonneg.mpr q1) (by linarith:0≤q+3)
      nlinarith only [hB,Q]
    have R0:0<((U.card:ℝ)+1)*((U.card:ℝ)+2):=by positivity
    have S:((U.card:ℝ)*((U.card:ℝ)+1)/2)*q*s≤
        ((U.card:ℝ)+1)*((U.card:ℝ)+2)*(s/2):=by
      have H:=mul_nonneg (mul_nonneg (show 0≤(U.card:ℝ) by positivity) sp.le) (sub_nonneg.mpr q1)
      have Q:=mul_nonneg (show 0≤(U.card:ℝ)+1 by positivity) (show 0≤s by linarith)
      have J:=mul_nonneg (show 0≤(U.card:ℝ)+1 by positivity) H
      nlinarith only [J,Q]
    have U5:=mul_le_mul_of_nonneg_left b5 R0.le
    have V5:((U.card:ℝ)+1)*((U.card:ℝ)+2)*M.RB U≤
        ((U.card:ℝ)+1)*((U.card:ℝ)+2)*(5/2+s/2):=by linarith only [W,S,U5]
    have K: M.RB U≤5/2+s/2:=(mul_le_mul_left R0).mp V5
    dsimp [s] at K
    convert K using 1 <;> ring

end

theorem group_actual_clipped_estimates_at {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{U:Finset α}{B:ℝ}
    (q:ℝ)(q0:0≤q)(q1:q≤1)
    (z:ℕ)(hz:0<z)(hm:z≤U.card)(k:ℕ)(kn:k≤U.card-z)
    (p:α→Prop)[DecidablePred p]
    (a:NNReal)(ha:(a:ℝ)=1+1/(z:ℝ))
    (M:Recurrences F c B U)(hB0:B=1+q)(hF:StageShape F)
    (hc:∀ i∈U,c i=if p i then a else 1)
    (h0:F 0=1)(h1:F 1=1+q)(hA:F a=1+q+q/(z:ℝ))
    (hB:F (1+q)≤1+q*(1+q))(small:2*(1+1/(z:ℝ))≤2+q):
    ((U.card:ℝ)+1)*((U.card:ℝ)+2)*(M.RB U-M.HB U)≥
      q*((U.card:ℝ)-((z:ℝ)-1)/2-((U.card:ℝ)+1)/((groupCount p U:ℝ)+1))-
        (k:ℝ)*(q*((U.card:ℝ)+1)/((z:ℝ)*((groupCount p U:ℝ)+1)))-
        6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
        ((z:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))/((k:ℝ)+1)-
        (groupCount p U:ℝ)/(z:ℝ) ∧
      M.RB U≤5/2+1/(2*(z:ℝ)):=by
  subst B
  exact group_actual_clipped_estimates q q0 q1 z hz hm k kn p a ha M hF hc h0 h1 hA hB small

#print axioms group_actual_clipped_estimates
#print axioms group_actual_clipped_estimates_at
end
end HeterogeneousSure
end OrderValue
