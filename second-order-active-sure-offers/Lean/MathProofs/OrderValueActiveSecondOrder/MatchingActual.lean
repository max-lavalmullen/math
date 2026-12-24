import MathProofs.OrderValueActiveSecondOrder.GroupWitness
import MathProofs.OrderValueActiveSecondOrder.IntegerParameters
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 0

/-- The conservative finite witness deficit itself has the matching limit. -/
theorem integer_witness_deficit_limit (c:ℝ)(cp:0<c):
    Tendsto (fun r:ℝ=>normalized_witness_deficit (1/r) ((secondZ c r:ℝ)/r)
      (r/((secondA r:ℝ)+1)) ((secondA r:ℝ)/r^2) (secondP r) (secondP r*r)) atTop
      (𝓝 (c/5+2/(25*c))) :=by
  have I:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero
  exact normalized_witness_deficit_limit cp I (secondZ_ratio_limit c cp) secondA_inverse_limit
    secondA_ratio_limit secondP_limits.1 secondP_limits.2

/-- Matching actual finite-law panels at every sufficiently large integer
horizon, not only along fourth powers. -/
theorem matching_actual_second_order (η:ℝ)(ηp:0<η):
    ∃ T:ℝ,1≤T ∧ ∀ (m:ℕ)(r:ℝ), T≤r → r^2=(m:ℝ) →
      ∃ (X:Law 2)(B:NNReal)(c:Fin (m+2)→NNReal),
        let x:Fin (m+2):=⟨0,by omega⟩
        let b:Fin (m+2):=⟨1,by omega⟩
        let G:=oneRandomStages (stop X) c x
        c b=B ∧ (∀ i, i≠x→c i≤B) ∧
        0<revealedOrder G ∧
        (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
        r*(2/5-(m:ℝ)*(1-hiddenOrder G/revealedOrder G))≤2*Real.sqrt (2/5)/5+η:=by
  let c0:ℝ:=Real.sqrt (2/5)
  have cp:0<c0:=Real.sqrt_pos.2 (by norm_num)
  have csq:c0^2=2/5:=Real.sq_sqrt (by norm_num)
  have CL:c0/5+2/(25*c0)=2*c0/5:=by field_simp [cp.ne'];nlinarith only [csq]
  have V:=integer_witness_deficit_limit c0 cp
  rw [CL] at V
  have Ev:=V.eventually_lt_const (show 2*c0/5<2*c0/5+η by linarith)
  have Valid:=second_parameter_valid c0 cp
  obtain ⟨T,HT⟩:=eventually_atTop.1 (Ev.and Valid)
  let U:=max (max T 1) ((5/2)*(2*c0/5+η+1))
  refine ⟨U, (le_max_right T 1).trans (le_max_left _ _),?_⟩
  intro m r hr mr
  have rp:0<r:=lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans ((le_max_left _ _).trans hr))
  have Bnd:2*c0/5+η<(2/5)*r:=by
    have H: (5/2)*(2*c0/5+η+1)≤r:=(le_max_right _ _).trans hr
    linarith
  obtain ⟨V0,hz4,hzm,hAm,ep,eL⟩:=HT r ((le_max_left T 1).trans ((le_max_left _ _).trans hr))
  let z:=secondZ c0 r
  let A:=secondA r
  let e:=secondP r
  rw [mr] at hzm hAm
  have zm:z≤m:=by dsimp [z];exact_mod_cast hzm
  have Am:A<m:=by dsimp [A];exact_mod_cast hAm
  have Acast:((m-A:ℕ):ℝ)=(m:ℝ)-(A:ℝ):=Nat.cast_sub Am.le
  have zp:0<(z:ℝ):=by exact_mod_cast (show 0<z by dsimp [z];omega)
  let N:ℝ:=((m:ℝ)+1)*((m:ℝ)+2)
  let S:ℝ:=(1-e)*((m:ℝ)-((z:ℝ)-1)/2-2*((m:ℝ)+1)/((A:ℝ)+1)-((m:ℝ)-(A:ℝ))/((A:ℝ)+1))-(A:ℝ)/(z:ℝ)
  let C:ℝ:=5/2+1/(2*(z:ℝ))
  have N0:0<N:=by dsimp [N];positivity
  have C0:0<C:=by dsimp [C];positivity
  have ID:=normalized_witness_deficit_identity r (z:ℝ) (A:ℝ) e rp zp (Nat.cast_nonneg _)
  have ID2:r*(2/5-(m:ℝ)*S/(N*C))=normalized_witness_deficit (1/r) ((z:ℝ)/r) (r/((A:ℝ)+1)) ((A:ℝ)/r^2) e (e*r):=by
    simpa only [mr,N,S,C] using ID
  change normalized_witness_deficit (1/r) ((z:ℝ)/r) (r/((A:ℝ)+1)) ((A:ℝ)/r^2) e (e*r)<2*c0/5+η at V0
  rw [←ID2] at V0
  have Sp:0<S:=by
    by_contra! h
    have J: (m:ℝ)*S/(N*C)≤0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h) (by positivity)
    have I:=mul_le_mul_of_nonneg_left (sub_le_sub_left J (2/5)) rp.le
    nlinarith only [I,V0,Bnd]
  obtain ⟨X,B,c,cb,up,Rpos,active,lower,upper⟩:=heterogeneous_group_every m z A hz4 zm Am e ep eL
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let G:=oneRandomStages (stop X) c x
  change N*(revealedOrder G-hiddenOrder G)≥(1-e)*((m:ℝ)-((z:ℝ)-1)/2-2*((m:ℝ)+1)/((A:ℝ)+1)-((m-A:ℕ):ℝ)/((A:ℝ)+1))-(A:ℝ)/(z:ℝ) at lower
  rw [Acast] at lower
  change N*(revealedOrder G-hiddenOrder G)≥S at lower
  change revealedOrder G≤C at upper
  have comp: (m:ℝ)*S/(N*C)≤(m:ℝ)*(1-hiddenOrder G/revealedOrder G):=by
    calc
      _=(m:ℝ)*(S/(N*C)):=by ring
      _≤(m:ℝ)*(S/(N*revealedOrder G)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left Sp.le (by positivity) (mul_le_mul_of_nonneg_left upper N0.le)) (Nat.cast_nonneg _)
      _≤(m:ℝ)*((N*(revealedOrder G-hiddenOrder G))/(N*revealedOrder G)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lower (by positivity)) (Nat.cast_nonneg _)
      _=_:=by field_simp <;> ring
  refine ⟨X,B,c,cb,up,Rpos,active,?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left comp _) rp.le).trans V0.le

#print axioms integer_witness_deficit_limit
#print axioms matching_actual_second_order
end
end HeterogeneousSure
end OrderValue
