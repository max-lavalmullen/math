import MathProofs.OrderValueActiveSecondOrder.GroupWitness
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderInteger
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 0

/-- Matching actual finite-law panels at every sufficiently large integer
horizon, not only along fourth powers. -/
theorem matching_actual_third_order :
    ∃ T:ℝ,1≤T ∧ ∀ (m:ℕ)(r:ℝ), T≤r → r^2=(m:ℝ) →
      ∃ (X:Law 2)(B:NNReal)(c:Fin (m+2)→NNReal),
        let x:Fin (m+2):=⟨0,by omega⟩
        let b:Fin (m+2):=⟨1,by omega⟩
        let G:=oneRandomStages (stop X) c x
        c b=B ∧ (∀ i, i≠x→c i≤B) ∧
        0<revealedOrder G ∧
        (activeSet (stop X) B c (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
        r*(2/5-(m:ℝ)*(1-hiddenOrder G/revealedOrder G))≤2*Real.sqrt (2/5)/5+10/Real.sqrt r:=by
  let c0:ℝ:=Real.sqrt (2/5)
  have cp:0<c0:=Real.sqrt_pos.2 (by norm_num)
  have csq:c0^2=2/5:=Real.sq_sqrt (by norm_num)
  have c1:c0≤1:=by nlinarith only [cp,csq]
  have Valid:=second_parameter_valid c0 cp
  obtain ⟨T,HT⟩:=eventually_atTop.1 Valid
  let U:=max (max T 4) 30
  refine ⟨U, by dsimp [U];linarith only [le_max_right (max T 4) (30:ℝ)],?_⟩
  intro m r hr mr
  have r4:4≤r:=(le_max_right T 4).trans ((le_max_left _ _).trans hr)
  have r30:30≤r:=(le_max_right _ _).trans hr
  have rp:0<r:=by linarith
  have sqrt1:1≤Real.sqrt r:=Real.le_sqrt_of_sq_le (by linarith)
  have Bnd:2*c0/5+10/Real.sqrt r<(2/5)*r:=by
    have H:10/Real.sqrt r≤10:=by apply (div_le_iff₀ (by linarith : 0<Real.sqrt r)).mpr;linarith
    linarith only [H,c1,r30]
  have V0:=integer_witness_rate c0 r cp csq r4
  obtain ⟨hz4,hzm,hAm,ep,eL⟩:=HT r ((le_max_left T 4).trans ((le_max_left _ _).trans hr))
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
  change normalized_witness_deficit (1/r) ((z:ℝ)/r) (r/((A:ℝ)+1)) ((A:ℝ)/r^2) e (e*r)≤2*c0/5+10/Real.sqrt r at V0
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
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left comp _) rp.le).trans V0

#print axioms matching_actual_third_order
end
end HeterogeneousSure
end OrderValue
