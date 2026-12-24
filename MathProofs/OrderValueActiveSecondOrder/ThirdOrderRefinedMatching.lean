import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedParamBound
import MathProofs.OrderValueActiveSecondOrder.GroupRefinedWitness
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- At every sufficiently large integer active horizon, an actual finite
two-point random offer realizes a correction within any margin above
4/(5 sqrt(sqrt(2/5))). -/
theorem matching_actual_refined_third_order (c:ℝ)(hc:4/(5*Real.sqrt (Real.sqrt (2/5)))<c):
    ∃ W:ℝ,1≤W ∧ ∀ (m:ℕ)(w:ℝ),W≤w → w^4=(m:ℝ) →
      ∃ (X:Law 2)(B:NNReal)(v:Fin (m+2)→NNReal),
        let x:Fin (m+2):=⟨0,by omega⟩
        let b:Fin (m+2):=⟨1,by omega⟩
        let G:=oneRandomStages (stop X) v x
        v b=B ∧ (∀ i,i≠x→v i≤B) ∧ 0<revealedOrder G ∧
        (activeSet (stop X) B v (((univ:Finset (Fin (m+2))).erase x).erase b)).card=m ∧
        w*(w^2*(2/5-(m:ℝ)*(1-hiddenOrder G/revealedOrder G))-2*Real.sqrt (2/5)/5)≤c:=by
  let β:ℝ:=Real.sqrt (2/5)
  let α:ℝ:=Real.sqrt β
  have bp:0<β:=Real.sqrt_pos.2 (by norm_num)
  have ap:0<α:=Real.sqrt_pos.2 bp
  have b2:β^2=2/5:=Real.sq_sqrt (by norm_num)
  have a2:α^2=β:=Real.sq_sqrt bp.le
  have b1:β≤1:=by
    by_contra! h
    nlinarith only [b2,mul_pos (sub_pos.mpr h) (show 0<β+1 by positivity)]
  have bhalf:1/2≤β:=by
    by_contra! h
    nlinarith only [b2,mul_pos (sub_pos.mpr h) (show 0<1/2+β by positivity)]
  have a1:α≤1:=by
    by_contra! h
    nlinarith only [a2,b1,mul_pos (sub_pos.mpr h) (show 0<α+1 by positivity)]
  have E:(2/5)*(1/α+α/β)=4/(5*α):=by rw [←a2];field_simp;ring
  have cpos:0<c:=lt_trans (by positivity) hc
  have L:=refined_correction_limit β α bp ap
  rw [E] at L
  have hc':4/(5*α)<c:=hc
  obtain ⟨W,WH⟩:=eventually_atTop.1 (L.eventually_lt_const hc')
  let T:=max W (c+4)
  refine ⟨T,by dsimp [T];linarith only [le_max_right W (c+4),cpos],?_⟩
  intro m w hw hm
  have w4:4≤w:=by linarith only [((le_max_right W (c+4)).trans hw),cpos]
  have cw:c<w:=by linarith only [((le_max_right W (c+4)).trans hw)]
  have wp:0<w:=by linarith
  let t:=refinedT β w
  let A:=refinedA α w
  let e:ℝ:=w⁻¹^8
  let H:ℝ:=Real.log (2*w^4)
  let N:ℝ:=((m:ℝ)+1)*((m:ℝ)+2)
  let S:ℝ:=(1-e)*((m:ℝ)-((t:ℝ)-1)/2-((m:ℝ)+1)/((A:ℝ)+1)-
    N*H/(2*(t:ℝ)*((A:ℝ)+1)*((A:ℝ)+2)))-(A:ℝ)/(t:ℝ)
  let C:ℝ:=5/2+1/(2*(t:ℝ))
  have ep:0<e:=by positivity
  have eL:e≤1/2:=by
    have I:w⁻¹≤1/2:=by rw [←one_div];apply (div_le_iff₀ wp).mpr;linarith
    dsimp [e]
    calc
      _≤(1/2:ℝ)^8:=pow_le_pow_left₀ (by positivity) I _
      _≤1/2:=by norm_num
  have t4:4≤t:=by
    have I:β*w^2<(t:ℝ)+1:=by dsimp [t,refinedT,secondZ];exact Nat.lt_floor_add_one _
    have J:8≤β*w^2:=by
      have W2:16≤w^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr w4) (show 0≤w+4 by linarith)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr bhalf) (sq_nonneg w),W2]
    have K:(4:ℝ)≤t:=by linarith
    exact_mod_cast K
  have tm:t≤m:=by
    have I:(t:ℝ)≤β*w^2:=by dsimp [t,refinedT,secondZ];exact Nat.floor_le (by positivity)
    have J:β*w^2≤w^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr b1) (sq_nonneg w)]
    have K:w^2≤w^4:=by nlinarith only [mul_nonneg (sq_nonneg w) (show 0≤w^2-1 by nlinarith only [w4,sq_nonneg (w-4)])]
    rw [hm] at K
    exact_mod_cast I.trans (J.trans K)
  have Am:A<m:=by
    have I:(A:ℝ)≤α*w^3:=by dsimp [A,refinedA,secondZ];exact Nat.floor_le (by positivity)
    have J:α*w^3≤w^3:=by nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (pow_nonneg wp.le 3)]
    have K:w^3<w^4:=by nlinarith only [mul_pos (pow_pos wp 3) (show 0<w-1 by linarith)]
    rw [hm] at K
    exact_mod_cast I.trans_lt (J.trans_lt K)
  have V:=refined_parameter_bound β α w bp b2 ap w4 t4
  have mr:(w^2)^2=(m:ℝ):=by rw [←hm];ring
  dsimp only at V
  rw [mr] at V
  change w*(w^2*(2/5-(m:ℝ)*S/(N*C))-2*β/5)≤refinedCorrectionBound β α w at V
  have V0:=V.trans (WH w ((le_max_left W (c+4)).trans hw)).le
  have N0:0<N:=by positivity
  have C0:0<C:=by positivity
  have Sp:0<S:=by
    by_contra! h
    have J:(m:ℝ)*S/(N*C)≤0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h) (by positivity)
    have I:=mul_le_mul_of_nonneg_left (sub_le_sub_left J (2/5)) (sq_nonneg w)
    have I2:=mul_le_mul_of_nonneg_left (sub_le_sub_right I (2*β/5)) wp.le
    have K: w<w*(w^2*(2/5)-2*β/5):=by
      have Z:0<w^2*(2/5)-2*β/5-1:=by nlinarith only [b1,w4,sq_nonneg (w-4)]
      nlinarith only [mul_pos wp Z]
    linarith only [K,I2,V0,cw]
  obtain ⟨X,B,v,cb,up,Rpos,active,lower,upper⟩:=heterogeneous_group_refined_every m t A t4 tm Am e ep eL
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let G:=oneRandomStages (stop X) v x
  have Hle:tailHarmonic (m-t)≤H:=tailHarmonic_le_panel_log m t w (by linarith) hm.symm
  have Hcoef:0≤N/(2*(t:ℝ)*(((A:ℝ)+1)*((A:ℝ)+2))):=by positivity
  have q0:0≤1-e:=by linarith only [eL]
  have HH:=mul_le_mul_of_nonneg_left Hle Hcoef
  have HH2:=mul_le_mul_of_nonneg_left (sub_le_sub_left HH ((m:ℝ)-((t:ℝ)-1)/2-((m:ℝ)+1)/((A:ℝ)+1))) q0
  have lower':S≤N*(revealedOrder G-hiddenOrder G):=by
    change N*(revealedOrder G-hiddenOrder G)≥(1-e)*((m:ℝ)-((t:ℝ)-1)/2-((m:ℝ)+1)/((A:ℝ)+1)-
      N/(2*(t:ℝ)*(((A:ℝ)+1)*((A:ℝ)+2)))*tailHarmonic (m-t))-(A:ℝ)/(t:ℝ) at lower
    have SE:S=(1-e)*((m:ℝ)-((t:ℝ)-1)/2-((m:ℝ)+1)/((A:ℝ)+1)-N/(2*(t:ℝ)*(((A:ℝ)+1)*((A:ℝ)+2)))*H)-(A:ℝ)/(t:ℝ):=by dsimp [S];ring
    rw [SE]
    linarith only [HH2,lower]
  change revealedOrder G≤C at upper
  have comp: (m:ℝ)*S/(N*C)≤(m:ℝ)*(1-hiddenOrder G/revealedOrder G):=by
    calc
      _=(m:ℝ)*(S/(N*C)):=by ring
      _≤(m:ℝ)*(S/(N*revealedOrder G)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left Sp.le (by positivity) (mul_le_mul_of_nonneg_left upper N0.le)) (Nat.cast_nonneg _)
      _≤(m:ℝ)*((N*(revealedOrder G-hiddenOrder G))/(N*revealedOrder G)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lower' (by positivity)) (Nat.cast_nonneg _)
      _=_:=by field_simp <;> ring
  refine ⟨X,B,v,cb,up,Rpos,active,?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_left comp _) (sq_nonneg w)) _) wp.le).trans V0

#print axioms matching_actual_refined_third_order
end
end HeterogeneousSure
end OrderValue
