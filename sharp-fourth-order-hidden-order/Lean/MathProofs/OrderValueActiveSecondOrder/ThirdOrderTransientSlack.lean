import MathProofs.OrderValueActiveSecondOrder.ThirdOrderHiddenActualChord
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderPlateau
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Prefix deficit below the crossing increment forces an overslope
at the revealed crossing. This is valid for arbitrary increment profiles. -/
theorem crossing_transient_overslope (a v:ℕ → ℝ)(x:ℝ)(m t k:ℕ)
    (ht:1≤t)(tm:t≤m)(kt:k≤t)(mono:Monotone a)
    (veq:∀ s≤m,v s=∑ j∈range s,a j)(cross:x≤v t):
    (k:ℝ)*a (t-1)-v k≤(t:ℝ)*(a (t-1)-x/(t:ℝ)):=by
  have E:=sum_range_add a k (t-k)
  rw [Nat.add_sub_of_le kt,←veq t tm,←veq k (kt.trans tm)] at E
  have L:(∑ j∈range (t-k),a (k+j))≤((t:ℝ)-(k:ℝ))*a (t-1):=by
    calc
      _≤∑ j∈range (t-k),a (t-1):=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [nsmul_eq_mul,Nat.cast_sub kt]
  have tn:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have I:(t:ℝ)*(x/(t:ℝ))=x:=by field_simp
  nlinarith only [E,L,cross,I]

/-- Joint finite hidden and revealed budget for the actual mesoscopic
transient, without independently relaxing the two slack terms. -/
theorem transient_joint_slack (a g v:ℕ → ℝ)(x:ℝ)(m t k:ℕ)
    (t2:2≤t)(tm:t≤m)(k1:1≤k)(kt:k<t-1)(xp:0<x)
    (mono:Monotone a)(veq:∀ r≤m,v r=∑ j∈range r,a j)
    (gc:∀ r:ℕ,1≤r → r≤m → g r≤x)(gv:∀ r:ℕ,1≤r → r≤m → g r≤v r)
    (vn:∀ r≤m,0≤v r)
    (rank:∀ r s:ℕ,1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (cross:x≤v t)(pre:v (t-1)<x):
    let A:ℝ:=(m:ℝ)+1-(t:ℝ)/2-(∑ j∈range m,g (j+1))/x
    let D:ℝ:=(∑ j∈range m,v (j+1))/x-((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
    let p:ℝ:=a (t-1)/x
    let P:ℝ:=(k:ℝ)*p-v k/x
    0≤P ∧ p≥1/(t:ℝ) ∧
      (((t:ℝ)-(k:ℝ))/2)*(P+(k:ℝ)*(1/((t:ℝ)-1)-p))≤A ∧
      (((m:ℝ)-(t:ℝ))*((m:ℝ)-(t:ℝ)+1)/2)*P/(t:ℝ)≤D:=by
  dsimp only
  let T:ℝ:=t
  let K:ℝ:=k
  let P:ℝ:=K*(a (t-1)/x)-v k/x
  let A:ℝ:=(m:ℝ)+1-T/2-(∑ j∈range m,g (j+1))/x
  let D:ℝ:=(∑ j∈range m,v (j+1))/x-((m:ℝ)*((m:ℝ)+1)/(2*T)-(T-1)/2)
  have tp:0<T:=by dsimp [T];exact_mod_cast (show 0<t by omega)
  have t1:0<T-1:=by
    dsimp [T]
    have H:(2:ℝ)≤(t:ℝ):=by exact_mod_cast t2
    linarith
  have km:k≤m:=by omega
  have Pn:0≤P:=by
    have H:v k≤K*a (t-1):=by
      rw [veq k km]
      calc
        _≤∑ j∈range k,a (t-1):=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
        _=_:=by simp [K,nsmul_eq_mul]
    dsimp [P];rw [←mul_div_assoc,←sub_div];exact div_nonneg (sub_nonneg.mpr H) xp.le
  have E:=crossing_transient_overslope a v x m t k (by omega) tm (by omega) mono veq cross
  have E0:P≤T*(a (t-1)/x-1/T):=by
    apply (mul_le_mul_right xp).mp
    have I:P*x=K*a (t-1)-v k:=by dsimp [P];field_simp <;> ring
    have J:T*(a (t-1)/x-1/T)*x=T*(a (t-1)-x/T):=by field_simp <;> ring
    rw [I,J];exact E
  have pp:1/T≤a (t-1)/x:=by
    by_contra! h
    have H:=mul_neg_of_pos_of_neg tp (sub_neg.mpr h)
    linarith only [Pn,E0,H]
  refine ⟨Pn,pp,?_,?_⟩
  · have H:=hidden_chord_actual_budget a g v x m t k t2 tm k1 kt xp mono veq gc gv rank pre
    apply (mul_le_mul_right xp).mp
    have I:((T-K)/2)*(P+K*(1/(T-1)-a (t-1)/x))*x=((T-K)/2)*(K*x/(T-1)-v k):=by dsimp [P];field_simp <;> ring
    have J:A*x=x*((m:ℝ)+1-T/2)-∑ j∈range m,g (j+1):=by dsimp [A];field_simp <;> ring
    rw [I,J];exact H
  · let Q:ℝ:=((m:ℝ)-T)*((m:ℝ)-T+1)/2
    have Qn:0≤Q:=by
      dsimp [Q,T]
      have H:(t:ℝ)≤(m:ℝ):=by exact_mod_cast tm
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr H) (by linarith)) (by norm_num)
    have H:=revealed_overslope_budget a v x m t (by omega) tm mono veq vn cross
    have H0:Q*(a (t-1)/x-1/T)≤D:=by
      apply (mul_le_mul_right xp).mp
      have I:Q*(a (t-1)/x-1/T)*x=Q*(a (t-1)-x/T):=by field_simp <;> ring
      have J:D*x=(∑ j∈range m,v (j+1))-x*((m:ℝ)*((m:ℝ)+1)/(2*T)-(T-1)/2):=by dsimp [D];field_simp <;> ring
      rw [I,J];exact H
    have R:P/T≤a (t-1)/x-1/T:=(div_le_iff₀ tp).mpr (by nlinarith only [E0])
    exact (by rw [mul_div_assoc];exact (mul_le_mul_of_nonneg_left R Qn).trans H0 : Q*P/T≤D)

#print axioms crossing_transient_overslope
#print axioms transient_joint_slack
end
end HeterogeneousSure
end OrderValue
