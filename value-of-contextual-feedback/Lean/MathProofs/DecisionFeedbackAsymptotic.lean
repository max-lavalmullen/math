import MathProofs.DecisionFeedbackCoverage
namespace DecisionFeedback
open Finset Filter
open scoped Topology
noncomputable section

theorem factor_scaled_tendsto (L i:ℕ) (L0:0<L) :
    Tendsto (fun q:ℕ=>((L*q-i:ℕ):ℝ)/(q:ℝ)) atTop (𝓝 (L:ℝ)) := by
  have H : Tendsto (fun q:ℕ=>(L:ℝ)-(i:ℝ)/(q:ℝ)) atTop (𝓝 ((L:ℝ)-0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (i:ℝ))
  rw [sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (max i 1)] with q hq
  have iq:i≤q:=(le_max_left _ _).trans hq
  have Q:0<(q:ℝ):=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hq))
  rw [Nat.cast_sub (iq.trans (Nat.le_mul_of_pos_left q L0)),Nat.cast_mul]
  field_simp [Q.ne']

theorem choose_scaled_tendsto (L k:ℕ) (L0:0<L) :
    Tendsto (fun q:ℕ=>((L*q).choose k:ℝ)/(q:ℝ)^k) atTop
      (𝓝 ((L:ℝ)^k/(k.factorial:ℝ))) := by
  have T : Tendsto (fun q:ℕ=>∏ i∈range k,((L*q-i:ℕ):ℝ)/(q:ℝ)) atTop
    (𝓝 (∏ i∈range k,(L:ℝ))) :=
    tendsto_finset_prod _ fun i _=>factor_scaled_tendsto L i L0
  rw [prod_const,card_range] at T
  have U:=T.div_const (k.factorial:ℝ)
  refine U.congr' (Filter.Eventually.of_forall fun q=>?_ )
  rw [prod_div_distrib,prod_const,card_range,←Nat.cast_prod,←Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have F:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  by_cases Q:(q:ℝ)^k=0
  · simp [Q]
  · field_simp [Q,F.ne']
    <;> ring

theorem exact_value_limit (L h:ℕ) (L0:0<L) :
    Tendsto (fun q:ℕ=>exactValue (L*q) L h) atTop
      (𝓝 ((2-(L:ℝ)*(1/(L:ℝ))^(h+1))/(h+1))) := by
  let k:=h+1
  have KC : (k:ℝ)=(h:ℝ)+1 := by simp [k]
  have A:=choose_scaled_tendsto 1 k (by omega)
  have A' : Tendsto (fun q:ℕ=>(q.choose k:ℝ)/(q:ℝ)^k) atTop
      (𝓝 (1/(k.factorial:ℝ))) := by simpa using A
  have B:=choose_scaled_tendsto L k L0
  have LP:0<(L:ℝ):=by exact_mod_cast L0
  have FP:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have NN: ((L:ℝ)^k/(k.factorial:ℝ))≠0:=ne_of_gt (by positivity)
  have T:=A'.div B NN
  have Ctwo : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have V:=(Ctwo.sub (T.const_mul (L:ℝ))).div_const (k:ℝ)
  have lim : (2-(L:ℝ)*((1/(k.factorial:ℝ))/((L:ℝ)^k/(k.factorial:ℝ))))/(k:ℝ)=
      (2-(L:ℝ)*(1/(L:ℝ))^(h+1))/(h+1) := by
    rw [←KC]
    change (2-(L:ℝ)*((1/(k.factorial:ℝ))/((L:ℝ)^k/(k.factorial:ℝ))))/(k:ℝ)=
      (2-(L:ℝ)*(1/(L:ℝ))^k)/(k:ℝ)
    rw [one_div_pow]
    field_simp [FP.ne',LP.ne']
    <;> ring
  rw [lim] at V
  refine V.congr' ?_
  filter_upwards [eventually_ge_atTop k] with q hq
  have Q0:0<q:=by dsimp [k] at hq;omega
  have C:0<((L*q).choose k:ℝ):=by exact_mod_cast Nat.choose_pos (hq.trans (Nat.le_mul_of_pos_left q L0))
  have Q:0<(q:ℝ)^k:=pow_pos (by exact_mod_cast Q0) _
  have H:0<(k:ℝ):=by dsimp [k];positivity
  unfold exactValue minMono
  rw [Nat.mul_div_cancel_left q L0,Nat.mul_mod_right,zero_mul,add_zero,Nat.cast_mul]
  rw [←KC]
  simp only [Pi.div_apply]
  change (2-(L:ℝ)*((q.choose k:ℝ)/(q:ℝ)^k/(((L*q).choose k:ℝ)/(q:ℝ)^k)))/(k:ℝ)=
    (2*((L*q).choose k:ℝ)-(L:ℝ)*(q.choose k:ℝ))/(((L*q).choose k:ℝ)*(k:ℝ))
  field_simp [C.ne',Q.ne',H.ne']
  <;> ring

#print axioms choose_scaled_tendsto
#print axioms exact_value_limit
end
end DecisionFeedback
