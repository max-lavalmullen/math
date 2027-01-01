import MathProofs.DecisionDispatchGridLimits
import MathProofs.DecisionDispatchFourthMoment
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
def tailMass (θ δ:ℝ) (n:ℕ):ℝ:=(2-δ)/(θ^4*(n:ℝ)^2)
def tailNode (θ:ℝ) (n:ℕ):ℝ:=roundMagnitude n (θ*(n:ℝ))
def residualNode (x:ℝ) (n:ℕ):ℝ:=roundMagnitude n (Real.sqrt ((n:ℝ)*x))
def residualMean (θ δ:ℝ) (n:ℕ):ℝ:=(1-tailMass θ δ n*(tailNode θ n)^2/(n:ℝ))/(1-tailMass θ δ n)
def residualSecond (θ δ:ℝ) (n:ℕ):ℝ:=(3-2/(n:ℝ)-tailMass θ δ n*((tailNode θ n)^2/(n:ℝ))^2)/(1-tailMass θ δ n)
theorem tail_mass_zero (θ δ:ℝ) (hθ:0<θ):
    Tendsto (tailMass θ δ) atTop (𝓝 0):=by
  have H: Tendsto (fun n:ℕ=> ((2-δ)/θ^4)*(1/(n:ℝ))^2) atTop (𝓝 0):=by
    simpa using ((nat_real_inv_zero.pow 2).const_mul ((2-δ)/θ^4))
  apply H.congr
  intro n
  unfold tailMass
  by_cases hn:n=0
  · simp [hn]
  · have N:(n:ℝ)≠0:=by exact_mod_cast hn
    field_simp [hθ.ne',N]
theorem residual_mean_limit (θ δ:ℝ) (hθ:0<θ) (h1:θ≤1):
    Tendsto (residualMean θ δ) atTop (𝓝 1):=by
  have T:=tail_round_limit θ hθ.le h1
  have Z:=tail_mass_zero θ δ hθ
  have H:=((nat_real_inv_zero.mul (T.pow 2)).const_mul ((2-δ)/θ^4))
  have E:Tendsto (fun n:ℕ=>tailMass θ δ n*(tailNode θ n)^2/(n:ℝ)) atTop (𝓝 0):=by
    simp only [zero_mul,mul_zero] at H
    apply H.congr
    intro n
    unfold tailMass tailNode
    by_cases hn:n=0
    · simp [hn]
    · have N:(n:ℝ)≠0:=by exact_mod_cast hn
      field_simp [hθ.ne',N]
      <;> ring <;> tauto
  unfold residualMean
  have A:= (tendsto_const_nhds (x:= (1:ℝ))).sub E
  have B:= (tendsto_const_nhds (x:= (1:ℝ))).sub Z
  simpa using A.div B (by norm_num : (1:ℝ)-0≠0)
theorem residual_second_limit (θ δ:ℝ) (hθ:0<θ) (h1:θ≤1):
    Tendsto (residualSecond θ δ) atTop (𝓝 (1+δ)):=by
  have T:=tail_round_limit θ hθ.le h1
  have Z:=tail_mass_zero θ δ hθ
  have H:= (T.pow 4).const_mul ((2-δ)/θ^4)
  have E:Tendsto (fun n:ℕ=>tailMass θ δ n*((tailNode θ n)^2/(n:ℝ))^2) atTop (𝓝 (2-δ)):=by
    have Q:((2-δ)/θ^4)*θ^4=2-δ:=div_mul_cancel₀ _ (pow_ne_zero _ hθ.ne')
    rw [Q] at H
    apply H.congr
    intro n
    unfold tailMass tailNode
    by_cases hn:n=0
    · simp [hn]
    · have N:(n:ℝ)≠0:=by exact_mod_cast hn
      field_simp [hθ.ne',N]
      <;> ring
  have I:=nat_real_inv_zero.const_mul 2
  have A:= ((tendsto_const_nhds (x:= (3:ℝ))).sub I).sub E
  have B:= (tendsto_const_nhds (x:= (1:ℝ))).sub Z
  have Q:=A.div B (by norm_num : (1:ℝ)-0≠0)
  have X:(3:ℝ)-2*0-(2-δ)=1+δ:=by ring
  rw [X] at Q
  simp only [sub_zero,div_one] at Q
  unfold residualSecond
  apply Q.congr
  intro n
  change (3-2*(1/(n:ℝ))-tailMass θ δ n*((tailNode θ n)^2/(n:ℝ))^2)/(1-tailMass θ δ n)=_
  ring
theorem residual_weight_limit {a b c m v:ℕ→ℝ} {α β γ μ ν:ℝ}
    (ha:Tendsto a atTop (𝓝 α)) (hb:Tendsto b atTop (𝓝 β))
    (hc:Tendsto c atTop (𝓝 γ)) (hm:Tendsto m atTop (𝓝 μ)) (hv:Tendsto v atTop (𝓝 ν))
    (hab:α≠β) (hac:α≠γ):
    Tendsto (fun n=>residualWeight (a n) (b n) (c n) (m n) (v n)) atTop
      (𝓝 (residualWeight α β γ μ ν)):=by
  unfold residualWeight
  exact ((hv.sub ((hb.add hc).mul hm)).add (hb.mul hc)).div ((ha.sub hb).mul (ha.sub hc))
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
theorem residual_eventually_positive (θ δ:ℝ) (hθ:0<θ) (h1:θ≤1) (hd:0<δ) (hd1:δ<1):
    ∀ᶠ n:ℕ in atTop,
      let a:ℝ:=(residualNode 0 n)^2/(n:ℝ)
      let b:ℝ:=(residualNode 1 n)^2/(n:ℝ)
      let c:ℝ:=(residualNode 2 n)^2/(n:ℝ)
      a<b ∧ b<c ∧ 0<residualWeight a b c (residualMean θ δ n) (residualSecond θ δ n) ∧
      0<residualWeight b a c (residualMean θ δ n) (residualSecond θ δ n) ∧
      0<residualWeight c a b (residualMean θ δ n) (residualSecond θ δ n):=by
  have A:=residual_round_limit 0 (by norm_num)
  have B:=residual_round_limit 1 (by norm_num)
  have C:=residual_round_limit 2 (by norm_num)
  have M:=residual_mean_limit θ δ hθ h1
  have V:=residual_second_limit θ δ hθ h1
  have ⟨P,Q,R⟩:=residual_positive_at_target δ hd hd1
  have A1:=A.eventually_lt B (by norm_num)
  have B1:=B.eventually_lt C (by norm_num)
  have T1:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (residual_weight_limit A B C M V (by norm_num) (by norm_num)) P
  have T2:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (residual_weight_limit B A C M V (by norm_num) (by norm_num)) Q
  have T3:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (residual_weight_limit C A B M V (by norm_num) (by norm_num)) R
  filter_upwards [A1,B1,T1,T2,T3] with n hA hB hP hQ hR
  exact ⟨hA,hB,hP,hQ,hR⟩
#print axioms tail_mass_zero
#print axioms residual_mean_limit
#print axioms residual_second_limit
#print axioms residual_weight_limit
#print axioms residual_eventually_positive
end
end DecisionDispatch
