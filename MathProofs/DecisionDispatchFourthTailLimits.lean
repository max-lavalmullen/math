import MathProofs.DecisionDispatchFourthTailMixture
import MathProofs.DecisionDispatchFourthAsymptoticLower
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]
def mixtureMass (w:I→ℝ) (n:ℕ):ℝ:=∑ i,w i/(n:ℝ)^2
def mixtureMoment (w θ:I→ℝ) (s n:ℕ):ℝ:=∑ i,w i*(tailNode (θ i) n/(n:ℝ))^s
def mixtureMean (w θ:I→ℝ) (n:ℕ):ℝ:=(1-mixtureMoment w θ 2 n/(n:ℝ))/(1-mixtureMass w n)
def mixtureSecond (w θ:I→ℝ) (n:ℕ):ℝ:=(3-2/(n:ℝ)-mixtureMoment w θ 4 n)/(1-mixtureMass w n)
theorem mixture_mass_zero (w:I→ℝ):Tendsto (mixtureMass w) atTop (𝓝 0):=by
  have H:= (nat_real_inv_zero.pow 2).const_mul (∑ i,w i)
  norm_num at H
  apply H.congr
  intro n
  unfold mixtureMass
  simp_rw [div_eq_mul_inv]
  rw [sum_mul]
theorem mixture_moment_limit (w θ:I→ℝ) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1) (s:ℕ):
    Tendsto (mixtureMoment w θ s) atTop (𝓝 (∑ i,w i*(θ i)^s)):=by
  have H:=tendsto_finset_sum (univ:Finset I) (fun i _=>
    ((tail_round_limit (θ i) (hθ i) (hθ1 i)).pow s).const_mul (w i))
  apply H.congr
  intro n
  rfl
theorem mixture_mean_limit (w θ:I→ℝ) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1):
    Tendsto (mixtureMean w θ) atTop (𝓝 1):=by
  have H:=(mixture_moment_limit w θ hθ hθ1 2).mul nat_real_inv_zero
  have Z:=mixture_mass_zero w
  simp only [mul_zero] at H
  have A:=(tendsto_const_nhds (x:=(1:ℝ))).sub H
  have B:=(tendsto_const_nhds (x:=(1:ℝ))).sub Z
  have P:=A.div B (by norm_num : (1:ℝ)-0≠0)
  simp only [sub_zero,div_one] at P
  apply P.congr
  intro n
  change (1-mixtureMoment w θ 2 n*(1/(n:ℝ)))/(1-mixtureMass w n)=_
  unfold mixtureMean
  ring
theorem mixture_second_limit (w θ:I→ℝ) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1):
    Tendsto (mixtureSecond w θ) atTop (𝓝 (3-∑ i,w i*(θ i)^4)):=by
  have H:=mixture_moment_limit w θ hθ hθ1 4
  have Z:=mixture_mass_zero w
  have A:=((tendsto_const_nhds (x:=(3:ℝ))).sub (nat_real_inv_zero.const_mul 2)).sub H
  have B:=(tendsto_const_nhds (x:=(1:ℝ))).sub Z
  have P:=A.div B (by norm_num : (1:ℝ)-0≠0)
  simp only [mul_zero,sub_zero,div_one] at P
  apply P.congr
  intro n
  change (3-2*(1/(n:ℝ))-mixtureMoment w θ 4 n)/(1-mixtureMass w n)=_
  unfold mixtureSecond
  ring
theorem mixture_positive_eventually (w θ:I→ℝ) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (budget0:0≤∑ i,w i*(θ i)^4) (budget:∑ i,w i*(θ i)^4<2):
    ∀ᶠ n:ℕ in atTop,
      let a:= (residualNode 0 n)^2/(n:ℝ)
      let b:= (residualNode 1 n)^2/(n:ℝ)
      let c:= (residualNode 4 n)^2/(n:ℝ)
      a<b ∧ b<c ∧ 0<residualWeight a b c (mixtureMean w θ n) (mixtureSecond w θ n) ∧
      0<residualWeight b a c (mixtureMean w θ n) (mixtureSecond w θ n) ∧
      0<residualWeight c a b (mixtureMean w θ n) (mixtureSecond w θ n):=by
  have A:=residual_round_limit 0 (by norm_num)
  have B:=residual_round_limit 1 (by norm_num)
  have C:=residual_round_limit 4 (by norm_num)
  have M:=mixture_mean_limit w θ hθ hθ1
  have V:=mixture_second_limit w θ hθ hθ1
  have ⟨P,Q,R⟩:=residual_positive_full_range (3-∑ i,w i*(θ i)^4) (by linarith) (by linarith)
  have A1:=A.eventually_lt B (by norm_num)
  have B1:=B.eventually_lt C (by norm_num)
  have T1:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (residual_weight_limit A B C M V (by norm_num) (by norm_num)) P
  have T2:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (residual_weight_limit B A C M V (by norm_num) (by norm_num)) Q
  have T3:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (residual_weight_limit C A B M V (by norm_num) (by norm_num)) R
  filter_upwards [A1,B1,T1,T2,T3] with n hA hB hP hQ hR
  exact ⟨hA,hB,hP,hQ,hR⟩
/-- Every finite prescribed macroscopic tail measure with strict fourth
moment budget is realized, in every large dimension, by an exact
four/five-wise moment law. The three residual atoms are O(sqrt n). -/
theorem mixture_eventual_exact_moments (w θ:I→ℝ) (wn:∀ i,0≤w i)
    (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1) (budget:∑ i,w i*(θ i)^4<2):
    ∀ᶠ n:ℕ in atTop,
      ∃ p:(Fin 3⊕I)→ℝ, (∀ i,0≤p i) ∧ (∑ i,p i=1) ∧
      (∀ i,p (Sum.inr i)=w i/(n:ℝ)^2) ∧
      let K:Fin 3⊕I→ℝ:=Sum.elim (![residualNode 0 n,residualNode 1 n,residualNode 4 n]) (fun i=>tailNode (θ i) n)
      (∑ i,p i*(K i)^2)=n ∧
      (∑ i,p i*(K i)^4)=(n:ℝ)^2+4*(Nat.choose n 2:ℝ):=by
  have b0:0≤∑ i,w i*(θ i)^4:=sum_nonneg fun i _=>mul_nonneg (wn i) (pow_nonneg (hθ i) _)
  have H:=mixture_positive_eventually w θ hθ hθ1 b0 budget
  have E:=(mixture_mass_zero w).eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  filter_upwards [H,E,eventually_gt_atTop (0:ℕ)] with n h e hn
  let a:=residualNode 0 n
  let b:=residualNode 1 n
  let c:=residualNode 4 n
  let T (i:I):ℝ:=tailNode (θ i) n
  let Q (i:I):ℝ:=w i/(n:ℝ)^2
  let m:=mixtureMean w θ n
  let v:=mixtureSecond w θ n
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have e0:1-mixtureMass w n≠0:=by linarith
  obtain ⟨hab,hbc,ha,hb,hc⟩:=h
  have F2:(∑ i,Q i*(T i)^2/(n:ℝ))=mixtureMoment w θ 2 n/(n:ℝ):=by
    unfold mixtureMoment
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    unfold Q T
    field_simp [N.ne'] <;> ring
  have F4:(∑ i,Q i*((T i)^2/(n:ℝ))^2)=mixtureMoment w θ 4 n:=by
    unfold mixtureMoment
    apply sum_congr rfl
    intro i _
    unfold Q T
    field_simp [N.ne'] <;> ring
  have md:(1-∑ i,Q i)*m+(∑ i,Q i*(T i)^2/(n:ℝ))=1:=by
    rw [F2]
    change (1-mixtureMass w n)*mixtureMean w θ n+mixtureMoment w θ 2 n/(n:ℝ)=1
    unfold mixtureMean
    field_simp [e0]
    <;> ring
  have vd:(1-∑ i,Q i)*v+(∑ i,Q i*((T i)^2/(n:ℝ))^2)=((n:ℝ)^2+4*(Nat.choose n 2:ℝ))/(n:ℝ)^2:=by
    rw [F4,fourth_normalized_moment n hn]
    change (1-mixtureMass w n)*mixtureSecond w θ n+mixtureMoment w θ 4 n=_
    unfold mixtureSecond
    field_simp [e0,N.ne']
    <;> ring
  exact finite_tail_residual_law n a b c m v _ T Q N (fun i=>div_nonneg (wn i) (by positivity)) e hab hbc md vd ha.le hb.le hc.le
#print axioms mixture_mass_zero
#print axioms mixture_moment_limit
#print axioms mixture_mean_limit
#print axioms mixture_second_limit
#print axioms mixture_positive_eventually
#print axioms mixture_eventual_exact_moments
end
end DecisionDispatch
