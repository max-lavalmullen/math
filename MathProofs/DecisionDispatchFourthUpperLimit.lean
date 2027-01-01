import MathProofs.DecisionDispatchFourthAsymptoticLower
import MathProofs.DecisionDispatchFourthScalar
import MathProofs.DecisionDispatchKrawtchoukSharpUpper
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
def fourthEta (q:ℝ) (n:ℕ):ℝ:=(n:ℝ)*(feedbackR q n)^2/(feedbackD q n)^2
def fourthA (q:ℝ) (n:ℕ):ℝ:=fourthConstant q+2*feedbackR q n/(q/2)^4
def fourthUpperCoefficient (q:ℝ) (n:ℕ):ℝ:=
  fourthA q n*(1-1/(n:ℝ))/(1-fourthEta q n)^2
theorem fourth_eta_zero (q:ℝ) (hq:0<q) (h1:q<1):Tendsto (fourthEta q) atTop (𝓝 0):=by
  have A:= (feedback_nr_limit q hq h1).mul (feedback_r_zero q)
  have B:=(feedback_d_limit q).pow 2
  have C:=A.div B (pow_ne_zero _ hq.ne')
  simp only [mul_zero,zero_div] at C
  apply C.congr
  intro n
  change ((n:ℝ)*feedbackR q n*feedbackR q n)/(feedbackD q n)^2=_
  unfold fourthEta
  ring
theorem fourth_a_limit (q:ℝ):Tendsto (fourthA q) atTop (𝓝 (fourthConstant q)):=by
  simpa [fourthA] using (tendsto_const_nhds (x:=fourthConstant q)).add (((feedback_r_zero q).const_mul 2).div_const ((q/2)^4))
theorem fourth_upper_coefficient_limit (q:ℝ) (hq:0<q) (h1:q<1):
    Tendsto (fourthUpperCoefficient q) atTop (𝓝 (fourthConstant q)):=by
  have B:=(tendsto_const_nhds (x:=(1:ℝ))).sub (fourth_eta_zero q hq h1)
  have C:=(fourth_a_limit q).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub nat_real_inv_zero)
  have H:=C.div (B.pow 2) (by norm_num : ((1:ℝ)-0)^2≠0)
  simp only [sub_zero,one_pow,mul_one,div_one] at H
  exact H
theorem fourth_eventual_channel_bounds (q:ℝ) (hq:0<q) (h1:q<1/2):
    ∀ᶠ n:ℕ in atTop, 2≤n ∧ 0<feedbackR q n ∧ q/2≤feedbackD q n ∧
      feedbackD q n+(n:ℝ)*feedbackR q n=1 ∧ 0≤fourthEta q n ∧ fourthEta q n<1:=by
  have P:=feedback_mass_eventual q hq (by linarith)
  have D:=(tendsto_const_nhds (x:=q/2)).eventually_lt (feedback_d_limit q) (by linarith)
  have E:=(fourth_eta_zero q hq (by linarith)).eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),P,D,E] with n hn p d e
  exact ⟨hn,p.1,d.le,p.2.2,by unfold fourthEta;positivity,e⟩
/-- Exact full stochastic upper envelope, simultaneously for every admissible
finite hidden law and every random protocol at dimension n. -/
theorem fourth_eventual_operational_upper (q:ℝ) (hq:0<q) (h1:q<1/2)
    (k:ℕ) (hk:4≤k):
    ∀ᶠ n:ℕ in atTop, ∀ (Ω U:Type) [Fintype Ω] [DecidableEq Ω] [Fintype U]
      (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
      (M:marginalUniform μ F k) (t:U→KnownRows (Fin n) Ω) (w:U→ℝ)
      (wn:∀ u,0≤w u) (ws:∑ u,w u=1),
      (n:ℝ)^2*((∑ u,w u*knownRandomSuccess μ (fun _=>1/(n:ℝ))
        (symmetricQuery (feedbackR q n) (feedbackD q n)) F (t u))-(1+q)/2)
        ≤fourthUpperCoefficient q n:=by
  filter_upwards [fourth_eventual_channel_bounds q hq h1] with n H
  intro Ω U _ _ _ μ F mn ms M t w wn ws
  obtain ⟨hn,hr,hd,mass,η0,η1⟩:=H
  let r:=feedbackR q n
  let d:=feedbackD q n
  let A:=fourthA q n
  let η:=fourthEta q n
  have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have dp:0<d:=by dsimp [d];linarith
  have ap:0≤A:=by unfold A fourthA;exact add_nonneg (fourth_constant_pos q hq h1).le (by positivity)
  have eq:q=d+r:=by dsimp [d,feedbackD];ring
  have B:=operational_sharp_level_upper (J:=Fin n) k 2 (by omega) (by omega)
    (by simpa using hn) (by simp;omega) r d A η hr dp ap (by simpa using mass)
    η0 η1.le (by simp [η,fourthEta,r,d]) (by simpa [walshErr] using η1)
    (by intro θ hθ hθ1;simpa [A,fourthA,Fintype.card_fin] using fourth_channel_majorant q r d n θ hq h1 hr.le hd eq mass hθ hθ1)
    μ F mn ms M t w wn ws
  simp only [Fintype.card_fin] at B
  have E: (n:ℝ)^2*((1+d+r+(A/(n:ℝ)^4)*4/(1-η)^2*(Nat.choose n 2:ℝ))/2-(1+q)/2)=fourthUpperCoefficient q n:=by
    rw [Nat.cast_choose_two]
    unfold fourthUpperCoefficient
    change _=A*(1-1/(n:ℝ))/(1-η)^2
    have Eη:1-η≠0:=by dsimp [η];linarith
    have hη2:(1-η)^2≠0:=pow_ne_zero _ Eη
    rw [eq]
    field_simp [N.ne',Eη,hη2]
    <;> ring
  have D:=mul_le_mul_of_nonneg_left (sub_le_sub_right B ((1+q)/2)) (sq_nonneg (n:ℝ))
  norm_num [walshErr] at D
  simpa only [one_div,r,d] using D.trans_eq E
#print axioms fourth_eta_zero
#print axioms fourth_a_limit
#print axioms fourth_upper_coefficient_limit
#print axioms fourth_eventual_channel_bounds
#print axioms fourth_eventual_operational_upper
end
end DecisionDispatch
