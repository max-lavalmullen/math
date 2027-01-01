import MathProofs.DecisionDispatchFourthUpperLimit
import MathProofs.DecisionDispatchFourthIIDLimit
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
def fourthRobustValue (q:ℝ) (n:ℕ):ℝ:=(1+iidSlice (J:=Fin n) (feedbackR q n) (feedbackD q n))/2
theorem fourth_robust_deficit_zero (q:ℝ) (hq:0<q) (h1:q<1/2):
    Tendsto (fun n:ℕ=>(n:ℝ)^2*(fourthRobustValue q n-(1+q)/2)) atTop (𝓝 0):=by
  have H:=(iid_fourth_scaled_zero q hq h1).div_const 2
  simp only [zero_div] at H
  apply H.congr
  intro n
  change ((n:ℝ)^2*(iidSlice (J:=Fin n) (feedbackR q n) (feedbackD q n)-q))/2=_
  unfold fourthRobustValue
  ring
theorem fourth_peak_positive (q:ℝ) (hq:0<q) (h1:q<1/2):0<fourthPeak q:=
  (div_pos hq (by linarith)).trans (fourth_peak_inside q hq h1).1
/-- Sharp asymptotic upper bound for the advantage over the robust value.
Uniform in all finite models with four-wise or stronger uniform marginals
and arbitrary shared randomization. -/
theorem fourth_gain_upper (q:ℝ) (hq:0<q) (h1:q<1/2) (ε:ℝ) (he:0<ε)
    (k:ℕ) (hk:4≤k):
    ∀ᶠ n:ℕ in atTop, ∀ (Ω U:Type) [Fintype Ω] [DecidableEq Ω] [Fintype U]
      (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
      (M:marginalUniform μ F k) (t:U→KnownRows (Fin n) Ω) (w:U→ℝ)
      (wn:∀ u,0≤w u) (ws:∑ u,w u=1),
      (n:ℝ)^2*((∑ u,w u*knownRandomSuccess μ (fun _=>1/(n:ℝ))
        (symmetricQuery (feedbackR q n) (feedbackD q n)) F (t u))-fourthRobustValue q n)
        ≤fourthConstant q+ε:=by
  have A:=(fourth_upper_coefficient_limit q hq (by linarith)).eventually_lt
    (tendsto_const_nhds (x:=fourthConstant q+ε/2)) (by linarith)
  have D:=(tendsto_const_nhds (x:= -ε/2)).eventually_lt
    (fourth_robust_deficit_zero q hq h1) (by linarith)
  filter_upwards [fourth_eventual_operational_upper q hq h1 k hk,A,D] with n H a d
  intro Ω U _ _ _ μ F mn ms M t w wn ws
  have B:=H Ω U μ F mn ms M t w wn ws
  -- subtract the scaled IID correction, which tends to zero
  linarith
/-- Matching asymptotic lower bound, with every sufficiently large even or odd
dimension admitting a deterministic protocol and an exact marginal law.
Hence the universal best possible constant equals fourthConstant q. -/
theorem fourth_gain_lower (q:ℝ) (hq:0<q) (h1:q<1/2) (ε:ℝ) (he:0<ε)
    (k:ℕ) (hk:4≤k) (hku:k≤5):
    ∀ᶠ n:ℕ in atTop,
      ∃ (ν:Fin 4×(Equiv.Perm (Fin n))×Bool→ℝ) (G:Fin 4×(Equiv.Perm (Fin n))×Bool→Fin n→Bool),
      (∀ w,0≤ν w)∧(∑ w,ν w=1)∧marginalUniform ν G k∧
      ∃ enc dec, fourthConstant q-ε≤
        (n:ℝ)^2*(dispatchSuccess ν (fun _=>1/(n:ℝ))
          (symmetricQuery (feedbackR q n) (feedbackD q n)) G enc dec-fourthRobustValue q n):=by
  let θ:=fourthPeak q
  let A:=fourthConstant q
  have tp:0<θ:=fourth_peak_positive q hq h1
  have t1:θ<1:=(fourth_peak_inside q hq h1).2
  have ap:0<A:=fourth_constant_pos q hq h1
  let δ:=min (1/2) (ε/(2*A))
  have δp:0<δ:=lt_min (by norm_num) (by positivity)
  have δ1:δ<1:=lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have δA:δ*A≤ε/2:=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (ε/(2*A))) ap.le
    dsimp [δ]
    calc
      _≤ε/(2*A)*A:=H
      _=_:=by field_simp;ring
  have ht:0<(1-q)*θ-q:=by
    have L: q/(1-q)<θ:=(fourth_peak_inside q hq h1).1
    have T:0<1-q:=by linarith
    have W: q<θ*(1-q):=(div_lt_iff₀ T).mp L
    linarith
  have C:=scaled_tail_lower_limit θ q δ tp t1.le hq (by linarith)
  rw [max_eq_left ht.le] at C
  have L:((2-δ)/θ^4)*((1-θ)*((1-q)*θ-q))/2=(1-δ/2)*A:=by
    change _=(1-δ/2)*((1-θ)*((1-q)*θ-q)/θ^4)
    ring
  rw [L] at C
  have R: A-ε/2 < (1-δ/2)*A:=by nlinarith
  have T:=(tendsto_const_nhds (x:=A-ε/2)).eventually_lt C R
  have D:=(fourth_robust_deficit_zero q hq h1).eventually_lt (tendsto_const_nhds (x:=ε/2)) (by linarith)
  filter_upwards [eventually_fourth_operational_lower k hk hku θ q δ tp t1.le hq (by linarith) δp δ1,T,D] with n H tail iid
  obtain ⟨ν,G,pn,ps,marg,e,dec,V⟩:=H
  refine ⟨ν,G,pn,ps,marg,e,dec,?_⟩
  have B:=mul_le_mul_of_nonneg_left (sub_le_sub_right V (fourthRobustValue q n)) (sq_nonneg (n:ℝ))
  have eq:feedbackD q n+feedbackR q n=q:=by unfold feedbackD;ring
  -- normalize the lower expression and subtract the IID correction
  have eq2:=congrArg (fun x:ℝ=>(n:ℝ)^2*x/2) eq
  change (n:ℝ)^2*(feedbackD q n+feedbackR q n)/2=(n:ℝ)^2*q/2 at eq2
  linarith [eq2]
#print axioms fourth_robust_deficit_zero
#print axioms fourth_peak_positive
#print axioms fourth_gain_upper
#print axioms fourth_gain_lower
end
end DecisionDispatch
