import MathProofs.CorrelationGapBlockThreeExactDual
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem determinant_continuous (r:Fin 3)(δ:ℝ):Continuous (fun t:ℝ=>determinant r t δ):=by
  simp only [determinant,Bg,Bh,Ag,Ah,kg,kh,sg,sh,a,sqA,crossA]
  fun_prop

theorem g_continuousAt (r:Fin 3)(δ:ℝ):ContinuousAt (fun t:ℝ=>g r t δ) 0:=by
  unfold g
  apply ContinuousAt.div
  · simp only [B0,A0,Bg,Bh,Ag,Ah,k0,kg,kh,s0,sg,sh,a,sqA,crossA]
    fun_prop
  · exact (determinant_continuous r δ).continuousAt
  · norm_num [determinant_limit]

theorem h_continuousAt (r:Fin 3)(δ:ℝ):ContinuousAt (fun t:ℝ=>h r t δ) 0:=by
  unfold h
  apply ContinuousAt.div
  · simp only [B0,A0,Bg,Bh,Ag,Ah,k0,kg,kh,s0,sg,sh,a,sqA,crossA]
    fun_prop
  · exact (determinant_continuous r δ).continuousAt
  · norm_num [determinant_limit]

theorem k_continuousAt (r:Fin 3)(δ:ℝ):ContinuousAt (fun t:ℝ=>k r t δ) 0:=by
  unfold k k0 kg kh
  have G:=g_continuousAt r δ
  have H:=h_continuousAt r δ
  fun_prop

theorem s_continuousAt (r:Fin 3)(δ:ℝ):ContinuousAt (fun t:ℝ=>s r t δ) 0:=by
  unfold s s0 sg sh
  have G:=g_continuousAt r δ
  have H:=h_continuousAt r δ
  fun_prop

theorem dual_tendsto_zero (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0)):
    Tendsto (fun n=>k r (t n) δ) atTop (𝓝 (residueIntercept r.val)) ∧
      Tendsto (fun n=>s r (t n) δ) atTop (𝓝 (residueSlope r.val)) ∧
      Tendsto (fun n=>g r (t n) δ) atTop (𝓝 (-(7*residueSlope r.val)/24)) ∧
      Tendsto (fun n=>h r (t n) δ) atTop (𝓝 (-(29*residueSlope r.val)/24)) ∧
      Tendsto (fun n=>determinant r (t n) δ) atTop (𝓝 (-48/49)):=by
  obtain ⟨K,S,G,H⟩:=dual_values_limit r δ
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,K] using (k_continuousAt r δ).tendsto.comp T
  · simpa only [Function.comp_def,S] using (s_continuousAt r δ).tendsto.comp T
  · simpa only [Function.comp_def,G] using (g_continuousAt r δ).tendsto.comp T
  · simpa only [Function.comp_def,H] using (h_continuousAt r δ).tendsto.comp T
  · simpa only [Function.comp_def,determinant_limit] using
      ((determinant_continuous r δ).continuousAt (x:=(0:ℝ))).tendsto.comp T

theorem determinant_eventual (r:Fin 3)(δ:ℝ)(t:ℕ→ℝ)(T:Tendsto t atTop (𝓝 0)):
    ∀ᶠ n in atTop,determinant r (t n) δ≠0:=by
  obtain ⟨_,_,_,_,D⟩:=dual_tendsto_zero r δ t T
  filter_upwards [D.eventually (eventually_lt_nhds (by norm_num:(-48/49:ℝ)<0))] with n H
  exact ne_of_lt H

#print axioms dual_tendsto_zero
#print axioms determinant_eventual
end
end MathProofs.CorrelationGapBlockThreeExactDual
