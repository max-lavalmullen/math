import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalTransfer
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem fourth_window_thin (m t:ℕ→ℕ)(b:ℝ)(bp:0<b)(M:Tendsto m atTop atTop)
    (T:Tendsto (fun n=>(t n:ℝ)*(fourthU (m n))^2) atTop (𝓝 b)):
    ∀ᶠ i in atTop,8*fourthN (m i)≤t i ∧ 128≤t i:=by
  let c:=fun i=>fourthC (m i)
  let u:=fun i=>fourthU (m i)
  let k:=fun i=>fourthN (m i)
  let ν:=fun i=>(k i:ℝ)*(c i)^5
  have C:Tendsto c atTop (𝓝 0):=fourthC_limit.comp M
  have N:Tendsto ν atTop (𝓝 1):=fourthN_scaled_limit.comp M
  have K:Tendsto (fun i=>(k i:ℝ)*u i^2) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>ν i*c i^3) atTop (𝓝 0) by simpa using N.mul (C.pow 3)).congr
    intro i
    dsimp [ν,k,c,u]
    rw [←fourthC_pow (m i)]
    ring
  have K8:Tendsto (fun i=>(8:ℝ)*(k i:ℝ)*u i^2) atTop (𝓝 0):=by
    convert K.const_mul (8:ℝ) using 1
    · ext i;ring
    · ring
  have win:=fourth_window_eventual m t b bp M T
  filter_upwards [win,(T.sub K8).eventually_const_lt (show 0<b-0 by linarith)] with i wi H
  have S:(8:ℝ)*(k i:ℝ)≤t i:=by
    change 0<(t i:ℝ)*u i^2-8*(k i:ℝ)*u i^2 at H
    by_contra! h
    linarith only [H,mul_le_mul_of_nonneg_right h.le (sq_nonneg (u i))]
  have E:8*k i≤t i:=by exact_mod_cast S
  exact ⟨E,by dsimp [k] at E;omega⟩

#print axioms fourth_window_thin
end
end HeterogeneousSure
end OrderValue
