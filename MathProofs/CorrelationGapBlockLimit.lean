import MathProofs.CorrelationGapBlockUniform
import MathProofs.CorrelationGapBlockInstance
namespace MathProofs.CorrelationGapBlock
open Filter Topology
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

theorem product_retention_ge_limit (m:ℕ)(hm:0<m):
    1-Real.exp (-1)≤1-(1-1/(m:ℝ))^m:=by
  have mp:0<(m:ℝ):=by exact_mod_cast hm
  have mx:1≤(m:ℝ):=by exact_mod_cast hm
  have H:1-1/(m:ℝ)≤Real.exp (-(1/(m:ℝ))):=by linarith only [Real.add_one_le_exp (-(1/(m:ℝ)))]
  have C:=pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one mp).mpr mx)) H m
  rw [←Real.exp_nat_mul,show (m:ℝ)*(-(1/(m:ℝ)))= -1 by field_simp [mp.ne']] at C
  linarith

/-- Uniform nonasymptotic rate to 1-1/e for every pairwise law,
not merely for the maximizing law. -/
theorem uniform_block_rate (m l:ℕ)(hm:1<m)(hl:0<l)(q:Law (Ground m l))
    (hq:IsPI q (fun _=>1/(m:ℝ))):
    |expect q coverage-(1-Real.exp (-1))|≤
      Real.exp (-1)*(1/(2*(m:ℝ))+1/((m:ℝ)*((m:ℝ)-1)))+1/(2*(l:ℝ)):=by
  have mp:0<m:=by omega
  have H:=pairwise_block_uniform_bound m l mp hl q hq
  have G:=product_retention_ge_limit m mp
  have R:=finite_block_rate m l hm hl
  have HR:=abs_le.mp H
  have E:0≤((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ)):=by positivity
  apply abs_le.mpr
  constructor <;> linarith only [HR.1,HR.2,G,R]

/-- Every sequence of pairwise-independent rectangular block laws
with both dimensions growing has the same normalized coverage limit. -/
theorem uniform_block_coverage_limit (m l:ℕ→ℕ)
    (M:Tendsto m atTop atTop)(L:Tendsto l atTop atTop)
    (q:∀ n,Law (Ground (m n) (l n)))
    (hq:∀ᶠ n in atTop,IsPI (q n) (fun _=>1/(m n:ℝ))):
    Tendsto (fun n=>expect (q n) coverage) atTop (𝓝 (1-Real.exp (-1))):=by
  obtain ⟨G,B⟩:=block_bounds_limit m l M L
  have E:Tendsto (fun n=>((m n:ℝ)-1)^2/(2*(m n:ℝ)^2*(l n:ℝ))) atTop (𝓝 0):=by
    convert B.sub G using 1
    · funext n;ring
    · ring
  have low:Tendsto (fun n=>1-(1-1/(m n:ℝ))^(m n)-((m n:ℝ)-1)^2/(2*(m n:ℝ)^2*(l n:ℝ))) atTop (𝓝 (1-Real.exp (-1))):=by
    simpa using G.sub E
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low B
  · filter_upwards [hq,M.eventually_gt_atTop 0,L.eventually_gt_atTop 0] with n H MP LP
    have I:=abs_le.mp (pairwise_block_uniform_bound (m n) (l n) MP LP (q n) H)
    linarith only [I.1]
  · filter_upwards [hq,M.eventually_gt_atTop 0,L.eventually_gt_atTop 0] with n H MP LP
    have I:=abs_le.mp (pairwise_block_uniform_bound (m n) (l n) MP LP (q n) H)
    linarith only [I.2]

#print axioms product_retention_ge_limit
#print axioms uniform_block_rate
#print axioms uniform_block_coverage_limit
end
end MathProofs.CorrelationGapBlock
