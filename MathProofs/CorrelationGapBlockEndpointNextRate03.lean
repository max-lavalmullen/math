import MathProofs.CorrelationGapBlockEndpointNextWitness03
import MathProofs.CorrelationGapBlockEndpointTVRate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability03
open MathProofs.CorrelationGapBlockGridReduction
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nextRatio (n:ℕ):ℝ:=nextGamma n*(z n).e*(L n:ℝ)^3/sharpK n
def nextRateNum:ZP:=mul (nextG activeMask) Pstar
def nextRateDen:ZP:=mul (nextD activeMask) Bpoly
def nextScaledNum:ZP:=mul LP nextRateNum
theorem next_ratio_formula (n:ℕ):nextRatio n=evaluate nextRateNum n/evaluate nextRateDen n:=by
  unfold nextRatio nextGamma sharpK nextRateNum nextRateDen
  rw [c_det,eval_mul,eval_mul]
  have E:=z_epos n
  have P:=evaluate_positive Pstar n (by positivity) winner_cost_positive
  have B:=evaluate_positive Bpoly n (by positivity) winner_num_positive
  have D:=nextD_pos n activeMask
  have Lp:0<(L n:ℝ):=by exact_mod_cast (show 0<L n from by unfold L;omega)
  field_simp [E.ne',P.ne',B.ne',D.ne',Lp.ne'] <;> ring
theorem next_ratio_strict (n:ℕ):0<nextRatio n∧nextRatio n<1:=by
  rw [next_ratio_formula]
  have D:=evaluate_positive nextRateDen n (by positivity) (by decide)
  have A:=evaluate_positive nextRateNum n (by positivity) (by decide)
  have B:=evaluate_positive (sub nextRateDen nextRateNum) n (by positivity) (by decide)
  rw [eval_sub] at B
  exact ⟨div_pos A D,(div_lt_iff₀ D).mpr (by linarith)⟩
theorem next_rate_bound (n:ℕ):|(n:ℝ)*(nextRatio n-(0:ℝ)/1)|≤1/3:=by
  rw [next_ratio_formula]
  simpa using tv_rate_from_coeff nextRateNum nextRateDen 0 1 (by decide) (by decide) (by decide) (by decide) n (by positivity)
theorem next_ratio_limit : Tendsto nextRatio atTop (𝓝 ((0:ℝ)/1)):=by
  exact tv_rate_implies_limit _ _ next_rate_bound
theorem next_scaled_formula (n:ℕ):(L n:ℝ)*nextRatio n=evaluate nextScaledNum n/evaluate nextRateDen n:=by
  rw [nextScaledNum,eval_mul,eval_L,next_ratio_formula]
  ring
theorem next_scaled_bound (n:ℕ):|(n:ℝ)*((L n:ℝ)*nextRatio n-(23:ℝ)/96)|≤1/3:=by
  rw [next_scaled_formula]
  simpa using tv_rate_from_coeff nextScaledNum nextRateDen 23 96 (by decide) (by decide) (by decide) (by decide) n (by positivity)
theorem next_scaled_limit : Tendsto (fun n:ℕ=>(L n:ℝ)*nextRatio n) atTop (𝓝 ((23:ℝ)/96)):=by
  exact tv_rate_implies_limit _ _ next_scaled_bound
#print axioms next_ratio_strict
#print axioms next_rate_bound
#print axioms next_ratio_limit
#print axioms next_scaled_bound
#print axioms next_scaled_limit
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability03
