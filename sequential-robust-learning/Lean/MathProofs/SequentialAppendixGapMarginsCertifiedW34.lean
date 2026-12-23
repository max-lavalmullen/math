import MathProofs.SequentialEntropyWeightW34PrefixCertified
import MathProofs.SequentialAppendixWideMarginsW34

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_narrow_gap_margins_certified :
    (718/10^10 < contactDifference (2211/1000) (4787015/10000000)) ∧
    (contactDifference (2211/1000) (4787024/10000000) < -(789/10^10)) ∧
    (788/10^10 < contactDifference (2212/1000) (4787196/10000000)) ∧
    (contactDifference (2212/1000) (4787206/10000000) < -(913/10^10)) :=
  appendix_endpoint_gap_margins_of_weight_bound (fun _ hb _ hw ↦
    EntropyWeightW34.weight_integral_prefix_certified hb hw)

theorem appendix_wide_gap_margins_certified {b : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000)) :
    (165/10^8 < contactDifference b (47865/100000)) ∧
    (contactDifference b (47877/100000) < -(126/10^8)) :=
  appendix_wide_gap_margins_of_weight_bound (fun _ hw ↦
    EntropyWeightW34.weight_integral_prefix_certified (by norm_num) hw) hb

#print axioms appendix_narrow_gap_margins_certified
#print axioms appendix_wide_gap_margins_certified
end
end MathProofs.SequentialRobustLearning
