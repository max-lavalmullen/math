import MathProofs.DecisionNoisyFeedbackAllBinary
import MathProofs.DecisionNoisyFeedbackExact
import MathProofs.DecisionNoisyFeedbackLimit
import MathProofs.DecisionNoisyFeedbackFiniteCompare
import MathProofs.DecisionNoisyFeedbackGarbling
import MathProofs.DecisionNoisyFeedbackIdentification
import MathProofs.DecisionNoisyFeedbackStrictOrder
namespace DecisionNoisyFeedback
open Finset Filter Topology
noncomputable section

theorem orientedTV (Q:Fin 2→Fin 2→ℝ) (S:∀ b,∑ y,Q b y=1) :
    orientedA Q+orientedB Q-1=(∑ y,|Q 0 y-Q 1 y|)/2 := by
  have S0:=S 0
  have S1:=S 1
  rw [Fin.sum_univ_two] at S0 S1
  rw [Fin.sum_univ_two]
  unfold orientedA orientedB
  rcases le_total (Q 1 0) (Q 0 0) with H|H
  · have D:Q 0 1≤Q 1 1:=by linarith
    rw [max_eq_left H,max_eq_right D,abs_of_nonneg (sub_nonneg.mpr H),abs_of_nonpos (sub_nonpos.mpr D)]
    linarith
  · have D:Q 1 1≤Q 0 1:=by linarith
    rw [max_eq_right H,max_eq_left D,abs_of_nonpos (sub_nonpos.mpr H),abs_of_nonneg (sub_nonneg.mpr D)]
    linarith

theorem strict_limit_gap (d:ℝ) (D:0<d) (D':d<1) :
    3/4+d^2/(4*(1+d)) < 3/4+d/8 := by
  have P:0<1+d:=by positivity
  have E:3/4+d/8-(3/4+d^2/(4*(1+d)))=d*(1-d)/(8*(1+d)) := by
    field_simp [P.ne'];ring
  rw [←sub_pos,E]
  have Q:0<1-d:=by linarith
  positivity

theorem arbitrary_binary_limit (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (S:∀ b,∑ y,Q b y=1) :
    Tendsto (fun n:ℕ=>generalValue (orientedA Q) (orientedB Q) n) atTop
      (𝓝 (1/2+continuousScore (orientedA Q) (orientedB Q))) := by
  obtain ⟨A,A',B,B',H,_,_⟩:=binary_orientation Q N S
  exact general_limit _ _ A A' B B' H

theorem bsc_continuum_formula (a:ℝ) (A:1/2≤a) :
    1/2+continuousScore a a=1/4+a/2+1/(8*a) := by
  unfold continuousScore
  rw [min_self]
  have P:0<a:=by linarith
  field_simp [P.ne']
  ring

#print axioms orientedTV
#print axioms strict_limit_gap
#print axioms arbitrary_binary_limit
#print axioms bsc_continuum_formula
end
end DecisionNoisyFeedback

#print axioms DecisionNoisyFeedback.binary_orientation
#print axioms DecisionNoisyFeedback.arbitrary_binary_value
#print axioms DecisionNoisyFeedback.arbitrary_binary_upper
#print axioms DecisionNoisyFeedback.arbitrary_binary_attained
#print axioms DecisionNoisyFeedback.generalDist_02
#print axioms DecisionNoisyFeedback.generalDist_03
#print axioms DecisionNoisyFeedback.generalDist_12
#print axioms DecisionNoisyFeedback.generalDist_13
#print axioms DecisionNoisyFeedback.generalDist_23
#print axioms DecisionNoisyFeedback.channel_mass_fingerprint
#print axioms DecisionNoisyFeedback.general_pair_best
#print axioms DecisionNoisyFeedback.bsc_square_identity
#print axioms DecisionNoisyFeedback.bsc_score_upper
#print axioms DecisionNoisyFeedback.bsc_relaxed_optimizer
#print axioms DecisionNoisyFeedback.balanced_product
#print axioms DecisionNoisyFeedback.bsc_balanced_bound
#print axioms DecisionNoisyFeedback.bsc_balanced_attained
#print axioms DecisionNoisyFeedback.bsc_mass_fingerprint
#print axioms DecisionNoisyFeedback.binary_branch
#print axioms DecisionNoisyFeedback.binary_pair_best
#print axioms DecisionNoisyFeedback.pair_peak
#print axioms DecisionNoisyFeedback.pair_branch_tv
#print axioms DecisionNoisyFeedback.mass_sum
#print axioms DecisionNoisyFeedback.payoff_rearrange
#print axioms DecisionNoisyFeedback.context_total_upper
#print axioms DecisionNoisyFeedback.context_total_attained
#print axioms DecisionNoisyFeedback.pair_peak_formula
#print axioms DecisionNoisyFeedback.group_pair_sum
#print axioms DecisionNoisyFeedback.ordered_dist_score
#print axioms DecisionNoisyFeedback.context_count_sum
#print axioms DecisionNoisyFeedback.bscDist_sym
#print axioms DecisionNoisyFeedback.bscDist_01
#print axioms DecisionNoisyFeedback.bscDist_02
#print axioms DecisionNoisyFeedback.bscDist_03
#print axioms DecisionNoisyFeedback.bscDist_12
#print axioms DecisionNoisyFeedback.bscDist_13
#print axioms DecisionNoisyFeedback.bscDist_23
#print axioms DecisionNoisyFeedback.bsc_bestValue
#print axioms DecisionNoisyFeedback.actual_bsc_upper
#print axioms DecisionNoisyFeedback.actual_bsc_attained
#print axioms DecisionNoisyFeedback.greedy_exact_counts
#print axioms DecisionNoisyFeedback.greedy_bsc_upper
#print axioms DecisionNoisyFeedback.greedy_bsc_attained
#print axioms DecisionNoisyFeedback.ordered_score_spread
#print axioms DecisionNoisyFeedback.generalValue_sym
#print axioms DecisionNoisyFeedback.fixedTV_finite
#print axioms DecisionNoisyFeedback.garble_payoff_exact
#print axioms DecisionNoisyFeedback.garble_value_monotone
#print axioms DecisionNoisyFeedback.continuous_square
#print axioms DecisionNoisyFeedback.continuous_upper
#print axioms DecisionNoisyFeedback.ordered_rounding_witness
#print axioms DecisionNoisyFeedback.continuous_rounding_witness
#print axioms DecisionNoisyFeedback.maxGeneralScore_approx
#print axioms DecisionNoisyFeedback.parity_square_lower
#print axioms DecisionNoisyFeedback.parity_four_square_lower
#print axioms DecisionNoisyFeedback.ordered_balance_bound
#print axioms DecisionNoisyFeedback.general_balanced_bound
#print axioms DecisionNoisyFeedback.general_balanced_attained
#print axioms DecisionNoisyFeedback.general_group_pair_sum
#print axioms DecisionNoisyFeedback.general_ordered_dist_score
#print axioms DecisionNoisyFeedback.general_context_count_sum
#print axioms DecisionNoisyFeedback.general_bestValue
#print axioms DecisionNoisyFeedback.actual_general_upper
#print axioms DecisionNoisyFeedback.actual_general_attained
#print axioms DecisionNoisyFeedback.general_greedy_counts
#print axioms DecisionNoisyFeedback.general_greedy_upper
#print axioms DecisionNoisyFeedback.general_greedy_attained
#print axioms DecisionNoisyFeedback.two_choose_cast
#print axioms DecisionNoisyFeedback.general_limit
#print axioms DecisionNoisyFeedback.fixedTV_limits
#print axioms DecisionNoisyFeedback.fixedTV_attainment
#print axioms DecisionNoisyFeedback.pureStochastic_pay
#print axioms DecisionNoisyFeedback.stochastic_attained
#print axioms DecisionNoisyFeedback.shared_upper
#print axioms DecisionNoisyFeedback.pure_mixture_exact
#print axioms DecisionNoisyFeedback.stochastic_uniform_mixture
#print axioms DecisionNoisyFeedback.stochastic_upper
#print axioms DecisionNoisyFeedback.encode_label_inverse
#print axioms DecisionNoisyFeedback.realize_label_count
#print axioms DecisionNoisyFeedback.counts_realized
#print axioms DecisionNoisyFeedback.relabel_payoff
#print axioms DecisionNoisyFeedback.relabel_value
#print axioms DecisionNoisyFeedback.actual_uniform_seed
#print axioms DecisionNoisyFeedback.greedy_uniform_upper
#print axioms DecisionNoisyFeedback.pure_noisy_upper
#print axioms DecisionNoisyFeedback.pure_noisy_attained

#print axioms DecisionNoisyFeedback.three_score
#print axioms DecisionNoisyFeedback.three_value
#print axioms DecisionNoisyFeedback.value_identification
#print axioms DecisionNoisyFeedback.binary_feedback_row_difference
#print axioms DecisionNoisyFeedback.equal_binary_difference_garbling
#print axioms DecisionNoisyFeedback.sameTV_non_garbling
#print axioms DecisionNoisyFeedback.sameTV_non_garbling_reverse
