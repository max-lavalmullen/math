# Proof map

The formal statements below are in the `DecisionDispatch` namespace. The independent audit entry point imports all 36 new persuasion modules and audits the statements in their complete source closure.

| Paper claim | Lean statements |
| --- | --- |
| Theorem 1 (even region): necessity, strict realizability, closed boundary | `persuasion_even_region_necessary`, `persuasion_even_region_strict_sufficient`, `persuasion_even_boundary_approximation` |
| Theorem 1 (odd region): necessity, strict realizability, closed boundary | `persuasion_odd_region_necessary`, `persuasion_odd_region_strict_sufficient`, `persuasion_odd_boundary_approximation` |
| Residual odd balance and exact price | `persuasion_residual_lower`, `persuasion_residual_attained`, `persuasion_residual_dual`, `persuasion_residual_dual_attains`, `persuasion_balanced_finite` |
| Compact moment sets and affine dual certificates | `persuasion_compact_convexHull`, `persuasion_hull_properties`, `persuasion_slice_properties`, `persuasion_slice_finite`, `persuasion_joint_properties`, `persuasion_joint_finite`, `persuasion_signed_price_separation`, `persuasion_slice_support`, `persuasion_joint_dual_certificate` |
| Localized upper comparison for arbitrary selected signal masses | `persuasion_affine_small`, `persuasion_odd_test_local`, `persuasion_joint_parity_eventual_upper`, `persuasion_parity_operational_upper`, `persuasion_joint_odd_eventual_upper`, `persuasion_operational_upper` |
| Exact positive central completion and finite signal realization | `biased_even_operational_realization`, `biased_odd_operational_realization` and their moment/orbit dependencies; `persuasion_joint_operational_realization`, `persuasion_selected_partition`, `persuasion_row_partition`, `persuasion_scaled_row_exact` |
| Theorem 2: outward obedience necessary, strict sufficient, closed boundary | `persuasion_outward_minorants`, `persuasion_threshold_odd_necessary`, `persuasion_threshold_strict_perturb`, `persuasion_threshold_strict_sufficient`, `persuasion_threshold_boundary_approximation` |
| Theorem 3: cubic frontier, both regimes | `persuasion_cubic_tangent_gap`, `persuasion_cubic_signal_bound`, `persuasion_frontier_free_witness`, `persuasion_frontier_free_price`, `persuasion_two_point_moments`, `persuasion_frontier_root`, `persuasion_cubic_mean_antitone`, `persuasion_frontier_price`, `persuasion_frontier_interior_global` |
| Exact mixed example and global optimal price | `persuasion_mixed_interior_example`, `persuasion_mixed_optimal_price`, `persuasion_mixed_global_optimality` |

The short proof of the reverse implication in the cost dual, strict uniqueness of the interior cubic root from the displayed polynomial, the diagonal sequence passage, and the economic interpretation are written in the manuscript. The verified boundary theorems are the stronger operational tolerance-at-every-sufficiently-large-horizon statements. No additional assumption of independent full priors is made.

Replay with the pinned Lean and Mathlib revision in `Lean/` using `python3 replay.py --fresh`. The independent audit was performed on a separate compiled-object directory from development, using exact source hashes. The audit does not replace replay.
