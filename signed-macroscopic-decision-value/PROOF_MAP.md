# Proof map

All names below are in the DecisionDispatch namespace. The independent entry point audits the imported theorems and checks source hashes. The paper's finite operational statements correspond as follows.

| Manuscript statement | Lean modules and key statements |
| --- | --- |
| Section 2, centered recurrence and spectral norms | DecisionDispatchBiasedRecurrence, DecisionDispatchBiasedNorm, DecisionDispatchBiasedOddNorm, DecisionDispatchBiasedOperationalUpper (biased_monic_norm, biased_monic_tilted_norm) |
| Uniform macroscopic approximation | DecisionDispatchBiasedLeading, DecisionDispatchBiasedWeightedApproximation (biased_square_relative_error, biased_weighted_payoff_approximation) |
| Mass and odd balance | DecisionDispatchBiasedWeightedMass (biased_spectral_weight_mass, biased_spectral_weight_tilt); DecisionDispatchBiasedBalanceRepair (biased_weighted_balance_repair) |
| Theorem 1, uniform common-law upper | DecisionDispatchBiasedWeightedRegion (biased_weighted_region_eventual) |
| Section 3, positive signed residual | DecisionDispatchSignedSpectra, DecisionDispatchSignedMixture, DecisionDispatchSignedSpanning, DecisionDispatchBiasedTailResidual, DecisionDispatchBiasedResidualLaw, DecisionDispatchBiasedEvenResidual |
| Exact marginals and count/orbit realization | DecisionDispatchBiasedAssembly, DecisionDispatchBiasedEvenAssembly, DecisionDispatchBiasedOrbitConverse, DecisionDispatchBiasedRealization, DecisionDispatchBiasedEvenRealization |
| Theorem 1, converse | DecisionDispatchBiasedWeightedLower, DecisionDispatchBiasedWeightedRealization (biased_weighted_operational_realization), DecisionDispatchBiasedInteriorApprox (biased_weighted_interior_approx) |
| Section 4, pair geometry and affine dual | DecisionDispatchBiasedPairMixture (biased_pair_mixture), DecisionDispatchBiasedPairDual (biased_pair_affine_dual, biased_affine_implies_pair, biased_balanced_pair_attained) |
| Section 5, query information restriction | DecisionDispatchBiasedInformationLeaf (biased_unseen_centered_leaf, biased_leaf_centered_sum, biased_leaf_no_positive_surplus), DecisionDispatchBiasedAdaptiveQueries (biased_adaptive_query_no_surplus) |
| Corollary 2, option sharpness | DecisionDispatchBiasedOption (maximum, majorant and atoms); DecisionDispatchBiasedOptionOperational (biased_option_uniform_upper, biased_odd_option_lower, biased_even_option_lower); DecisionDispatchBiasedParityGap (biased_option_odd_strict_factor) |

The compact convex hull / Hausdorff-limit conclusion is derived from the verified uniform upper, exact realizability, interior approximation, and pair formula using the finite-dimensional compactness and finite-net argument written in Section 4. The mathematical interpretation of finite adaptive policy leaves is supplied in the paper. No unproved claim about a particular market equilibrium or novel general theory is made.

To reproduce the full check, use the pinned Lean version and Mathlib revision in Lean/, install the pinned dependencies, and run python3 replay.py --fresh there (or pass a pinned vendor project and Lean executable). The manifest pins each file and its exact imports. The audit is the output of the independent compilation of the root, not a substitute for checking the sources.
