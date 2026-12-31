# Formal verification

This is a self-contained source project using pinned Lean 4.22.0 and Mathlib. Project-local imports are exact copies of the corresponding canonical MathProofs files in the repository. No generated project objects are distributed.

With elan, Lean and Python 3 installed:

```sh
lake exe cache get
python3 replay.py --fresh --jobs 2
```

The replay rejects changed source hashes, a different Lean compiler version, different package pins, project-local dependency mismatches, build errors, sorry axioms and nonstandard axioms. It compiles the exact source closure to a fresh object directory and checks the listed final theorem axiom reports. The root entrypoint is MathProofs.lean. To use an already populated exact Mathlib cache, see replay.py --help for --vendor-project and --lean.

Verification correspondence:

- General representation: DecisionNoisyFeedbackCore, Symmetry, Operational. See context_total_upper, context_total_attained, actual_uniform_seed, pure_mixture_exact, shared_upper, stochastic_attained.
- Garbling and input reindexing: garble_payoff_exact, garble_value_monotone, relabel_value.
- Binary exact computation: binary_pair_best, general_pair_best, context_count_sum, general_context_count_sum, counts_realized, general_balanced_bound, actual_general_upper, actual_general_attained, arbitrary_binary_upper, arbitrary_binary_attained.
- Comparison, strict order and identification: three_value, value_identification, sameTV_non_garbling, sameTV_non_garbling_reverse, fixedTV_finite, continuous_square, maxGeneralScore_approx, general_limit, fixedTV_limits, fixedTV_attainment, strict_limit_gap, orientedTV, bsc_continuum_formula.

The final audit module DecisionNoisyFeedbackPaper lists named theorem statements in the source manifest. Only the standard Lean axioms propext, Classical.choice and Quot.sound are allowed.

The independent exact-arithmetic checks are separate:

```sh
python3 test_bsc.py
python3 test_asymmetric.py
```

These examples and enumerations do not replace kernel verification.
