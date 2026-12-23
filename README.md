# math

Welcome to `max-lavalmullen/math`, a growing collection of mathematical notes and proofs written up as I explore questions that catch my curiosity. Each entry pairs an accessible PDF for reading with its editable LaTeX source so every detail stays easy to check or edit.

## Proof Index

- **Sharp Panel Compression for Random-Order Stopping at Every Finite Horizon** — [PDF](./General_Horizon_Order_Information.pdf) · [LaTeX](./General_Horizon_Order_Information.tex) · [Lean 4](./MathProofs/OrderValueGeneralHorizonRelease.lean)
  Gives an exact finite-support reduction for any finite horizon, with a sharp generic mean-plus-strikes support bound and equality of attainable retention ratios. The specialized stopping panels may permit smaller supports; the sharp retention constants remain a separate problem.

- **Eleven Support Points Suffice for Four-Offer Order Information** — [PDF](./Eleven_Points_for_Four_Offers.pdf) · [LaTeX](./Eleven_Points_for_Four_Offers.tex) · [Lean 4](./MathProofs/OrderValueFourOfferRelease.lean) · [Sharp panel example](./MathProofs/OrderValueElevenPointSharpPanel.lean)
  Eleven atoms per offer preserve all four means and both optimal stopping values exactly. The arbitrary nineteen-threshold panel bound is sharp; the four-offer retention ratio and the minimum support required for its special panels remain open.

- **Extremizers Beyond Finite Laws for Three Equal-Mean Offers in Hidden Random Order** — [PDF](./Integrable_Equal_Mean_Extremizers.pdf) · [LaTeX](./Integrable_Equal_Mean_Extremizers.tex) · [Lean 4](./MathProofs/OrderValueEqualMeansIntegrableRelease.lean)
  Extends the sharp equal-mean extremizer classification from finite laws to arbitrary nonnegative integrable unit-mean sequences. An exact mean-and-continuation approximation preserves the sorting of the offers, the four-point joint limit, and the escaped mean. This does not resolve the unequal-mean problem.


- **Four Support Points Suffice for Three-Offer Order Information** — [PDF](./Four_Points_for_Three_Offers.pdf) · [LaTeX](./Four_Points_for_Three_Offers.tex) · [Lean 4](./MathProofs/OrderValueThreeFourPoint.lean) · [Sharp panel example](./MathProofs/OrderValueFourPointSharpPanel.lean)  
  Four atoms per offer preserve all the individual means and both optimal stopping values exactly. The five-strike panel bound is sharp; this does not settle sharpness for the stopping values alone.

- **Uniqueness of the Rare-Spike Extremizer for Order Information** — [PDF](./Uniqueness_Rare_Spike_Extremizer.pdf) · [LaTeX](./Uniqueness_Rare_Spike_Extremizer.tex) · [Lean 4](./MathProofs/OrderValueRareIntegrableExactLaw.lean)  
  At sufficiently small positive spike probability, no other integrable shoulder law attains the worst ratio in the rare-spike family. An explicit quadratic determines the unique mixing probability. Replay with `lake build MathProofs.OrderValueRareIntegrableExactLaw MathProofs.OrderValueRareShiftExact`.

- **Exact Order-Information Loss at Positive Spike Probability** — [PDF](./Exact_Rare_Spike_Order_Information.pdf) · [LaTeX](./Exact_Rare_Spike_Order_Information.tex) · [Lean 4 exact minimum](./MathProofs/OrderValueRareShiftExact.lean) · [Lean 4 expansion](./MathProofs/OrderValueRareShiftRate.lean)  
  At sufficiently small positive spike probability, the exact worst ratio in the rare-spike family is a one-variable rational minimum, attained by a two-point third offer. Gives the sharp first-order coefficient with a quadratic remainder. This is not a sharp bound for all triples. Replay with `lake build MathProofs.OrderValueRareShiftExact MathProofs.OrderValueRareShiftRate MathProofs.OrderValueRareShiftAENonneg`.

- **Rare Spikes and the Value of Order Information in Three-Offer Stopping** — [PDF](./Rare_Spikes_Order_Information.pdf) · [LaTeX](./Rare_Spikes_Order_Information.tex) · [Lean 4 lower bound](./MathProofs/OrderValueRareUniformRatio.lean) · [Lean 4 upper witness](./MathProofs/OrderValueRareFixedWitness.lean)  
  With one sure offer and one rare spike, the sharp limiting retention is `(267 + 4√102)/321`. At sufficiently small positive spike probability `e`, the worst retention in this family exceeds that limit by between `e/10800` and `e`. This is a result for the rare-spike family, not a sharp bound for all triples. Replay with `lake build MathProofs.OrderValueShoulderIntegrable MathProofs.OrderValueRareUniformRatio MathProofs.OrderValueRareFixedWitness`.

- **A 95% Guarantee for Hidden Random Order with Three Offers** — [PDF](./Three_Offers_95_Percent.pdf) · [LaTeX](./Three_Offers_95_Percent.tex) · [Lean 4](./MathProofs/OrderValueUniversal95.lean) · [Almost-sure version](./MathProofs/OrderValueUniversal95AENonneg.lean)
  Improves the 94% general bound to 95% for three independent nonnegative integrable offers. The earlier rare-spike witness gives an upper bound of about 95.76%; the sharp universal constant is not known. Replay with `lake build MathProofs.OrderValueUniversal95AENonneg MathProofs.OrderValueRareInfimum`.

- **A 94% Retention Bound for Three Offers in Hidden Random Order** — [PDF](./Three_Offers_94_Percent.pdf) · [LaTeX](./Three_Offers_94_Percent.tex) · [Lean 4](./MathProofs/OrderValueUniversal94.lean)  
  For three independent integrable offers, seeing labels only as they arrive retains at least `47/50` of the payoff from knowing the permutation in advance. The proof checks an exact dyadic cover; the constant is not claimed to be sharp. Replay with `lake build MathProofs.OrderValueUniversal94 MathProofs.OrderValueExactTransfer`.

- **Four-Atom Extremizers for Three Offers in Hidden Random Order** — [PDF](./Four_Atom_Envelopes.pdf) · [LaTeX](./Four_Atom_Envelopes.tex) · [Lean 4](./MathProofs/OrderValueCapPanel.lean)  
  Fixes a panel of means and capped expectations, then gives exact conditional extremes for the hidden value and the gain from order disclosure. Every strict retention counterexample reduces to four-point laws.

- **The Price of Hidden Order with Repeated Sure Offers** — [PDF](./Price_of_Hidden_Order_With_Repeated_Sure_Offers.pdf) · [LaTeX](./Price_of_Hidden_Order_With_Repeated_Sure_Offers.tex) · [Lean 4](./MathProofs/OrderValueRelease.lean)  
  Gives the exact ratio between hidden- and revealed-permutation optimal stopping with one stochastic offer, one higher sure offer, and repeated lower sure offers.
- **Three Offers in Hidden Order: A Guarantee and a Counterexample** — [PDF](./Three_Offers_Hidden_Order.pdf) · [LaTeX](./Three_Offers_Hidden_Order.tex) · [Lean 4](./MathProofs/OrderValueSpread.lean)  
  For three independent finite laws, the hidden-order optimum retains at least `8/9` of the value when the uniformly random label permutation is announced. An exact rational example disproves `24/25` beyond the two-sure-offer case.

- **The Five-Event Phase Diagram under Four-Wise Independence** — [PDF](./Five_Event_Union_Phase_Diagram.pdf) · [LaTeX](./Five_Event_Union_Phase_Diagram.tex) · [Lean 4](./MathProofs/ThreeWiseSharp/OddTVFiveExact.lean)  
  Resolves which branch wins at every distance from uniform, including exact transition intervals and two upward jumps.

- **An Exact Union Profile in Odd Dimension under Almost-Full Independence** — [PDF](./Exact_Odd_Dimension_TV_Union_Profile.pdf) · [LaTeX](./Exact_Odd_Dimension_TV_Union_Profile.tex) · [Lean 4](./MathProofs/ThreeWiseSharp/OddTVExact.lean)  
  Gives an exact finite formula for every odd dimension, with attained bounds, a closed three-event profile, and a one-spike regime near uniformity.

- **Exact Total-Variation Profiles for a Union under Almost-Full Independence in Even Dimension** — [PDF](./Even_Dimension_Exact_TV_Profile.pdf) · [LaTeX](./Even_Dimension_Exact_TV_Profile.tex) · [Lean 4](./MathProofs/ThreeWiseSharp/EvenTVExactProfile.lean)  
  Determines the minimum achievable optimal union probability at every total-variation distance from the uniform marginal vector, for every even dimension at total mass one.

- **Exact Finite-Market Guarantees for Expected-Demand Thresholds** — [PDF](./Expected_Demand_Thresholds.pdf) · [LaTeX](./Expected_Demand_Thresholds.tex) · [Lean 4](./MathProofs/ExpectedDemandThresholds.lean)  
  Determines the sharp finite-market guarantee for a static selection rule calibrated to a target expected number of qualifying observations when independent, possibly nonidentical values arrive in random order.
- **Proof of the Four-Element Pairwise-Independent Correlation Gap** — [PDF](./correlation-gap-n4-proof.pdf) · [LaTeX](./correlation-gap-n4-proof.tex)  
  Establishes the exact correlation gap under pairwise independence for ground sets of four elements.

- **The Exact Pairwise-Independent Correlation Gap at Low Total Marginal Mass** — [PDF](./Exact_Low_Mass_Correlation_Gap.pdf) · [LaTeX](./Exact_Low_Mass_Correlation_Gap.tex) · [Lean 4](./MathProofs/CorrelationGapFiniteLowMassPublished.lean)  
  Determines the sharp gap at every fixed positive low-total marginal vector in any finite dimension. One explicit law works for all monotone submodular objectives, and the union indicator attains the gap.

- **Stability of the Sharp Low-Mass Pairwise-Independent Correlation Gap** — [PDF](./Low_Mass_Correlation_Gap_Stability.pdf) · [LaTeX](./Low_Mass_Correlation_Gap_Stability.tex) · [Lean 4](./MathProofs/CorrelationGapFiniteLowMassStabilityAudit.lean)  
  Classifies all objectives attaining the sharp low-mass gap. The deficit controls the distance from a scaled nonempty-set indicator, with an optimal quadratic dependence on the least positive marginal.

- **The Low-Mass Correlation Gap under Almost-Full Independence** — [PDF](./Three_Wise_Low_Mass_Correlation_Gap.pdf) · [LaTeX](./Three_Wise_Low_Mass_Correlation_Gap.tex) · [Lean 4](./MathProofs/CorrelationGapThreeWiseLowMassAudit.lean). Shows that the full union indicator attains the exact fixed-marginal bound under `(n−1)`-wise independence and determines the sharp three-wise gap for four coordinates at every low total.
- **Even and Odd Dimensions in the Low-Mass Correlation Gap under Almost-Full Independence** — [PDF](./Even_and_Odd_Dimensions_Correlation_Gap.pdf) · [LaTeX](./Even_and_Odd_Dimensions_Correlation_Gap.tex) · [Lean 4](./MathProofs/CorrelationGapAlmostIndependentDimension.lean). Finds the exact fixed-total guarantees: uniform marginals in even dimensions, and one larger marginal in odd dimensions.
- **Interlacing and the Odd-Dimension Gain for Almost-Full Independence** — [PDF](./Interlacing_and_Odd_Gain.pdf) · [LaTeX](./Interlacing_and_Odd_Gain.tex) · [Lean 4](./MathProofs/CorrelationGapDimensionInterlacing.lean). Gives strict interlacing with the independent benchmark, an explicit uniform Poisson remainder, and a two-sided estimate for the odd-dimension gain.
- **The Global Coverage Correlation Gap under Almost-Full Independence** — [PDF](./Global_Coverage_Correlation_Gap.pdf) · [LaTeX](./Global_Coverage_Correlation_Gap.tex) · [Lean 4](./MathProofs/CorrelationGapCoverageGlobal.lean). Removes the low-total assumption for weighted coverage and proves that a single parity law attains the sharp guarantee for all features.
- **The Sharp Concave-Coverage Correlation Gap under Almost-Full Independence** — [PDF](./Global_Concave_Coverage_Correlation_Gap.pdf) · [LaTeX](./Global_Concave_Coverage_Correlation_Gap.tex) · [Lean 4](./MathProofs/CorrelationGapConcaveCoverage.lean). Proves that the same sharp guarantee holds for nonnegative mixtures of capped counts on arbitrary features, with one law for all mixtures.
- **The Sharp Four-Element Three-Wise Correlation Gap** — [PDF](./Four_Element_Three_Wise_Correlation_Gap.pdf) · [LaTeX](./Four_Element_Three_Wise_Correlation_Gap.tex) · [Lean 4](./MathProofs/CorrelationGapN4ThreeWiseGlobal.lean). Proves the exact gap of `16/11` for every nonnegative monotone submodular payoff at arbitrary four-element marginals, using one three-wise independent law for all payoffs.

- **Pointwise and Worst-Case Regret in Persuasion with an Unknown Prior and Receiver Bias** — [PDF](./Joint_Prior_Bias_Persuasion.pdf) · [LaTeX](./Joint_Prior_Bias_Persuasion.tex) · [Lean 4](./MathProofs/PersuasionPaperVerified.lean)  
  Gives a logarithmic regret guarantee for each fixed regular finite instance, and proves that worst-case regret is at least order √T even on a compact three-state family.

- **Two Least-Favorable Signal Strengths in Sequential Robust Learning** — [PDF](./Sequential_Robust_Learning.pdf) · [LaTeX](./Sequential_Robust_Learning.tex) · [Lean 4](./MathProofs/SequentialPaperVerified.lean)
  For repeated forecasts of one binary state with persistent unknown signal accuracy, proves a two-point least-favorable prior and shows that optimizing jointly over dates strictly improves on repeating the fixed-date minimax rule.

- **Uniqueness of Wasserstein Harmonic Maps with Partly Absolutely Continuous Boundary Data** — [PDF](./Wasserstein_Harmonic_Map_Uniqueness.pdf) · [LaTeX](./Wasserstein_Harmonic_Map_Uniqueness.tex) · [Lean 4](./MathProofs/WassersteinPublishedAudit.lean)  
  Proves uniqueness on connected Lipschitz source domains when the boundary laws have densities on a subset of positive surface measure, even if the other boundary laws are singular.

- **Beta Tails at Fixed Mean and a Sharp Equal-Stakes Binomial Bound** — [PDF](./Beta_Tails_and_Equal_Stakes.pdf) · [LaTeX](./Beta_Tails_and_Equal_Stakes.tex) · [Lean 4](./MathProofs/BetaPaperAudit.lean)  
  Classifies when a beta tail is monotone in concentration and proves the equal-stakes binomial bound whenever the interval from the trial probability to the threshold contains the reciprocal of a positive integer.

- **Competitive Equilibrium with Disjoint Bundle Exchanges** — [PDF](./adjacent-order-markets.pdf) · [LaTeX](./adjacent-order-markets.tex) · [Lean 4](./MathProofs/DisjointBundleExchange.lean)  
  Extends the one-wall proof to several disjoint families of bundles, classifies equal-budget existence, and identifies exactly which unequal budget shares can defeat pricing on the common face.

## Lean 4 verification

The Lean links mark papers with machine-checked proofs. The expected-demand formalization checks the exact worst-case ratio, both sharpness constructions, calibration, random arrival, and target optimization. The disjoint-bundle formalization checks the equilibrium theorem (including the equal-budget criterion) and both directions of the sharp pricing obstruction. The beta-tail formalization checks the full concentration classification, the unique crossing, the quadratic remainder estimate at small concentration, and the binomial bound with equality and sharpness. The persuasion formalization checks the pointwise logarithmic regret bound, matching square-root worst-case bounds on the compact three-state family, and the benchmark for measurable signaling. The Wasserstein formalization checks the published uniqueness theorem, the smooth singular-boundary disk counterexample, and the correspondence between the weak kinetic boundary condition and the metric trace. The paper cites a separate general existence theorem; the formalization does not reprove it. The low-total correlation-gap formalization checks the universal witness, the exact gap at fixed marginals, and sharpness at each prescribed total. The remaining entries have not yet been verified in Lean. The proofs use Lean 4.22.0 and the Mathlib revision pinned in `lake-manifest.json`. With [Elan](https://github.com/leanprover/elan) installed, run `lake exe cache get` and `lake build` from the repository root. To build the persuasion proof specifically, run `lake build +MathProofs.PersuasionPaperVerified:olean`, then `lake env lean MathProofs/PersuasionPaperVerified.lean` to print its axiom audits. To build the Wasserstein proof specifically, run `lake build MathProofs.WassersteinPublishedAudit`, then `lake env lean MathProofs/WassersteinPublishedAudit.lean` to print the nine named axiom checks. For the low-total correlation-gap proof, run `lake build MathProofs.CorrelationGapFiniteLowMassPublished`, then `lake env lean MathProofs/CorrelationGapFiniteLowMassPublished.lean` for the four named audits. For the low-mass stability result, run `lake build MathProofs.CorrelationGapFiniteLowMassStabilityAudit`, then `lake env lean MathProofs/CorrelationGapFiniteLowMassStabilityAudit.lean`. The named audits cover the equality cases, the quantitative bound at the minimum active singleton, and the two-variable obstruction to a linear dependence on the least marginal. For the almost-full independence result, run `lake build MathProofs.CorrelationGapThreeWiseLowMassAudit`, then `lake env lean MathProofs/CorrelationGapThreeWiseLowMassAudit.lean` for the ten named audits. For sequential robust learning, run `lake build MathProofs.SequentialPaperVerified` and `lake env lean MathProofs/SequentialPaperVerified.lean`. This checks the ordered-history reduction, the two headline claims and the printed Appendix bounds via exact rational certificates; it does not replay the historical binary64 implementation. The theorem audits report only Lean’s standard `propext`, `Classical.choice`, and `Quot.sound` axioms.

## Notes and Corrections

Each individual note lays out its own assumptions, notation, and credits. Since these are personal working write-ups rather than formal publications, small typos or gaps can happen. If you spot a mistake or want to suggest a clearer step, corrections are always welcome via GitHub Issues.

For the even- and odd-dimension result, run `lake build MathProofs.CorrelationGapAlmostIndependentDimension` and `lake env lean MathProofs/CorrelationGapAlmostIndependentDimension.lean`. The audits cover the fixed-total and low-total sharp guarantees and the characterization of the minimizing marginal vectors.

For the dimension-interlacing follow-up, run `lake build MathProofs.CorrelationGapDimensionInterlacing` and `lake env lean MathProofs/CorrelationGapDimensionInterlacing.lean`. The public statements audit the sharp retained value, strict interlacing, uniform first-order remainder, and odd optimizer gain.

For the global weighted-coverage result, run `lake build MathProofs.CorrelationGapCoverageGlobal` and `lake env lean MathProofs/CorrelationGapCoverageGlobal.lean`. The audits check the marginal transport, exact global guarantee, and strict proper-feature and high-total full-feature bounds.

For the concave-coverage result, run `lake build +MathProofs.CorrelationGapConcaveCoverage:olean` and `lake env lean MathProofs/CorrelationGapConcaveCoverage.lean`. The audits include the capped Poisson comparison, the parity-loss bounds, and the sharp simultaneous guarantee.

For the four-element three-wise theorem, run `lake build +MathProofs.CorrelationGapN4ThreeWiseGlobal:olean` and `lake env lean MathProofs/CorrelationGapN4ThreeWiseGlobal.lean`. It uses the stand-alone four-element objective-cone verification and exact box certificates, not the July pairwise manuscript’s general bound.

### Equality in the four-element three-wise correlation gap

[PDF](Four_Element_Three_Wise_Equality.pdf) · [LaTeX](Four_Element_Three_Wise_Equality.tex) · [Lean 4](MathProofs/ThreeWiseEquality/ExactEquality.lean)

The proof classifies every equality case for the sharp retention factor `11/16`, including the zero-value case, and proves a stronger `7/10` guarantee for every primitive ray other than the full hit. Run `lake build +MathProofs.ThreeWiseEquality.ExactEquality:olean`, then `lake env lean MathProofs/ThreeWiseEquality/ExactEquality.lean` to print the named axiom checks.

### Sharp separation and stability for the four-element three-wise correlation gap

[PDF](Sharp_Separation_and_Stability.pdf) · [LaTeX](Sharp_Separation_and_Stability.tex) · [Lean audit](MathProofs/ThreeWiseSharp/Release.lean)

The note gives the sharp `19/27` coefficient on the rays other than the full hit and quantifies how close a near-extremizer must be to the uniform-singleton law and the full-hit payoff. Run `lake build +MathProofs.ThreeWiseSharp.Release:olean`, then `lake env lean MathProofs/ThreeWiseSharp/Release.lean` for the named axiom audits.

### The exact total-variation profile for the four-element full hit

[PDF](Exact_TV_Profile_for_Four_Hits.pdf) · [LaTeX](Exact_TV_Profile_for_Four_Hits.tex) · [Lean proof](MathProofs/ThreeWiseSharp/ExactFullHitProfile.lean)

At total marginal mass one, the optimum excess is quadratic up to total variation one half, then cubic, with a discontinuity at the transition. The proof also improves the leading coefficient in normalized-payoff law stability to the sharp value two. Run `lake build +MathProofs.ThreeWiseSharp.ExactFullHitProfile:olean`, then `lake env lean MathProofs/ThreeWiseSharp/ExactFullHitProfile.lean`.

### The exact total-variation profile in every even dimension

[PDF](Even_Dimension_Exact_TV_Profile.pdf) · [LaTeX](Even_Dimension_Exact_TV_Profile.tex) · [Lean proof](MathProofs/ThreeWiseSharp/EvenTVExactProfile.lean)

The two-level minimizing vector has `min(n/2, floor(n(1 − L)))` upper-level entries, where `L` is total variation from uniform. The main theorem in Lean verifies the bound for all admissible marginal vectors and attainment both by a marginal vector and by a law. Reproduce the checks with `lake build +MathProofs.ThreeWiseSharp.EvenTVExactProfile:olean`, then `lake env lean MathProofs/ThreeWiseSharp/EvenTVExactProfile.lean`. The named axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`.

### Exact union profiles in odd dimension

[PDF](Exact_Odd_Dimension_TV_Union_Profile.pdf) · [LaTeX](Exact_Odd_Dimension_TV_Union_Profile.tex) · [Lean main theorem](MathProofs/ThreeWiseSharp/OddTVExact.lean) · [Lean corollaries](MathProofs/ThreeWiseSharp/OddTVSpike.lean)

For every odd dimension at total marginal mass one, the exact union profile is a finite minimum of branches solved by endpoints or unique roots. The formalization also gives the closed three-event curve and proves that one larger marginal is optimal in an explicit neighborhood of uniformity. Reproduce verification with `lake build +MathProofs.ThreeWiseSharp.OddTVSpike:olean`. Then run `lake env lean` on `MathProofs/ThreeWiseSharp/OddTVExact.lean`, `MathProofs/ThreeWiseSharp/OddTVThree.lean`, and `MathProofs/ThreeWiseSharp/OddTVSpike.lean` to display the four main named axiom audits.

### The five-event phase diagram

[PDF](Five_Event_Union_Phase_Diagram.pdf) · [LaTeX](Five_Event_Union_Phase_Diagram.tex) · [Lean main theorem](MathProofs/ThreeWiseSharp/OddTVFiveExact.lean) · [Lean boundary jumps](MathProofs/ThreeWiseSharp/OddTVFiveJumps.lean)

Classifies the optimizing branches `1, 2, 3, 2, 1`, isolates the two algebraic ties, and proves both right-hand jumps. Reproduce with `lake build +MathProofs.ThreeWiseSharp.OddTVFiveJumps:olean`, then `lake env lean MathProofs/ThreeWiseSharp/OddTVFiveExact.lean` and `lake env lean MathProofs/ThreeWiseSharp/OddTVFiveJumps.lean` for the four named axiom audits.

### The price of hidden order with repeated sure offers

[PDF](Price_of_Hidden_Order_With_Repeated_Sure_Offers.pdf) · [LaTeX](Price_of_Hidden_Order_With_Repeated_Sure_Offers.tex) · [Lean proof and axiom audit](MathProofs/OrderValueRelease.lean)

For one stochastic offer and repeated low deterministic offers plus one high deterministic offer, the exact loss from learning the order only on arrival is a finite maximum of explicit rational numbers. The uniform sharp retention is `24/25`. This is a comparison of two online policies, not against a prophet who sees values. Reproduce with `lake build +MathProofs.OrderValueRelease:olean` and `lake env lean MathProofs/OrderValueRelease.lean`.

### Three offers in hidden order

[PDF](Three_Offers_Hidden_Order.pdf) · [LaTeX](Three_Offers_Hidden_Order.tex) · [Lean guarantee](MathProofs/OrderValueSpread.lean) · [Lean counterexample](MathProofs/OrderValueCounterexample.lean)

The proof establishes the universal `8/9` retention floor and computes the exact counterexample ratio `338876/353833 < 24/25`. On the pinned Lean 4.22.0 and Mathlib toolchain, run `lake build +MathProofs.OrderValueSpread:olean`; then run `lake env lean MathProofs/OrderValueCounterexample.lean` and `lake env lean MathProofs/OrderValueSpread.lean` for the model, theorem, and axiom audits.

### Four-atom extremizers for three hidden-order offers

Run `lake build +MathProofs.OrderValueCapPanel:olean`, then `lake env lean MathProofs/OrderValueEnvelopeSharp.lean`, `lake env lean MathProofs/OrderValueFourAtomModel.lean`, and `lake env lean MathProofs/OrderValueCapPanel.lean`. The axiom audits cover the simultaneous row extremizers, the fixed-panel result, and the four-point test for every proposed retention factor in `[0,1]`.

### The sharp price of hidden random order for three equal-mean offers

[PDF](Equal_Mean_Sharp_Order_Information.pdf) · [LaTeX](Equal_Mean_Sharp_Order_Information.tex) · [Lean 4 release audit](MathProofs/OrderValueEqualMeansRelease.lean)

For independent nonnegative integrable offers of a common positive mean, the exact worst-case retention relative to advance knowledge of a uniform permutation is `(26 + 8√34)/75` (about 96.8635%). No instance attains that infimum; a 1/2/3-atom rare-spike family approaches it. The note also characterizes the joint weak limit of all finite unit-mean extremizing sequences and proves that only the highest-stop offer loses mean at infinity. The unequal-mean problem is not solved by this result.

Run `lake build +MathProofs.OrderValueEqualMeansRelease:olean`, then `lake env lean MathProofs/OrderValueEqualMeansRelease.lean` for the ten named axiom audits. The proof uses an exact 833-leaf dyadic Bernstein cover (832 internal splits), not numerical sampling. The build is substantial; the certificate modules are split so it can be resumed. The theorem statements and data certificates are included in source, with the pinned Lean and Mathlib versions. The [source checksums](Equal_Mean_Sharp_SOURCE.sha256) bind the complete dependency closure, PDF, LaTeX, and toolchain manifest.


### Extremizers beyond finite laws

[PDF](Integrable_Equal_Mean_Extremizers.pdf) · [LaTeX](Integrable_Equal_Mean_Extremizers.tex) · [Lean 4 release audit](MathProofs/OrderValueEqualMeansIntegrableRelease.lean)

This follow-up removes the finite-support hypothesis from the preceding paper's limiting classification. It shows that the lowest and middle offers remain uniformly integrable while the highest loses exactly `(19 - 2√34)/10` of its mean at infinity. The retention factor is unchanged. The proof uses arbitrarily accurate finite approximations preserving both the unit mean and the exact continuation at one, then transfers marginal and joint tests and proves the tail limits. Run `lake build +MathProofs.OrderValueEqualMeansIntegrableRelease:olean`, then `lake env lean MathProofs/OrderValueEqualMeansIntegrableRelease.lean` for the ten named standard-axiom audits. The [source checksums](Integrable_Equal_Mean_Extremizers_SOURCE.sha256) include the preceding proof's dependency closure and all new sources.
