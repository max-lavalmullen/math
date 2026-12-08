import MathProofs.ExpectedDemandSharpness
import MathProofs.ExpectedDemandArrival

/-!
# Exact finite-market guarantees for expected-demand thresholds

* `ExpectedDemand.exact_expected_demand_ratio`: main theorem, including
  constant-market and rare-spike sharpness.
* `ExpectedDemand.admissionFloor_shifted`: exact finite binomial reduction.
* `ExpectedDemand.exists_calibrated_realized` and
  `ExpectedDemand.same_expected_demand_same_qualifiers`: stochastic calibration.
* `ExpectedDemand.product_arrival_payoff`: the independent random-order model.
* `ExpectedDemand.exists_best_target` and
  `ExpectedDemand.example_crossing_enclosure`: target optimization and example.

The auxiliary files separate calibration, counting, optimization,
and the sharpness constructions.
-/

#print axioms ExpectedDemand.exact_expected_demand_ratio
#print axioms ExpectedDemand.admissionFloor_shifted
#print axioms ExpectedDemand.exists_calibrated_realized
#print axioms ExpectedDemand.same_expected_demand_same_qualifiers
#print axioms ExpectedDemand.product_arrival_integrable
#print axioms ExpectedDemand.product_arrival_payoff
#print axioms ExpectedDemand.exists_best_target
#print axioms ExpectedDemand.example_crossing_enclosure
