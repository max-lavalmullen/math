import MathProofs.WassersteinW117WeakH2Checkpoint
import MathProofs.WassersteinCanonicalGreenGradientTrace
import MathProofs.WassersteinTangentialTraceZeroLimit
import MathProofs.WassersteinWeightedSquareTraceLimit
import MathProofs.WassersteinFlattenedRellichTraceAlgebra

/-! Private partial checkpoint. Actual Green weak H² and strong inward
gradient traces in smooth local charts are checked. The truncated
Rellich limit and higher-dimensional fixed-pole RH are not checked. -/
open WassersteinHarmonicMapUniqueness
#print axioms canonicalGreen_flattened_weak_H2
#print axioms canonicalGreen_flattened_component_strong_trace
#print axioms zero_tangential_trace_from_strong_slices
#print axioms weighted_L2_inner_tendsto_fixed
#print axioms graphProjected_zero_tangent
#print axioms projected_poisson_square_control
