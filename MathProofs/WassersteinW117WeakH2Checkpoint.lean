import MathProofs.WassersteinW117TangentialCheckpoint
import MathProofs.WassersteinCanonicalGreenWeakH2
import MathProofs.WassersteinInwardSliceStrongTrace
import MathProofs.WassersteinSmoothGraphLocalExtension

/-! Private partial verification: the actual flattened canonical Green
solution has weak L² second derivatives locally. The application of
slice trace to the exact Rellich flux, and fixed-pole reverse Hölder,
remain separate. -/
open WassersteinHarmonicMapUniqueness
#print axioms canonicalGreen_flattened_weak_H2
#print axioms graphWeakH2_normal_component
#print axioms weakNormalDerivative_divide_nonvanishing
#print axioms inward_slice_strong_trace
#print axioms smooth_inward_slice_strong_trace
#print axioms smooth_graph_on_compact_extend_for_H2
