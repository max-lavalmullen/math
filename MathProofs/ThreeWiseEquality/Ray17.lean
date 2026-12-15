import MathProofs.ThreeWiseEquality.Cert7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def strictRay17 : Ray := ![0, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2]
theorem strictMass17 : (1 : ℤ) = signedMass strictRay17 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
