import MathProofs.ThreeWiseEquality.Cert7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def strictRay26 : Ray := ![0, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
theorem strictMass26 : (1 : ℤ) = signedMass strictRay26 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
