import MathProofs.ThreeWiseEquality.Cert7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def strictRay28 : Ray := ![0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3]
theorem strictMass28 : (1 : ℤ) = signedMass strictRay28 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
