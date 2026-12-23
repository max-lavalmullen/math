import MathProofs.ThreeWiseEquality.Cert7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def strictRay35 : Ray := ![0, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 4, 4, 4, 4]
theorem strictMass35 : (-1 : ℤ) = signedMass strictRay35 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
