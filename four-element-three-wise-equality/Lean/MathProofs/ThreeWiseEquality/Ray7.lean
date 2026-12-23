import MathProofs.ThreeWiseEquality.Cert7

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def strictRay7 : Ray := ![0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2]
theorem strictMass7 : (0 : ℤ) = signedMass strictRay7 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
