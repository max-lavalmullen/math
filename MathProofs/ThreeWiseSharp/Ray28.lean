import MathProofs.ThreeWiseSharp.Cert19

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpRay28 : Ray := ![0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3]
theorem sharpMass28 : (1 : ℤ) = signedMass sharpRay28 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
