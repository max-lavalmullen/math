import MathProofs.ThreeWiseSharp.Cert19

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpRay25 : Ray := ![0, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2]
theorem sharpMass25 : (2 : ℤ) = signedMass sharpRay25 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
