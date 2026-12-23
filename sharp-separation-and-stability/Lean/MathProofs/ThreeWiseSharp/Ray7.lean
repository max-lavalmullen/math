import MathProofs.ThreeWiseSharp.Cert19

namespace MathProofs.ConcaveCoverage.Box
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def sharpRay7 : Ray := ![0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2]
theorem sharpMass7 : (0 : ℤ) = signedMass sharpRay7 := by decide +kernel
end MathProofs.ConcaveCoverage.Box
