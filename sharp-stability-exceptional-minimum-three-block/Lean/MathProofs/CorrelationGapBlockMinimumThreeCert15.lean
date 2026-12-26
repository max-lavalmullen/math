import MathProofs.CorrelationGapBlockMinimumThreeData
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert150:rationalCert 3 roots (maskData 150) 9 (dualData 150):=by decide +kernel
#print axioms cert150
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
