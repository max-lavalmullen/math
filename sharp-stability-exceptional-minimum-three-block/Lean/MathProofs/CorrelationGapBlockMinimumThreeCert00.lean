import MathProofs.CorrelationGapBlockMinimumThreeData
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cert000:rationalCert 3 roots (maskData 0) 9 (dualData 0):=by decide +kernel
theorem cert001:rationalCert 3 roots (maskData 1) 9 (dualData 1):=by decide +kernel
theorem cert002:rationalCert 3 roots (maskData 2) 9 (dualData 2):=by decide +kernel
theorem cert003:rationalCert 3 roots (maskData 3) 9 (dualData 3):=by decide +kernel
theorem cert004:rationalCert 3 roots (maskData 4) 9 (dualData 4):=by decide +kernel
theorem cert005:rationalCert 3 roots (maskData 5) 9 (dualData 5):=by decide +kernel
theorem cert006:rationalCert 3 roots (maskData 6) 9 (dualData 6):=by decide +kernel
theorem cert007:rationalCert 3 roots (maskData 7) 9 (dualData 7):=by decide +kernel
theorem cert008:rationalCert 3 roots (maskData 8) 9 (dualData 8):=by decide +kernel
theorem cert009:rationalCert 3 roots (maskData 9) 9 (dualData 9):=by decide +kernel
#print axioms cert000
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
