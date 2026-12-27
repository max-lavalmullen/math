import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c064:rationalCert 3 roots (maskData 64) (newK 64) (newDual 64):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(-1/5)] (18/5) ![(-1/5),(-1/10),(13/10),(-12/5)]
  decide +kernel


theorem c065:rationalCert 3 roots (maskData 65) (newK 65) (newDual 65):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(1/5)] (4) ![(-1/5),(-1/10),(13/10),(-12/5)]
  decide +kernel


theorem c066:rationalCert 3 roots (maskData 66) (newK 66) (newDual 66):=by
  change rationalCert 3 roots ![(-1/5),(-1/5),(1/5),(1),(1)] (24/5) ![(-1/5),(-1/10),(13/10),(-12/5)]
  decide +kernel


theorem c067:rationalCert 3 roots (maskData 67) (newK 67) (newDual 67):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(-1)] (27/7) ![(-1/7),(2/7),(11/7),(-24/7)]
  decide +kernel


theorem c068:rationalCert 3 roots (maskData 68) (newK 68) (newDual 68):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(-1/7)] (30/7) ![(-1/7),(2/7),(10/7),(-22/7)]
  decide +kernel


theorem c069:rationalCert 3 roots (maskData 69) (newK 69) (newDual 69):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(1/7)] (32/7) ![(-1/7),(2/7),(10/7),(-22/7)]
  decide +kernel


theorem c070:rationalCert 3 roots (maskData 70) (newK 70) (newDual 70):=by
  change rationalCert 3 roots ![(-1/7),(1/7),(-1/7),(-1),(1)] (38/7) ![(-1/7),(2/7),(10/7),(-22/7)]
  decide +kernel


theorem c071:rationalCert 3 roots (maskData 71) (newK 71) (newDual 71):=by
  change rationalCert 3 roots ![(0),(-1),(-1),(0),(-1)] (13/2) ![(0),(-3/4),(9/4),(-4)]
  decide +kernel


theorem c072:rationalCert 3 roots (maskData 72) (newK 72) (newDual 72):=by
  change rationalCert 3 roots ![(0),(-1),(-1),(0),(0)] (15/2) ![(0),(-3/4),(9/4),(-4)]
  decide +kernel


theorem c073:rationalCert 3 roots (maskData 73) (newK 73) (newDual 73):=by
  change rationalCert 3 roots ![(0),(-1),(-1),(0),(1)] (17/2) ![(0),(-3/4),(9/4),(-4)]
  decide +kernel


theorem c074:rationalCert 3 roots (maskData 74) (newK 74) (newDual 74):=by
  change rationalCert 3 roots ![(0),(0),(0),(0),(-1)] (7/2) ![(0),(0),(3/2),(-3)]
  decide +kernel


theorem c075:rationalCert 3 roots (maskData 75) (newK 75) (newDual 75):=by
  change rationalCert 3 roots ![(0),(0),(0),(0),(0)] (3) ![(0),(0),(1),(-2)]
  decide +kernel


theorem c076:rationalCert 3 roots (maskData 76) (newK 76) (newDual 76):=by
  change rationalCert 3 roots ![(0),(0),(0),(0),(1)] (4) ![(0),(0),(1),(-2)]
  decide +kernel


theorem c077:rationalCert 3 roots (maskData 77) (newK 77) (newDual 77):=by
  change rationalCert 3 roots ![(0),(1),(1),(0),(-1)] (17/4) ![(0),(3/4),(2),(-9/2)]
  decide +kernel


theorem c078:rationalCert 3 roots (maskData 78) (newK 78) (newDual 78):=by
  change rationalCert 3 roots ![(0),(1),(1),(0),(0)] (9/4) ![(0),(3/4),(1),(-5/2)]
  decide +kernel


theorem c079:rationalCert 3 roots (maskData 79) (newK 79) (newDual 79):=by
  change rationalCert 3 roots ![(0),(1),(1),(0),(1)] (1) ![(0),(3/4),(1/4),(-1)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
