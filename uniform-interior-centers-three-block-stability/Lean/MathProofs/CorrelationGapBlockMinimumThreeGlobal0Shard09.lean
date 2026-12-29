import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c144:rationalCert 3 roots (maskData 144) (newK 144) (newDual 144):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(-1/2)] (27/8) ![(1),(1/8),(3/2),(-13/4)]
  decide +kernel


theorem c145:rationalCert 3 roots (maskData 145) (newK 145) (newDual 145):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(1/2)] (5/2) ![(1),(1/8),(7/8),(-2)]
  decide +kernel


theorem c146:rationalCert 3 roots (maskData 146) (newK 146) (newDual 146):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(1)] (3) ![(1),(1/8),(7/8),(-2)]
  decide +kernel


theorem c147:rationalCert 3 roots (maskData 147) (newK 147) (newDual 147):=by
  change rationalCert 3 roots ![(1),(1),(1),(-1),(-1)] (4) ![(1),(0),(2),(-4)]
  decide +kernel


theorem c148:rationalCert 3 roots (maskData 148) (newK 148) (newDual 148):=by
  change rationalCert 3 roots ![(1),(1),(1),(-1),(1)] (0) ![(1),(0),(0),(0)]
  decide +kernel


theorem c149:rationalCert 3 roots (maskData 149) (newK 149) (newDual 149):=by
  change rationalCert 3 roots ![(1),(1),(1),(1),(-1)] (4) ![(1),(0),(2),(-4)]
  decide +kernel


theorem c150:rationalCert 3 roots (maskData 150) (newK 150) (newDual 150):=by
  change rationalCert 3 roots ![(1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
