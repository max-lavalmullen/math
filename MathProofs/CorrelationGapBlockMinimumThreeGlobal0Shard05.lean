import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c080:rationalCert 3 roots (maskData 80) (newK 80) (newDual 80):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(-1)] (22/7) ![(1/7),(-2/7),(10/7),(-18/7)]
  decide +kernel


theorem c081:rationalCert 3 roots (maskData 81) (newK 81) (newDual 81):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(-1/7)] (22/7) ![(1/7),(-2/7),(8/7),(-2)]
  decide +kernel


theorem c082:rationalCert 3 roots (maskData 82) (newK 82) (newDual 82):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(1/7)] (24/7) ![(1/7),(-2/7),(8/7),(-2)]
  decide +kernel


theorem c083:rationalCert 3 roots (maskData 83) (newK 83) (newDual 83):=by
  change rationalCert 3 roots ![(1/7),(-1/7),(1/7),(1),(1)] (30/7) ![(1/7),(-2/7),(8/7),(-2)]
  decide +kernel


theorem c084:rationalCert 3 roots (maskData 84) (newK 84) (newDual 84):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(-1)] (39/10) ![(1/5),(1/10),(8/5),(-17/5)]
  decide +kernel


theorem c085:rationalCert 3 roots (maskData 85) (newK 85) (newDual 85):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(-1/5)] (22/5) ![(1/5),(1/10),(3/2),(-16/5)]
  decide +kernel


theorem c086:rationalCert 3 roots (maskData 86) (newK 86) (newDual 86):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(1/5)] (24/5) ![(1/5),(1/10),(3/2),(-16/5)]
  decide +kernel


theorem c087:rationalCert 3 roots (maskData 87) (newK 87) (newDual 87):=by
  change rationalCert 3 roots ![(1/5),(1/5),(-1/5),(-1),(1)] (28/5) ![(1/5),(1/10),(3/2),(-16/5)]
  decide +kernel


theorem c088:rationalCert 3 roots (maskData 88) (newK 88) (newDual 88):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(-1)] (6) ![(1/2),(-5/8),(17/8),(-4)]
  decide +kernel


theorem c089:rationalCert 3 roots (maskData 89) (newK 89) (newDual 89):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(-1/2)] (13/2) ![(1/2),(-5/8),(17/8),(-4)]
  decide +kernel


theorem c090:rationalCert 3 roots (maskData 90) (newK 90) (newDual 90):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(1/2)] (15/2) ![(1/2),(-5/8),(17/8),(-4)]
  decide +kernel


theorem c091:rationalCert 3 roots (maskData 91) (newK 91) (newDual 91):=by
  change rationalCert 3 roots ![(1/2),(-1/2),(-1),(-1),(1)] (8) ![(1/2),(-5/8),(17/8),(-4)]
  decide +kernel


theorem c092:rationalCert 3 roots (maskData 92) (newK 92) (newDual 92):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(-1)] (9/2) ![(1/2),(1/2),(2),(-9/2)]
  decide +kernel


theorem c093:rationalCert 3 roots (maskData 93) (newK 93) (newDual 93):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(-1/2)] (7/2) ![(1/2),(1/2),(3/2),(-7/2)]
  decide +kernel


theorem c094:rationalCert 3 roots (maskData 94) (newK 94) (newDual 94):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(1/2)] (3) ![(1/2),(1/2),(1),(-5/2)]
  decide +kernel


theorem c095:rationalCert 3 roots (maskData 95) (newK 95) (newDual 95):=by
  change rationalCert 3 roots ![(1/2),(1),(1/2),(-1),(1)] (7/2) ![(1/2),(1/2),(1),(-5/2)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
