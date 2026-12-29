import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c112:rationalCert 3 roots (maskData 112) (newK 112) (newDual 112):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1)] (11/2) ![(1),(-1),(2),(-7/2)]
  decide +kernel


theorem c113:rationalCert 3 roots (maskData 113) (newK 113) (newDual 113):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(-1/2)] (6) ![(1),(-1),(2),(-7/2)]
  decide +kernel


theorem c114:rationalCert 3 roots (maskData 114) (newK 114) (newDual 114):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(1/2)] (7) ![(1),(-1),(2),(-7/2)]
  decide +kernel


theorem c115:rationalCert 3 roots (maskData 115) (newK 115) (newDual 115):=by
  change rationalCert 3 roots ![(1),(-1/2),(-1),(-1/2),(1)] (15/2) ![(1),(-1),(2),(-7/2)]
  decide +kernel


theorem c116:rationalCert 3 roots (maskData 116) (newK 116) (newDual 116):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1)] (6) ![(1),(-5/6),(13/6),(-4)]
  decide +kernel


theorem c117:rationalCert 3 roots (maskData 117) (newK 117) (newDual 117):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(-1/3)] (20/3) ![(1),(-5/6),(13/6),(-4)]
  decide +kernel


theorem c118:rationalCert 3 roots (maskData 118) (newK 118) (newDual 118):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(1/3)] (22/3) ![(1),(-5/6),(13/6),(-4)]
  decide +kernel


theorem c119:rationalCert 3 roots (maskData 119) (newK 119) (newDual 119):=by
  change rationalCert 3 roots ![(1),(-1/3),(-1),(-1),(1)] (8) ![(1),(-5/6),(13/6),(-4)]
  decide +kernel


theorem c120:rationalCert 3 roots (maskData 120) (newK 120) (newDual 120):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(-1)] (13/4) ![(1),(-3/4),(3/2),(-5/2)]
  decide +kernel


theorem c121:rationalCert 3 roots (maskData 121) (newK 121) (newDual 121):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(0)] (7/2) ![(1),(-3/4),(5/4),(-2)]
  decide +kernel


theorem c122:rationalCert 3 roots (maskData 122) (newK 122) (newDual 122):=by
  change rationalCert 3 roots ![(1),(0),(0),(1),(1)] (9/2) ![(1),(-3/4),(5/4),(-2)]
  decide +kernel


theorem c123:rationalCert 3 roots (maskData 123) (newK 123) (newDual 123):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(-1)] (25/7) ![(1),(-4/7),(11/7),(-20/7)]
  decide +kernel


theorem c124:rationalCert 3 roots (maskData 124) (newK 124) (newDual 124):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(-1/7)] (22/7) ![(1),(-4/7),(8/7),(-2)]
  decide +kernel


theorem c125:rationalCert 3 roots (maskData 125) (newK 125) (newDual 125):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(1/7)] (24/7) ![(1),(-4/7),(8/7),(-2)]
  decide +kernel


theorem c126:rationalCert 3 roots (maskData 126) (newK 126) (newDual 126):=by
  change rationalCert 3 roots ![(1),(1/7),(-1/7),(1/7),(1)] (30/7) ![(1),(-4/7),(8/7),(-2)]
  decide +kernel


theorem c127:rationalCert 3 roots (maskData 127) (newK 127) (newDual 127):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(-1)] (37/10) ![(1),(-1/2),(8/5),(-3)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
