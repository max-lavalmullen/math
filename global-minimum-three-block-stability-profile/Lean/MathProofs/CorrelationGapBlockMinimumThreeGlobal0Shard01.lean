import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c016:rationalCert 3 roots (maskData 16) (newK 16) (newDual 16):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(-1)] (4) ![(-1),(1/3),(5/3),(-10/3)]
  decide +kernel


theorem c017:rationalCert 3 roots (maskData 17) (newK 17) (newDual 17):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(-1/3)] (14/3) ![(-1),(1/3),(5/3),(-10/3)]
  decide +kernel


theorem c018:rationalCert 3 roots (maskData 18) (newK 18) (newDual 18):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(1/3)] (16/3) ![(-1),(1/3),(5/3),(-10/3)]
  decide +kernel


theorem c019:rationalCert 3 roots (maskData 19) (newK 19) (newDual 19):=by
  change rationalCert 3 roots ![(-1),(-1/3),(1/3),(1),(1)] (6) ![(-1),(1/3),(5/3),(-10/3)]
  decide +kernel


theorem c020:rationalCert 3 roots (maskData 20) (newK 20) (newDual 20):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(-1)] (18/5) ![(-1),(1/2),(3/2),(-16/5)]
  decide +kernel


theorem c021:rationalCert 3 roots (maskData 21) (newK 21) (newDual 21):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(-1/5)] (22/5) ![(-1),(1/2),(3/2),(-16/5)]
  decide +kernel


theorem c022:rationalCert 3 roots (maskData 22) (newK 22) (newDual 22):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(1/5)] (24/5) ![(-1),(1/2),(3/2),(-16/5)]
  decide +kernel


theorem c023:rationalCert 3 roots (maskData 23) (newK 23) (newDual 23):=by
  change rationalCert 3 roots ![(-1),(-1/5),(1/5),(1/5),(1)] (28/5) ![(-1),(1/2),(3/2),(-16/5)]
  decide +kernel


theorem c024:rationalCert 3 roots (maskData 24) (newK 24) (newDual 24):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(-1)] (24/7) ![(-1),(4/7),(10/7),(-22/7)]
  decide +kernel


theorem c025:rationalCert 3 roots (maskData 25) (newK 25) (newDual 25):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(-1/7)] (30/7) ![(-1),(4/7),(10/7),(-22/7)]
  decide +kernel


theorem c026:rationalCert 3 roots (maskData 26) (newK 26) (newDual 26):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(1/7)] (32/7) ![(-1),(4/7),(10/7),(-22/7)]
  decide +kernel


theorem c027:rationalCert 3 roots (maskData 27) (newK 27) (newDual 27):=by
  change rationalCert 3 roots ![(-1),(-1/7),(1/7),(-1/7),(1)] (38/7) ![(-1),(4/7),(10/7),(-22/7)]
  decide +kernel


theorem c028:rationalCert 3 roots (maskData 28) (newK 28) (newDual 28):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(-1)] (15/4) ![(-1),(3/4),(3/2),(-7/2)]
  decide +kernel


theorem c029:rationalCert 3 roots (maskData 29) (newK 29) (newDual 29):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(0)] (4) ![(-1),(3/4),(5/4),(-3)]
  decide +kernel


theorem c030:rationalCert 3 roots (maskData 30) (newK 30) (newDual 30):=by
  change rationalCert 3 roots ![(-1),(0),(0),(-1),(1)] (5) ![(-1),(3/4),(5/4),(-3)]
  decide +kernel


theorem c031:rationalCert 3 roots (maskData 31) (newK 31) (newDual 31):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(-1)] (7/2) ![(-1),(5/6),(5/3),(-11/3)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
