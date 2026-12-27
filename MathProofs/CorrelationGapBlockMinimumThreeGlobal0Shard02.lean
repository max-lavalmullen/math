import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c032:rationalCert 3 roots (maskData 32) (newK 32) (newDual 32):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(-1/3)] (8/3) ![(-1),(5/6),(7/6),(-8/3)]
  decide +kernel


theorem c033:rationalCert 3 roots (maskData 33) (newK 33) (newDual 33):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(1/3)] (10/3) ![(-1),(5/6),(7/6),(-8/3)]
  decide +kernel


theorem c034:rationalCert 3 roots (maskData 34) (newK 34) (newDual 34):=by
  change rationalCert 3 roots ![(-1),(1/3),(1),(1),(1)] (4) ![(-1),(5/6),(7/6),(-8/3)]
  decide +kernel


theorem c035:rationalCert 3 roots (maskData 35) (newK 35) (newDual 35):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(-1)] (15/4) ![(-1),(1),(7/4),(-4)]
  decide +kernel


theorem c036:rationalCert 3 roots (maskData 36) (newK 36) (newDual 36):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(-1/2)] (11/4) ![(-1),(1),(5/4),(-3)]
  decide +kernel


theorem c037:rationalCert 3 roots (maskData 37) (newK 37) (newDual 37):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(1/2)] (3) ![(-1),(1),(1),(-5/2)]
  decide +kernel


theorem c038:rationalCert 3 roots (maskData 38) (newK 38) (newDual 38):=by
  change rationalCert 3 roots ![(-1),(1/2),(1),(1/2),(1)] (7/2) ![(-1),(1),(1),(-5/2)]
  decide +kernel


theorem c039:rationalCert 3 roots (maskData 39) (newK 39) (newDual 39):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(-1),(-1)] (9/2) ![(-1),(3/2),(2),(-5)]
  decide +kernel


theorem c040:rationalCert 3 roots (maskData 40) (newK 40) (newDual 40):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(-1),(1)] (2) ![(-1),(3/2),(1/2),(-2)]
  decide +kernel


theorem c041:rationalCert 3 roots (maskData 41) (newK 41) (newDual 41):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(1),(-1)] (4) ![(7),(-4),(2),(-2)]
  decide +kernel


theorem c042:rationalCert 3 roots (maskData 42) (newK 42) (newDual 42):=by
  change rationalCert 3 roots ![(-1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  decide +kernel


theorem c043:rationalCert 3 roots (maskData 43) (newK 43) (newDual 43):=by
  change rationalCert 3 roots ![(-1),(1),(1),(-1),(-1)] (9/2) ![(-1),(3/2),(2),(-5)]
  decide +kernel


theorem c044:rationalCert 3 roots (maskData 44) (newK 44) (newDual 44):=by
  change rationalCert 3 roots ![(-1),(1),(1),(-1),(1)] (2) ![(-1),(3/2),(1/2),(-2)]
  decide +kernel


theorem c045:rationalCert 3 roots (maskData 45) (newK 45) (newDual 45):=by
  change rationalCert 3 roots ![(-1),(1),(1),(1),(-1)] (4) ![(1),(0),(2),(-4)]
  decide +kernel


theorem c046:rationalCert 3 roots (maskData 46) (newK 46) (newDual 46):=by
  change rationalCert 3 roots ![(-1),(1),(1),(1),(1)] (0) ![(1),(0),(0),(0)]
  decide +kernel


theorem c047:rationalCert 3 roots (maskData 47) (newK 47) (newDual 47):=by
  change rationalCert 3 roots ![(-3/5),(-1),(-3/5),(3/5),(-1)] (28/5) ![(-3/5),(-2/5),(2),(-18/5)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
