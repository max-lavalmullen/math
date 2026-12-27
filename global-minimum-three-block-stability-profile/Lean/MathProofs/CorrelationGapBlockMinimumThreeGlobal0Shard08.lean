import MathProofs.CorrelationGapBlockMinimumThreeGlobal0Data
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open Finset hiding expect
open Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem c128:rationalCert 3 roots (maskData 128) (newK 128) (newDual 128):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(-1/5)] (18/5) ![(1),(-1/2),(13/10),(-12/5)]
  decide +kernel


theorem c129:rationalCert 3 roots (maskData 129) (newK 129) (newDual 129):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(1/5)] (4) ![(1),(-1/2),(13/10),(-12/5)]
  decide +kernel


theorem c130:rationalCert 3 roots (maskData 130) (newK 130) (newDual 130):=by
  change rationalCert 3 roots ![(1),(1/5),(-1/5),(-1/5),(1)] (24/5) ![(1),(-1/2),(13/10),(-12/5)]
  decide +kernel


theorem c131:rationalCert 3 roots (maskData 131) (newK 131) (newDual 131):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(-1)] (4) ![(1),(-1/3),(5/3),(-10/3)]
  decide +kernel


theorem c132:rationalCert 3 roots (maskData 132) (newK 132) (newDual 132):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(-1/3)] (14/3) ![(1),(-1/3),(5/3),(-10/3)]
  decide +kernel


theorem c133:rationalCert 3 roots (maskData 133) (newK 133) (newDual 133):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(1/3)] (16/3) ![(1),(-1/3),(5/3),(-10/3)]
  decide +kernel


theorem c134:rationalCert 3 roots (maskData 134) (newK 134) (newDual 134):=by
  change rationalCert 3 roots ![(1),(1/3),(-1/3),(-1),(1)] (6) ![(1),(-1/3),(5/3),(-10/3)]
  decide +kernel


theorem c135:rationalCert 3 roots (maskData 135) (newK 135) (newDual 135):=by
  change rationalCert 3 roots ![(1),(1),(-1),(-1),(-1)] (9/2) ![(1),(1/6),(2),(-13/3)]
  decide +kernel


theorem c136:rationalCert 3 roots (maskData 136) (newK 136) (newDual 136):=by
  change rationalCert 3 roots ![(1),(1),(-1),(-1),(1)] (4) ![(1),(1/6),(7/6),(-8/3)]
  decide +kernel


theorem c137:rationalCert 3 roots (maskData 137) (newK 137) (newDual 137):=by
  change rationalCert 3 roots ![(1),(1),(-1),(1),(-1)] (4) ![(1),(0),(2),(-4)]
  decide +kernel


theorem c138:rationalCert 3 roots (maskData 138) (newK 138) (newDual 138):=by
  change rationalCert 3 roots ![(1),(1),(-1),(1),(1)] (0) ![(1),(0),(0),(0)]
  decide +kernel


theorem c139:rationalCert 3 roots (maskData 139) (newK 139) (newDual 139):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(-1)] (9/2) ![(1),(1/6),(2),(-13/3)]
  decide +kernel


theorem c140:rationalCert 3 roots (maskData 140) (newK 140) (newDual 140):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(-1/3)] (19/6) ![(1),(1/6),(4/3),(-3)]
  decide +kernel


theorem c141:rationalCert 3 roots (maskData 141) (newK 141) (newDual 141):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(1/3)] (10/3) ![(1),(1/6),(7/6),(-8/3)]
  decide +kernel


theorem c142:rationalCert 3 roots (maskData 142) (newK 142) (newDual 142):=by
  change rationalCert 3 roots ![(1),(1),(1/3),(-1),(1)] (4) ![(1),(1/6),(7/6),(-8/3)]
  decide +kernel


theorem c143:rationalCert 3 roots (maskData 143) (newK 143) (newDual 143):=by
  change rationalCert 3 roots ![(1),(1),(1/2),(-1/2),(-1)] (35/8) ![(1),(1/8),(2),(-17/4)]
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.S0
