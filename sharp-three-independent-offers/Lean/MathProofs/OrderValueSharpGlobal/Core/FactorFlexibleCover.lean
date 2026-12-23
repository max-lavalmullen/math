import MathProofs.OrderValueSharpGlobal.Core.FlexibleCover
import MathProofs.OrderValueSharpGlobal.Core.FactorSelectedFormula
namespace SharpIntervals
open OrderValue OrderValueDyadic OrderValueBox
set_option maxHeartbeats 8000000
theorem factor_flexible_cover {R : Region} {M : DualMultipliers} {Z : StopChoices}
    (ok : factorSelectedCheck (eightOf (capsSharp R)) M Z = true) :
    FlexibleCoverBox R := by
  intro r hr
  apply Or.inr
  dsimp only [RowCertified]
  intro q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H V hH hJ
  have I := capsSharp_contains hr
  exact factorSelectedCheck_row_bound I.b I.ka I.kx I.ky I.kz I.kp I.ku I.kv ok hH hJ

theorem fast_flexible_cover {R : Region} {M : DualMultipliers}
    (ok : dualSelectedFastCheck (eightOf (capsSharp R)) M = true) :
    FlexibleCoverBox R := hybrid_to_flexible (dualSelectedFast_hybrid_cover ok)

theorem base_flexible_cover {R : Region} {M : DualMultipliers}
    (ok : dualSelectedCheck (eightOf (capsSharp R)) M = true) :
    FlexibleCoverBox R := hybrid_to_flexible (dualSelected_hybrid_cover ok)
#print axioms factor_flexible_cover
#print axioms fast_flexible_cover
#print axioms base_flexible_cover
end SharpIntervals
