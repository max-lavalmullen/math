import MathProofs.OrderValueSharpGlobal.Core.LegacyFast
import MathProofs.OrderValueSharpGlobal.Core.PackedStability
namespace SharpIntervals
open OrderValueDyadic
def fastStabilityChecks (R : Region) : DualCert → Bool
  | .old => decide (0 ≤ legacyMargin 10000000000 1769950275 (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6) (R 7))
  | .stronger => strongLeafFast (capsSharp R)
  | .analytic => stabilityLeaf (capsSharp R)
  | .dual => dualLeafFast (capsSharp R)
  | .split i l r => fastStabilityChecks (cutBox R i).1 l && fastStabilityChecks (cutBox R i).2 r

theorem fastStabilityChecks_eq (R : Region) (t : DualCert) : fastStabilityChecks R t = stabilityChecks R t := by
  induction t generalizing R <;> simp_all only [fastStabilityChecks, stabilityChecks, dualLeafFast_eq,strongLeafFast_eq, legacyMargin_eq]

def packedFastStability (R : Region) (s : String) : Bool :=
  match scan 65 s.toList with
  | some (t,[]) => fastStabilityChecks R t
  | _ => false

theorem packedFastStability_cover {R : Region} {s : String} (h : packedFastStability R s = true) : StabilityCoverBox R := by
  apply packedStabilityChecks_cover (s:=s)
  simpa only [packedFastStability,packedStabilityChecks,fastStabilityChecks_eq] using h

#print axioms packedFastStability_cover
end SharpIntervals
