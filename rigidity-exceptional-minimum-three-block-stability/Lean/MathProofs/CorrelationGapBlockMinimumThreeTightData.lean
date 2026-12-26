import MathProofs.CorrelationGapBlockMinimumThreeData
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
open MathProofs.CorrelationGapBlock
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

def sharpType (v:Triple):Bool:=
  v == (0,0,0) || v == (0,1,1) || v == (0,2,2) || v == (0,3,3) || v == (1,1,1) || v == (0,1,2)

def slackQ (v:Triple):ℚ:=if sharpType v then 0 else 1/3

def tightCert (i:Fin 151):Prop:=
  ∀a b c:Fin 4,a≤ b → b≤ c →
    rewardQ roots (maskData i) (a.val,b.val,c.val)+slackQ (a.val,b.val,c.val)≤
      9*(a.val:ℚ)*b.val*c.val+∑j,dualData i j*featureQ (a.val,b.val,c.val) j

instance (i:Fin 151):Decidable (tightCert i):=by unfold tightCert;infer_instance
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV
