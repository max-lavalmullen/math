import MathProofs.OrderValueSharpGlobal.Core.FastStability
open SharpIntervals OrderValueDyadic
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
namespace FrozenSelectedOld
theorem packet_r11111111011011110 : StabilityCoverBox ![⟨1030792151040,1099511627776⟩,⟨893353197568,962072674304⟩,⟨962072674304,1099511627776⟩,⟨824633720832,1099511627776⟩,⟨549755813888,824633720832⟩,⟨549755813888,1099511627776⟩,⟨0,549755813888⟩,⟨0,1099511627776⟩] := by
  exact packedFastStability_cover (s := "301O4OO1O7OO0104OO4OO24OOO10OO04OO4OO") (by decide +kernel)
#print axioms packet_r11111111011011110
end FrozenSelectedOld
