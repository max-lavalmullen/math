import MathProofs.OrderValueSharpGlobal.Core.FastStability
open SharpIntervals OrderValueDyadic
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
namespace FrozenSelectedOld
theorem packet_r111110101110100111 : StabilityCoverBox ![⟨893353197568,962072674304⟩,⟨962072674304,1030792151040⟩,⟨137438953472,274877906944⟩,⟨962072674304,1099511627776⟩,⟨824633720832,1099511627776⟩,⟨0,1099511627776⟩,⟨549755813888,1099511627776⟩,⟨0,549755813888⟩] := by
  exact packedFastStability_cover (s := "12R4RR2R5RR") (by decide +kernel)
#print axioms packet_r111110101110100111
end FrozenSelectedOld
