import MathProofs.OrderValueSharpGlobal.Core.FastStability
open SharpIntervals OrderValueDyadic
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
namespace FrozenSelectedOld
theorem packet_r111111111001101111 : StabilityCoverBox ![⟨996432412672,1030792151040⟩,⟨1030792151040,1099511627776⟩,⟨824633720832,1099511627776⟩,⟨824633720832,1099511627776⟩,⟨824633720832,1099511627776⟩,⟨0,549755813888⟩,⟨0,549755813888⟩,⟨549755813888,1099511627776⟩] := by
  exact packedFastStability_cover (s := "144OO12OO2OO444OOO12OO2OO") (by decide +kernel)
#print axioms packet_r111111111001101111
end FrozenSelectedOld
