import MathProofs.OrderValueSharpGlobal.Core.FastStability
open SharpIntervals OrderValueDyadic
set_option maxHeartbeats 800000000
set_option maxRecDepth 120000
namespace FrozenSelectedOld
theorem packet_r111111111110101111011 : StabilityCoverBox ![⟨1065151889408,1099511627776⟩,⟨996432412672,1030792151040⟩,⟨1030792151040,1099511627776⟩,⟨824633720832,962072674304⟩,⟨549755813888,824633720832⟩,⟨549755813888,1099511627776⟩,⟨549755813888,1099511627776⟩,⟨0,1099511627776⟩] := by
  exact packedFastStability_cover (s := "40123OO3OO34OO2O6OO143OO7O7O5O6O7OO3O4OO013OO3O4OO37OO1OO") (by decide +kernel)
#print axioms packet_r111111111110101111011
end FrozenSelectedOld
