import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row08 : DyadicBox.weightSharpGridRow B W 3 16 48 8 = value 8 := by
  decide +kernel

#print axioms row08
end MathProofs.SequentialRobustLearning.WeightSharpened
