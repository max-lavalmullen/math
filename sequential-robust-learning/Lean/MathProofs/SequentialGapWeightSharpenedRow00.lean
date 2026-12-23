import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row00 : DyadicBox.weightSharpGridRow B W 3 16 48 0 = value 0 := by
  decide +kernel

#print axioms row00
end MathProofs.SequentialRobustLearning.WeightSharpened
