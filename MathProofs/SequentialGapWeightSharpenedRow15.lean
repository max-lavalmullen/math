import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row15 : DyadicBox.weightSharpGridRow B W 3 16 48 15 = value 15 := by
  decide +kernel

#print axioms row15
end MathProofs.SequentialRobustLearning.WeightSharpened
