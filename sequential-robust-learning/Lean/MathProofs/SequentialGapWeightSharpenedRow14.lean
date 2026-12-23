import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row14 : DyadicBox.weightSharpGridRow B W 3 16 48 14 = value 14 := by
  decide +kernel

#print axioms row14
end MathProofs.SequentialRobustLearning.WeightSharpened
