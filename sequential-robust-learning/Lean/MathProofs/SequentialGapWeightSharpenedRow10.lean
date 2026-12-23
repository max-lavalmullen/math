import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row10 : DyadicBox.weightSharpGridRow B W 3 16 48 10 = value 10 := by
  decide +kernel

#print axioms row10
end MathProofs.SequentialRobustLearning.WeightSharpened
