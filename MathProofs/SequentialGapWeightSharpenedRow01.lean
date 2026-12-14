import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row01 : DyadicBox.weightSharpGridRow B W 3 16 48 1 = value 1 := by
  decide +kernel

#print axioms row01
end MathProofs.SequentialRobustLearning.WeightSharpened
