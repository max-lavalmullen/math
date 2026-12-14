import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row11 : DyadicBox.weightSharpGridRow B W 3 16 48 11 = value 11 := by
  decide +kernel

#print axioms row11
end MathProofs.SequentialRobustLearning.WeightSharpened
