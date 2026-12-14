import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row09 : DyadicBox.weightSharpGridRow B W 3 16 48 9 = value 9 := by
  decide +kernel

#print axioms row09
end MathProofs.SequentialRobustLearning.WeightSharpened
