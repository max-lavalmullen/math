import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row02 : DyadicBox.weightSharpGridRow B W 3 16 48 2 = value 2 := by
  decide +kernel

#print axioms row02
end MathProofs.SequentialRobustLearning.WeightSharpened
