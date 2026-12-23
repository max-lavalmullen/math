import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row06 : DyadicBox.weightSharpGridRow B W 3 16 48 6 = value 6 := by
  decide +kernel

#print axioms row06
end MathProofs.SequentialRobustLearning.WeightSharpened
