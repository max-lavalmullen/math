import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row12 : DyadicBox.weightSharpGridRow B W 3 16 48 12 = value 12 := by
  decide +kernel

#print axioms row12
end MathProofs.SequentialRobustLearning.WeightSharpened
