import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row13 : DyadicBox.weightSharpGridRow B W 3 16 48 13 = value 13 := by
  decide +kernel

#print axioms row13
end MathProofs.SequentialRobustLearning.WeightSharpened
