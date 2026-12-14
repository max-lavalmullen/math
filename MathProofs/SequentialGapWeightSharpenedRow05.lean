import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row05 : DyadicBox.weightSharpGridRow B W 3 16 48 5 = value 5 := by
  decide +kernel

#print axioms row05
end MathProofs.SequentialRobustLearning.WeightSharpened
