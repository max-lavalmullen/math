import MathProofs.SequentialGapWeightSharpenedValues
namespace MathProofs.SequentialRobustLearning.WeightSharpened

set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row03 : DyadicBox.weightSharpGridRow B W 3 16 48 3 = value 3 := by
  decide +kernel

#print axioms row03
end MathProofs.SequentialRobustLearning.WeightSharpened
