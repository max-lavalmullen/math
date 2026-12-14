import MathProofs.SequentialEntropyWeightW34Row000
import MathProofs.SequentialEntropyWeightW34Row001
import MathProofs.SequentialEntropyWeightW34Row002
import MathProofs.SequentialEntropyWeightW34Row003
import MathProofs.SequentialEntropyWeightW34Row004
import MathProofs.SequentialEntropyWeightW34Row005
import MathProofs.SequentialEntropyWeightW34Row006
import MathProofs.SequentialEntropyWeightW34Row007
import MathProofs.SequentialEntropyWeightW34Row008
import MathProofs.SequentialEntropyWeightW34Row009
import MathProofs.SequentialEntropyWeightW34Row010
import MathProofs.SequentialEntropyWeightW34Row011
import MathProofs.SequentialEntropyWeightW34Row012
import MathProofs.SequentialEntropyWeightW34Row013
import MathProofs.SequentialEntropyWeightW34Row014
import MathProofs.SequentialEntropyWeightW34Row015
import MathProofs.SequentialEntropyWeightW34Row016
import MathProofs.SequentialEntropyWeightW34Row017
import MathProofs.SequentialEntropyWeightW34Row018
import MathProofs.SequentialEntropyWeightW34Row019
import MathProofs.SequentialEntropyWeightW34Row020
import MathProofs.SequentialEntropyWeightW34Row021
import MathProofs.SequentialEntropyWeightW34Row022
import MathProofs.SequentialEntropyWeightW34Row023
import MathProofs.SequentialEntropyWeightW34Row024
import MathProofs.SequentialEntropyWeightW34Row025
import MathProofs.SequentialEntropyWeightW34Row026
import MathProofs.SequentialEntropyWeightW34Row027
import MathProofs.SequentialEntropyWeightW34Row028
import MathProofs.SequentialEntropyWeightW34Row029
import MathProofs.SequentialEntropyWeightW34Row030
import MathProofs.SequentialEntropyWeightW34Row031
import MathProofs.SequentialEntropyWeightW34Row032
import MathProofs.SequentialEntropyWeightW34Row033
import MathProofs.SequentialEntropyWeightW34Row034
import MathProofs.SequentialEntropyWeightW34Row035
import MathProofs.SequentialEntropyWeightW34Row036
import MathProofs.SequentialEntropyWeightW34Row037
import MathProofs.SequentialEntropyWeightW34Row038
import MathProofs.SequentialEntropyWeightW34Row039
import MathProofs.SequentialEntropyWeightW34Row040
import MathProofs.SequentialEntropyWeightW34Row041
import MathProofs.SequentialEntropyWeightW34Row042
import MathProofs.SequentialEntropyWeightW34Row043
import MathProofs.SequentialEntropyWeightW34Row044
import MathProofs.SequentialEntropyWeightW34Row045
import MathProofs.SequentialEntropyWeightW34Row046
import MathProofs.SequentialEntropyWeightW34Row047
import MathProofs.SequentialEntropyWeightW34Row048
import MathProofs.SequentialEntropyWeightW34Row049
import MathProofs.SequentialEntropyWeightW34Row050
import MathProofs.SequentialEntropyWeightW34Row051
import MathProofs.SequentialEntropyWeightW34PrefixPreflight

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
noncomputable section
set_option maxHeartbeats 25000000

private theorem allPrefixRows (j : Fin 52) :
    weightSumBoxes B W (obsTile (liftPrefix j)) = some (rows (liftPrefix j)) := by
  fin_cases j
  · exact row000
  · exact row001
  · exact row002
  · exact row003
  · exact row004
  · exact row005
  · exact row006
  · exact row007
  · exact row008
  · exact row009
  · exact row010
  · exact row011
  · exact row012
  · exact row013
  · exact row014
  · exact row015
  · exact row016
  · exact row017
  · exact row018
  · exact row019
  · exact row020
  · exact row021
  · exact row022
  · exact row023
  · exact row024
  · exact row025
  · exact row026
  · exact row027
  · exact row028
  · exact row029
  · exact row030
  · exact row031
  · exact row032
  · exact row033
  · exact row034
  · exact row035
  · exact row036
  · exact row037
  · exact row038
  · exact row039
  · exact row040
  · exact row041
  · exact row042
  · exact row043
  · exact row044
  · exact row045
  · exact row046
  · exact row047
  · exact row048
  · exact row049
  · exact row050
  · exact row051

theorem weight_integral_prefix_certified {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (943:ℝ)/1000 ≤ ∫ z in (0:ℝ)..10, entropyWeightDensity b w z :=
  weight_integral_of_prefix_rows hb hw allPrefixRows

#print axioms weight_integral_prefix_certified
end
end MathProofs.SequentialRobustLearning.EntropyWeightW34
