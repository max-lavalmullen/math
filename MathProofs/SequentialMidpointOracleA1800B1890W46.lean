import MathProofs.SequentialOracleFourthMidpointW46
import MathProofs.SequentialOracleGridCertificateW39

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA1800B1890W46
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
noncomputable section

def T (j : ℕ) : ℝ := ((#[0,214,301,378] : Array ℕ)[j]?.getD 0 : ℝ)*5/1000
def node (j : ℕ) : ℤ := (#[900,1340,1730] : Array ℤ)[j]?.getD 0
def Q (j : ℕ) : ℝ := (node j : ℝ)/1000
def HH (j : ℕ) : DyadicBox :=
  (#[⟨63649526794760199367859577146110095813,63649526794773629177563623286384380729⟩,⟨28990974808454364356644196852452289068,28990974808460414577237625663007558866⟩,⟨12856454012712781709715281474514356907,12856454012715516526051291904933981861⟩] : Array DyadicBox)[j]?.getD (integer 0)
def Pbound : ℝ := (913289623595287482307439014775538732079722183014475381:ℝ)/2126764793255865396646091296448551321600000000000000000
theorem monotone_data (j : ℕ) (hj : j < 3) : 0 ≤ T j ∧ T j ≤ T (j+1) := by
  interval_cases j <;> norm_num [T,Q,node,HH,lower,scale,abs_le]
theorem rounded_data (j : ℕ) (hj : j < 3) : 0 ≤ Q j ∧ |Q j| ≤ 11/4 ∧ (T j)^4+(T (j+1))^4 ≤ 2*(Q j)^4 := by
  interval_cases j <;> norm_num [T,Q,node,HH,lower,scale,abs_le]

theorem prefix_of_boxes (hD : ∀ j < 3, oracleShortBoxW39 (ratio (node j) 1000) = some (HH j)) :
    Pbound ≤ oracleSlopePrefix (1890/1000) := by
  have hT0 : T 0 = 0 := by norm_num [T]
  have hTend : T 3 ≤ (1890:ℝ)/1000 := by norm_num [T]
  have hB (j : ℕ) (hj : j < 3) : (HH j).lower-(48/10^9:ℝ) ≤ oracleH (Q j) :=
    exact_oracle_H_lower_w39 (holds_ratio (node j) 1000 (by decide))
      (rounded_data j hj).2.1 (hD j hj)
  have h := oraclePrefix_midpointsW46 hT0 hTend (fun j hj ↦ (rounded_data j hj).1)
    monotone_data (fun j hj ↦ (rounded_data j hj).2.2) hB
  convert h using 1
  norm_num [Pbound,T,Q,node,HH,lower,scale,Finset.sum_range_succ]
  <;> ring

#print axioms prefix_of_boxes
end
end MathProofs.SequentialRobustLearning.MidpointOracleA1800B1890W46
