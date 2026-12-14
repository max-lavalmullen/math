import MathProofs.SequentialOracleFourthMidpointW46
import MathProofs.SequentialOracleGridCertificateW39

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2070B2165W46
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
noncomputable section

def T (j : ℕ) : ℝ := ((#[0,90,132,162,192,222,234,282,324,354,378,402,432,433] : Array ℕ)[j]?.getD 0 : ℝ)*5/1000
def node (j : ℕ) : ℤ := (#[380,585,750,895,1045,1145,1310,1530,1700,1835,1955,2090,2165] : Array ℤ)[j]?.getD 0
def Q (j : ℕ) : ℝ := (node j : ℝ)/1000
def HH (j : ℕ) : DyadicBox :=
  (#[⟨133146736196039753062415316198414460745,133146736196069178970171049637003939339⟩,⟨102674811315827275452367920420275085717,102674811315849373955988152318707165629⟩,⟨80699199149448977425918978286017254480,80699199149466131076572397317813289539⟩,⟨64171651926908053519630813276157362477,64171651926921597926904914022392501338⟩,⟨49847827390207660890975079842225302839,49847827390218126311300857551239510427⟩,⟨41763340405548526128143746749394029928,41763340405557272951593728072228117282⟩,⟨30719262376558027771385767876979070984,30719262376564442105783953067259827989⟩,⟨19788069061532745262684823673128574908,19788069061536968354638865342451275516⟩,⟨13742490332575264476927950626417479142,13742490332578190805313779725471731764⟩,⟨10125107066293997467468649646941225791,10125107066296152190352902043878742717⟩,⟨7624028894606387177785730636583718420,7624028894608008707392188018755590247⟩,⟨5463656416245544185368526539418381661,5463656416246732947354924927263254939⟩,⟨4510900393323786440064616398312107059,4510900393324768480690947079661038695⟩] : Array DyadicBox)[j]?.getD (integer 0)
def Pbound : ℝ := (1140742147823725397493273213983723795298807974971710671:ℝ)/2126764793255865396646091296448551321600000000000000000
theorem monotone_data (j : ℕ) (hj : j < 13) : 0 ≤ T j ∧ T j ≤ T (j+1) := by
  interval_cases j <;> norm_num [T,Q,node,HH,lower,scale,abs_le]
theorem rounded_data (j : ℕ) (hj : j < 13) : 0 ≤ Q j ∧ |Q j| ≤ 11/4 ∧ (T j)^4+(T (j+1))^4 ≤ 2*(Q j)^4 := by
  interval_cases j <;> norm_num [T,Q,node,HH,lower,scale,abs_le]

theorem prefix_of_boxes (hD : ∀ j < 13, oracleShortBoxW39 (ratio (node j) 1000) = some (HH j)) :
    Pbound ≤ oracleSlopePrefix (2165/1000) := by
  have hT0 : T 0 = 0 := by norm_num [T]
  have hTend : T 13 ≤ (2165:ℝ)/1000 := by norm_num [T]
  have hB (j : ℕ) (hj : j < 13) : (HH j).lower-(48/10^9:ℝ) ≤ oracleH (Q j) :=
    exact_oracle_H_lower_w39 (holds_ratio (node j) 1000 (by decide))
      (rounded_data j hj).2.1 (hD j hj)
  have h := oraclePrefix_midpointsW46 hT0 hTend (fun j hj ↦ (rounded_data j hj).1)
    monotone_data (fun j hj ↦ (rounded_data j hj).2.2) hB
  convert h using 1
  norm_num [Pbound,T,Q,node,HH,lower,scale,Finset.sum_range_succ]
  <;> ring

#print axioms prefix_of_boxes
end
end MathProofs.SequentialRobustLearning.MidpointOracleA2070B2165W46
