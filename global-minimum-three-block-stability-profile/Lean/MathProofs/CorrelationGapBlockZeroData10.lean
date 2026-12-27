import MathProofs.CorrelationGapBlockGridData10
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case10
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
theorem strict_cert (n:ℕ):GridStrict (size n) (center n) (active n) 1 (coeff n):=by
  constructor
  · exact cert n
  · decide
  · unfold center active;omega
  · have P : 0 < (46696608 + 69043716*(n:ℝ) + 40808376*(n:ℝ)^2 + 12052677*(n:ℝ)^3 + 1778847*(n:ℝ)^4 + 104958*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (581865984 + 830964960*(n:ℝ) + 474643596*(n:ℝ)^2 + 135546201*(n:ℝ)^3 + 19352697*(n:ℝ)^4 + 1105146*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (34103976480 + 68469671844*(n:ℝ) + 58913448510*(n:ℝ)^2 + 28161762552*(n:ℝ)^3 + 8077186950*(n:ℝ)^4 + 1390008186*(n:ℝ)^5 + 132895350*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (22465623978 + 38632774971*(n:ℝ) + 27680269197*(n:ℝ)^2 + 10577221095*(n:ℝ)^3 + 2273439672*(n:ℝ)^4 + 260604540*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (5383874412 + 7627176522*(n:ℝ) + 4321462572*(n:ℝ)^2 + 1224066942*(n:ℝ)^3 + 173335050*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (4355865486 + 6185207847*(n:ℝ) + 3512770443*(n:ℝ)^2 + 997402938*(n:ℝ)^3 + 141584814*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (3356319582 + 4775807715*(n:ℝ) + 2718052155*(n:ℝ)^2 + 773403456*(n:ℝ)^3 + 110025090*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (442622880 + 633813012*(n:ℝ) + 363004110*(n:ℝ)^2 + 103942818*(n:ℝ)^3 + 14880222*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (1356779718 + 1945507515*(n:ℝ) + 1115800875*(n:ℝ)^2 + 319948734*(n:ℝ)^3 + 45868410*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2399502168 + 3446760660*(n:ℝ) + 1980283116*(n:ℝ)^2 + 568825908*(n:ℝ)^3 + 81689664*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(2385236700 + 3398976126*(n:ℝ) + 1937307708*(n:ℝ)^2 + 552068496*(n:ℝ)^3 + 78655878*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1414153818 + 2022144537*(n:ℝ) + 1156563261*(n:ℝ)^2 + 330733536*(n:ℝ)^3 + 47286666*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(628562592 + 900008676*(n:ℝ) + 515451972*(n:ℝ)^2 + 147598878*(n:ℝ)^3 + 21131544*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · norm_num
    · exfalso
      have P:0<(157028634 + 222127185*(n:ℝ) + 125659317*(n:ℝ)^2 + 35535780*(n:ℝ)^3 + 5023578*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(44322151104 + 76393344888*(n:ℝ) + 54860971872*(n:ℝ)^2 + 21011381496*(n:ℝ)^3 + 4526396070*(n:ℝ)^4 + 520036020*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(22779905274 + 39082779309*(n:ℝ) + 27937995183*(n:ℝ)^2 + 10651020534*(n:ℝ)^3 + 2284005444*(n:ℝ)^4 + 261209592*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (443070936 + 645312948*(n:ℝ) + 375818814*(n:ℝ)^2 + 109398576*(n:ℝ)^3 + 15917454*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 1 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case10
