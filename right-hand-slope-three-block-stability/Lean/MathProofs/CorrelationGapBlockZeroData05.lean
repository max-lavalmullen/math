import MathProofs.CorrelationGapBlockGridData05
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case05
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
theorem strict_cert (n:ℕ):GridStrict (size n) (center n) (active n) 2 (coeff n):=by
  constructor
  · exact cert n
  · decide
  · unfold center active;omega
  · have P : 0 < (699139858 + 823223015*(n:ℝ) + 387722199*(n:ℝ)^2 + 91302729*(n:ℝ)^3 + 10749963*(n:ℝ)^4 + 506268*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (949628676 + 1123317663*(n:ℝ) + 531512999*(n:ℝ)^2 + 125746985*(n:ℝ)^3 + 14874881*(n:ℝ)^4 + 703836*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (140949118440 + 231111008556*(n:ℝ) + 162394701248*(n:ℝ)^2 + 63389880470*(n:ℝ)^3 + 14845274906*(n:ℝ)^4 + 2085817986*(n:ℝ)^5 + 162802206*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (72358543487 + 102393381377*(n:ℝ) + 60370978277*(n:ℝ)^2 + 18983171291*(n:ℝ)^3 + 3357510184*(n:ℝ)^4 + 316701504*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (15398615138 + 17975663329*(n:ℝ) + 8392570917*(n:ℝ)^2 + 1958941068*(n:ℝ)^3 + 228593232*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (12719732878 + 14873529806*(n:ℝ) + 6956204998*(n:ℝ)^2 + 1626532670*(n:ℝ)^3 + 190145088*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (10102185020 + 11829317902*(n:ℝ) + 5540350406*(n:ℝ)^2 + 1297352392*(n:ℝ)^3 + 151887456*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (361720858 + 432992375*(n:ℝ) + 207287043*(n:ℝ)^2 + 49609042*(n:ℝ)^3 + 5935370*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2372210250 + 2812525428*(n:ℝ) + 1333809284*(n:ℝ)^2 + 316267798*(n:ℝ)^3 + 37495584*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (4744420500 + 5625050856*(n:ℝ) + 2667618568*(n:ℝ)^2 + 632535596*(n:ℝ)^3 + 74991168*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(7969026824 + 9333941611*(n:ℝ) + 4372805511*(n:ℝ)^2 + 1024237396*(n:ℝ)^3 + 119946218*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(4989758108 + 5856737332*(n:ℝ) + 2749663876*(n:ℝ)^2 + 645448076*(n:ℝ)^3 + 75753216*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2494879054 + 2928368666*(n:ℝ) + 1374831938*(n:ℝ)^2 + 322724038*(n:ℝ)^3 + 37876608*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(423055260 + 490913994*(n:ℝ) + 227798370*(n:ℝ)^2 + 52837162*(n:ℝ)^3 + 6125882*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(143108846648 + 202890238658*(n:ℝ) + 119847407836*(n:ℝ)^2 + 37755383680*(n:ℝ)^3 + 6690146694*(n:ℝ)^4 + 632229948*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(73182927754 + 103366651716*(n:ℝ) + 60830595876*(n:ℝ)^2 + 19091696148*(n:ℝ)^3 + 3370322606*(n:ℝ)^4 + 317306556*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (1164378872 + 1397705065*(n:ℝ) + 670925501*(n:ℝ)^2 + 160984432*(n:ℝ)^3 + 19308450*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 2 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case05
