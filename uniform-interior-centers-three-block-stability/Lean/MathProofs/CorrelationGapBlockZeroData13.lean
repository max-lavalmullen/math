import MathProofs.CorrelationGapBlockGridData13
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case13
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
  · have P : 0 < (486004500 + 673785285*(n:ℝ) + 373644627*(n:ℝ)^2 + 103600525*(n:ℝ)^3 + 14362537*(n:ℝ)^4 + 796446*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (268935750 + 368234985*(n:ℝ) + 201654783*(n:ℝ)^2 + 55208769*(n:ℝ)^3 + 7556535*(n:ℝ)^4 + 413658*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (44480007000 + 85949124810*(n:ℝ) + 71185244748*(n:ℝ)^2 + 32757794608*(n:ℝ)^3 + 9045637258*(n:ℝ)^4 + 1498868154*(n:ℝ)^5 + 137995074*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (28090760985 + 46538344458*(n:ℝ) + 32124878412*(n:ℝ)^2 + 11826744335*(n:ℝ)^3 + 2449096636*(n:ℝ)^4 + 270482940*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (6452675550 + 8815953720*(n:ℝ) + 4817283678*(n:ℝ)^2 + 1315975542*(n:ℝ)^3 + 179723670*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (5222965590 + 7151830227*(n:ℝ) + 3916864761*(n:ℝ)^2 + 1072484434*(n:ℝ)^3 + 146816250*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (4026090960 + 5523957873*(n:ℝ) + 3031453623*(n:ℝ)^2 + 831754616*(n:ℝ)^3 + 114099342*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (531560250 + 733773570*(n:ℝ) + 405136476*(n:ℝ)^2 + 111835626*(n:ℝ)^3 + 15434706*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (1629928890 + 2252892507*(n:ℝ) + 1245524277*(n:ℝ)^2 + 344281574*(n:ℝ)^3 + 47580078*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2883594060 + 3992435208*(n:ℝ) + 2210952384*(n:ℝ)^2 + 612165204*(n:ℝ)^3 + 84743344*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(2862051660 + 3932336658*(n:ℝ) + 2161050264*(n:ℝ)^2 + 593786088*(n:ℝ)^3 + 81572946*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1698012360 + 2340715443*(n:ℝ) + 1290646905*(n:ℝ)^2 + 355817560*(n:ℝ)^3 + 49046550*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(754940250 + 1042020270*(n:ℝ) + 575299410*(n:ℝ)^2 + 158809294*(n:ℝ)^3 + 21919072*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · norm_num
    · exfalso
      have P:0<(188131860 + 256674903*(n:ℝ) + 140048085*(n:ℝ)^2 + 38198972*(n:ℝ)^3 + 5208406*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(55449992250 + 92066881380*(n:ℝ) + 63692191644*(n:ℝ)^2 + 23499562240*(n:ℝ)^3 + 4876946578*(n:ℝ)^4 + 539792820*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(28468231110 + 47059354593*(n:ℝ) + 32412528117*(n:ℝ)^2 + 11906148982*(n:ℝ)^3 + 2460056172*(n:ℝ)^4 + 271087992*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (533973060 + 749094228*(n:ℝ) + 420243546*(n:ℝ)^2 + 117849032*(n:ℝ)^3 + 16520154*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 1 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case13
