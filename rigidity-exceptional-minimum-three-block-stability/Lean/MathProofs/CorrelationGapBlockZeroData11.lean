import MathProofs.CorrelationGapBlockGridData11
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case11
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
  · have P : 0 < (370212368 + 524978456*(n:ℝ) + 297770868*(n:ℝ)^2 + 84446859*(n:ℝ)^3 + 11974179*(n:ℝ)^4 + 679140*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (281553360 + 401449048*(n:ℝ) + 228960750*(n:ℝ)^2 + 65292339*(n:ℝ)^3 + 9309657*(n:ℝ)^4 + 530964*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (38944202000 + 76744732760*(n:ℝ) + 64808566536*(n:ℝ)^2 + 30401723604*(n:ℝ)^3 + 8555971242*(n:ℝ)^4 + 1444592520*(n:ℝ)^5 + 135488430*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (23812481064 + 40555753748*(n:ℝ) + 28778441559*(n:ℝ)^2 + 10890780327*(n:ℝ)^3 + 2318202936*(n:ℝ)^4 + 263160576*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (6156441942 + 8634105219*(n:ℝ) + 4842673713*(n:ℝ)^2 + 1357820604*(n:ℝ)^3 + 190321488*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (5076894568 + 7134275508*(n:ℝ) + 4009628658*(n:ℝ)^2 + 1126602414*(n:ℝ)^3 + 158251968*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (4026514676 + 5667616074*(n:ℝ) + 3190728750*(n:ℝ)^2 + 898065000*(n:ℝ)^3 + 126372960*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (140972118 + 203775411*(n:ℝ) + 117793851*(n:ℝ)^2 + 34037556*(n:ℝ)^3 + 4916562*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (933709964 + 1333978326*(n:ℝ) + 762319320*(n:ℝ)^2 + 217814310*(n:ℝ)^3 + 31116960*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (1867419928 + 2667956652*(n:ℝ) + 1524638640*(n:ℝ)^2 + 435628620*(n:ℝ)^3 + 62233920*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(3175441866 + 4471072605*(n:ℝ) + 2517912987*(n:ℝ)^2 + 708926694*(n:ℝ)^3 + 99791538*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1984089856 + 2800637760*(n:ℝ) + 1581219228*(n:ℝ)^2 + 446351724*(n:ℝ)^3 + 62995968*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(992044928 + 1400318880*(n:ℝ) + 790609614*(n:ℝ)^2 + 223175862*(n:ℝ)^3 + 31497984*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(170139600 + 236945688*(n:ℝ) + 131938998*(n:ℝ)^2 + 36718332*(n:ℝ)^3 + 5107074*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(46988493356 + 80208022090*(n:ℝ) + 57043912506*(n:ℝ)^2 + 21635947326*(n:ℝ)^3 + 4615740318*(n:ℝ)^4 + 525148092*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(24138363928 + 41018967500*(n:ℝ) + 29041807368*(n:ℝ)^2 + 10965649926*(n:ℝ)^3 + 2328844854*(n:ℝ)^4 + 263765628*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (452458646 + 656311539*(n:ℝ) + 380647473*(n:ℝ)^2 + 110340090*(n:ℝ)^3 + 15986250*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 2 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case11
