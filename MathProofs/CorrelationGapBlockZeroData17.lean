import MathProofs.CorrelationGapBlockGridData17
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case17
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
  · have P : 0 < (681839376 + 895401276*(n:ℝ) + 470334196*(n:ℝ)^2 + 123526165*(n:ℝ)^3 + 16220911*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (277212048 + 366467068*(n:ℝ) + 193780416*(n:ℝ)^2 + 51232629*(n:ℝ)^3 + 6772437*(n:ℝ)^4 + 358092*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (66623938560 + 121599825792*(n:ℝ) + 95106519864*(n:ℝ)^2 + 41320574862*(n:ℝ)^3 + 10770222246*(n:ℝ)^4 + 1684166358*(n:ℝ)^5 + 146292930*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (37859793216 + 59684027312*(n:ℝ) + 39201910722*(n:ℝ)^2 + 13732055603*(n:ℝ)^3 + 2705620456*(n:ℝ)^4 + 284300352*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (9013686996 + 11712763439*(n:ℝ) + 6087016233*(n:ℝ)^2 + 1581418860*(n:ℝ)^3 + 205393104*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (7438629456 + 9684010300*(n:ℝ) + 5042260376*(n:ℝ)^2 + 1312540670*(n:ℝ)^3 + 170811648*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (5903268120 + 7697053106*(n:ℝ) + 4014006238*(n:ℝ)^2 + 1046557960*(n:ℝ)^3 + 136420704*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (208762548 + 278952535*(n:ℝ) + 149066325*(n:ℝ)^2 + 39820998*(n:ℝ)^3 + 5317774*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (1376576520 + 1819773414*(n:ℝ) + 962247262*(n:ℝ)^2 + 254400790*(n:ℝ)^3 + 33628896*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2753153040 + 3639546828*(n:ℝ) + 1924494524*(n:ℝ)^2 + 508801580*(n:ℝ)^3 + 67257792*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(4656061740 + 6072640337*(n:ℝ) + 3167821863*(n:ℝ)^2 + 826187208*(n:ℝ)^3 + 107728558*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2911937856 + 3806730608*(n:ℝ) + 1990501400*(n:ℝ)^2 + 520383500*(n:ℝ)^3 + 68019840*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1455968928 + 1903365304*(n:ℝ) + 995250700*(n:ℝ)^2 + 260191750*(n:ℝ)^3 + 34009920*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(248458752 + 320748480*(n:ℝ) + 165568044*(n:ℝ)^2 + 42716478*(n:ℝ)^3 + 5508286*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(74783501592 + 118137943562*(n:ℝ) + 77757268044*(n:ℝ)^2 + 27294206492*(n:ℝ)^3 + 5388918178*(n:ℝ)^4 + 567427644*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(38339318928 + 60314961484*(n:ℝ) + 39533968028*(n:ℝ)^2 + 13819435000*(n:ℝ)^3 + 2717117130*(n:ℝ)^4 + 284905404*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (670896468 + 899323919*(n:ℝ) + 482044849*(n:ℝ)^2 + 129146836*(n:ℝ)^3 + 17294550*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 2 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case17
