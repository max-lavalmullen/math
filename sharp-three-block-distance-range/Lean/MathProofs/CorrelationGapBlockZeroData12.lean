import MathProofs.CorrelationGapBlockGridData12
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case12
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
theorem strict_cert (n:ℕ):GridStrict (size n) (center n) (active n) 0 (coeff n):=by
  constructor
  · exact cert n
  · decide
  · unfold center active;omega
  · have P : 0 < (21093750 + 30656250*(n:ℝ) + 17797500*(n:ℝ)^2 + 5159700*(n:ℝ)^3 + 747054*(n:ℝ)^4 + 43218*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (675781250 + 946718750*(n:ℝ) + 530512500*(n:ℝ)^2 + 148641500*(n:ℝ)^3 + 20823530*(n:ℝ)^4 + 1166886*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (45761718750 + 88148437500*(n:ℝ) + 72756093750*(n:ℝ)^2 + 33355612500*(n:ℝ)^3 + 9173498250*(n:ℝ)^4 + 1513440852*(n:ℝ)^5 + 138686562*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (26045312500 + 43697312500*(n:ℝ) + 30546465000*(n:ℝ)^2 + 11388281800*(n:ℝ)^3 + 2388197476*(n:ℝ)^4 + 267099588*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (3733260000 + 5188039350*(n:ℝ) + 2883638034*(n:ℝ)^2 + 801328038*(n:ℝ)^3 + 111329862*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (2626813750 + 3659398200*(n:ℝ) + 2039052648*(n:ℝ)^2 + 568061788*(n:ℝ)^3 + 79124514*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (1551203750 + 2165339100*(n:ℝ) + 1209010524*(n:ℝ)^2 + 337513736*(n:ℝ)^3 + 47109678*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (2535382500 + 3568822950*(n:ℝ) + 2009355138*(n:ℝ)^2 + 565651086*(n:ℝ)^3 + 79616082*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (4215358750 + 5936510900*(n:ℝ) + 3344077476*(n:ℝ)^2 + 941845744*(n:ℝ)^3 + 132629966*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (6023030000 + 8493376800*(n:ℝ) + 4790579352*(n:ℝ)^2 + 1350977432*(n:ℝ)^3 + 190484952*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(506430000 + 705862050*(n:ℝ) + 393511662*(n:ℝ)^2 + 109683882*(n:ℝ)^3 + 15285354*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(158531250 + 223760000*(n:ℝ) + 126322800*(n:ℝ)^2 + 35655228*(n:ℝ)^3 + 5031614*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(696875000 + 977375000*(n:ℝ) + 548310000*(n:ℝ)^2 + 153801200*(n:ℝ)^3 + 21570584*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1552281250 + 2178510000*(n:ℝ) + 1222942800*(n:ℝ)^2 + 343257628*(n:ℝ)^3 + 48172782*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(51404218750 + 86434950000*(n:ℝ) + 60556251000*(n:ℝ)^2 + 22626504460*(n:ℝ)^3 + 4755416778*(n:ℝ)^4 + 533026116*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(26393750000 + 44186000000*(n:ℝ) + 30820620000*(n:ℝ)^2 + 11465182400*(n:ℝ)^3 + 2398982768*(n:ℝ)^4 + 267704640*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (507507500 + 719032950*(n:ℝ) + 407443938*(n:ℝ)^2 + 115427774*(n:ℝ)^3 + 16348458*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 0 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case12
