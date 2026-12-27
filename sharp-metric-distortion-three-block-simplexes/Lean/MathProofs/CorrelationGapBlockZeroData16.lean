import MathProofs.CorrelationGapBlockGridData16
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case16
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
  · have P : 0 < (200906888 + 269251444*(n:ℝ) + 144332106*(n:ℝ)^2 + 38682959*(n:ℝ)^3 + 5183563*(n:ℝ)^4 + 277830*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (726624912 + 959375052*(n:ℝ) + 506636100*(n:ℝ)^2 + 133765191*(n:ℝ)^3 + 17657493*(n:ℝ)^4 + 932274*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (59007123032 + 109524709288*(n:ℝ) + 87130001310*(n:ℝ)^2 + 38510291372*(n:ℝ)^3 + 10213259728*(n:ℝ)^4 + 1625293152*(n:ℝ)^5 + 143699850*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (35876216538 + 57063015775*(n:ℝ) + 37816636824*(n:ℝ)^2 + 13365989763*(n:ℝ)^3 + 2657254516*(n:ℝ)^4 + 281744316*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (7912667436 + 10378324890*(n:ℝ) + 5444262576*(n:ℝ)^2 + 1427801340*(n:ℝ)^3 + 187203030*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (6407413906 + 8422212837*(n:ℝ) + 4427847045*(n:ℝ)^2 + 1163835988*(n:ℝ)^3 + 152940858*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (4940971322 + 6507196029*(n:ℝ) + 3427748379*(n:ℝ)^2 + 902749862*(n:ℝ)^3 + 118869198*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (653122392 + 865204488*(n:ℝ) + 458428230*(n:ℝ)^2 + 121440060*(n:ℝ)^3 + 16083858*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2003132138 + 2656935561*(n:ℝ) + 1409576301*(n:ℝ)^2 + 373888508*(n:ℝ)^3 + 49583982*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (3544975384 + 4709671300*(n:ℝ) + 2502655872*(n:ℝ)^2 + 664897492*(n:ℝ)^3 + 88318384*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(3513339684 + 4633274466*(n:ℝ) + 2443966578*(n:ℝ)^2 + 644542962*(n:ℝ)^3 + 84988050*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2085708046 + 2759352903*(n:ℝ) + 1460184777*(n:ℝ)^2 + 386336062*(n:ℝ)^3 + 51106902*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(927531800 + 1228626496*(n:ℝ) + 650968206*(n:ℝ)^2 + 172448150*(n:ℝ)^3 + 22841056*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · norm_num
    · exfalso
      have P:0<(230644446 + 302099911*(n:ℝ) + 158248365*(n:ℝ)^2 + 41439762*(n:ℝ)^3 + 5424790*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(70853629184 + 112935356728*(n:ℝ) + 75002362944*(n:ℝ)^2 + 26564832350*(n:ℝ)^3 + 5292368578*(n:ℝ)^4 + 562315572*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(36339982438 + 57677329023*(n:ℝ) + 38142120927*(n:ℝ)^2 + 13452213838*(n:ℝ)^3 + 2668675044*(n:ℝ)^4 + 282349368*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (658076408 + 885431340*(n:ℝ) + 476402976*(n:ℝ)^2 + 128129162*(n:ℝ)^3 + 17225754*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 1 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case16
