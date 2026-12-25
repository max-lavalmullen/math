import MathProofs.CorrelationGapBlockGridData03
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case03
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
  · have P : 0 < (456903526 + 555727754*(n:ℝ) + 270354588*(n:ℝ)^2 + 65758196*(n:ℝ)^3 + 7996702*(n:ℝ)^4 + 388962*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (997266210 + 1204767822*(n:ℝ) + 582177204*(n:ℝ)^2 + 140661948*(n:ℝ)^3 + 16992906*(n:ℝ)^4 + 821142*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (126389700138 + 210503800344*(n:ℝ) + 150242434806*(n:ℝ)^2 + 59568080460*(n:ℝ)^3 + 14169231510*(n:ℝ)^4 + 2022042624*(n:ℝ)^5 + 160295562*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (62894255644 + 91101792596*(n:ℝ) + 54982205016*(n:ℝ)^2 + 17697285032*(n:ℝ)^3 + 3204086284*(n:ℝ)^4 + 309379140*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (7740634644 + 9297161562*(n:ℝ) + 4466303286*(n:ℝ)^2 + 1072704066*(n:ℝ)^3 + 128808750*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (5455689786 + 6566734596*(n:ℝ) + 3161446188*(n:ℝ)^2 + 760972128*(n:ℝ)^3 + 91579530*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (3226185330 + 3890002464*(n:ℝ) + 1876090008*(n:ℝ)^2 + 452387796*(n:ℝ)^3 + 54540822*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (5303749680 + 6441062226*(n:ℝ) + 3128828286*(n:ℝ)^2 + 759916290*(n:ℝ)^3 + 92280426*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (8821102666 + 10717205432*(n:ℝ) + 5208213504*(n:ℝ)^2 + 1265477948*(n:ℝ)^3 + 153737206*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (12615242208 + 15344077248*(n:ℝ) + 7465009080*(n:ℝ)^2 + 1815826488*(n:ℝ)^3 + 220837512*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(1052121276 + 1266965166*(n:ℝ) + 610234746*(n:ℝ)^2 + 146951070*(n:ℝ)^3 + 17692626*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(332226958 + 404423444*(n:ℝ) + 196911276*(n:ℝ)^2 + 47934488*(n:ℝ)^3 + 5834038*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(1454169736 + 1760495576*(n:ℝ) + 852531792*(n:ℝ)^2 + 206420144*(n:ℝ)^3 + 24989608*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(3240566430 + 3925414596*(n:ℝ) + 1901974860*(n:ℝ)^2 + 460774776*(n:ℝ)^3 + 55813254*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(124359364666 + 180478038212*(n:ℝ) + 109131072180*(n:ℝ)^2 + 35193350696*(n:ℝ)^3 + 6383880034*(n:ℝ)^4 + 617585220*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(63621340512 + 91982040384*(n:ℝ) + 55408470912*(n:ℝ)^2 + 17800495104*(n:ℝ)^3 + 3216581088*(n:ℝ)^4 + 309984192*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (1066502376 + 1302377298*(n:ℝ) + 636119598*(n:ℝ)^2 + 155338050*(n:ℝ)^3 + 18965058*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 0 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case03
