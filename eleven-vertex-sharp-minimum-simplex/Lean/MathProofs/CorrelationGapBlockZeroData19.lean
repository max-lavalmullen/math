import MathProofs.CorrelationGapBlockGridData19
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case19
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
  · have P : 0 < (866622240 + 1113101367*(n:ℝ) + 571868007*(n:ℝ)^2 + 146900439*(n:ℝ)^3 + 18867597*(n:ℝ)^4 + 969318*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (232396560 + 294070663*(n:ℝ) + 148816125*(n:ℝ)^2 + 37647183*(n:ℝ)^3 + 4760987*(n:ℝ)^4 + 240786*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (75323999520 + 135015540216*(n:ℝ) + 103726177836*(n:ℝ)^2 + 44274234312*(n:ℝ)^3 + 11339531490*(n:ℝ)^4 + 1742689704*(n:ℝ)^5 + 148799574*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (44124174600 + 67800742460*(n:ℝ) + 43408728939*(n:ℝ)^2 + 14822261307*(n:ℝ)^3 + 2846888632*(n:ℝ)^4 + 291622716*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (9358818480 + 11869694874*(n:ℝ) + 6021002256*(n:ℝ)^2 + 1526926212*(n:ℝ)^3 + 193591650*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (7581425280 + 9635488779*(n:ℝ) + 4898049453*(n:ℝ)^2 + 1244826492*(n:ℝ)^3 + 158172294*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (5848336560 + 7446665853*(n:ℝ) + 3792529197*(n:ℝ)^2 + 965702766*(n:ℝ)^3 + 122943450*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (773886960 + 990943668*(n:ℝ) + 507523998*(n:ℝ)^2 + 129960180*(n:ℝ)^3 + 16638342*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2374062240 + 3043617087*(n:ℝ) + 1560746613*(n:ℝ)^2 + 400155924*(n:ℝ)^3 + 51295650*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (4202663520 + 5396349616*(n:ℝ) + 2771522196*(n:ℝ)^2 + 711687732*(n:ℝ)^3 + 91372064*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(4159552320 + 5303226096*(n:ℝ) + 2704441488*(n:ℝ)^2 + 689555034*(n:ℝ)^3 + 87905118*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2470768080 + 3159786339*(n:ℝ) + 1616353779*(n:ℝ)^2 + 413407302*(n:ℝ)^3 + 52866786*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1099018800 + 1407172030*(n:ℝ) + 720684132*(n:ℝ)^2 + 184547622*(n:ℝ)^3 + 23628584*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · norm_num
    · exfalso
      have P:0<(272730480 + 345442279*(n:ℝ) + 174985515*(n:ℝ)^2 + 44312058*(n:ℝ)^3 + 5609618*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(87183352080 + 134237762214*(n:ℝ) + 86118973074*(n:ℝ)^2 + 29465646966*(n:ℝ)^3 + 5670873390*(n:ℝ)^4 + 582072372*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(44673684000 + 68504328475*(n:ℝ) + 43769071005*(n:ℝ)^2 + 14914535118*(n:ℝ)^3 + 2858702924*(n:ℝ)^4 + 292227768*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (781983840 + 1016346582*(n:ℝ) + 528266070*(n:ℝ)^2 + 137259570*(n:ℝ)^3 + 17828454*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 1 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case19
