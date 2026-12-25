import MathProofs.CorrelationGapBlockGridData01
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case01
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
  · have P : 0 < (478455264 + 593787264*(n:ℝ) + 294764694*(n:ℝ)^2 + 73161921*(n:ℝ)^3 + 9079455*(n:ℝ)^4 + 450702*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (852283152 + 1046136252*(n:ℝ) + 513599394*(n:ℝ)^2 + 126067277*(n:ℝ)^3 + 15471113*(n:ℝ)^4 + 759402*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (98056133280 + 169255911888*(n:ℝ) + 125219315466*(n:ℝ)^2 + 51470949432*(n:ℝ)^3 + 12695238402*(n:ℝ)^4 + 1878919014*(n:ℝ)^5 + 154504350*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (55382181084 + 81937945683*(n:ℝ) + 50510594115*(n:ℝ)^2 + 16606275679*(n:ℝ)^3 + 3070988368*(n:ℝ)^4 + 302884092*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (11313043992 + 13813951254*(n:ℝ) + 6746383788*(n:ℝ)^2 + 1647207786*(n:ℝ)^3 + 201071010*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (9167860620 + 11217168447*(n:ℝ) + 5489426799*(n:ℝ)^2 + 1343102334*(n:ℝ)^3 + 164296902*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (7074429372 + 8671378971*(n:ℝ) + 4251311163*(n:ℝ)^2 + 1042090812*(n:ℝ)^3 + 127713306*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (937030752 + 1154825616*(n:ℝ) + 569261910*(n:ℝ)^2 + 140297766*(n:ℝ)^3 + 17287494*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2875205628 + 3547635099*(n:ℝ) + 1750853487*(n:ℝ)^2 + 432027498*(n:ℝ)^3 + 53299554*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (5091222672 + 6291390900*(n:ℝ) + 3109638132*(n:ℝ)^2 + 768460532*(n:ℝ)^3 + 94947104*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(5032750248 + 6176582826*(n:ℝ) + 3032036880*(n:ℝ)^2 + 744173220*(n:ℝ)^3 + 91320222*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2991071124 + 3681786681*(n:ℝ) + 1812762597*(n:ℝ)^2 + 446255628*(n:ℝ)^3 + 54927138*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1330738416 + 1639923516*(n:ℝ) + 808364088*(n:ℝ)^2 + 199229198*(n:ℝ)^3 + 24550568*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · norm_num
    · exfalso
      have P:0<(329594292 + 401939649*(n:ℝ) + 196034421*(n:ℝ)^2 + 47797232*(n:ℝ)^3 + 5826002*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(109474823808 + 162286604928*(n:ℝ) + 100237722984*(n:ℝ)^2 + 33019444836*(n:ℝ)^3 + 6118179102*(n:ℝ)^4 + 604595124*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(56047550292 + 82757907441*(n:ℝ) + 50914776159*(n:ℝ)^2 + 16705890278*(n:ℝ)^3 + 3083263652*(n:ℝ)^4 + 303489144*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (949392000 + 1186990536*(n:ℝ) + 593488314*(n:ℝ)^2 + 148338036*(n:ℝ)^3 + 18534054*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 1 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case01
