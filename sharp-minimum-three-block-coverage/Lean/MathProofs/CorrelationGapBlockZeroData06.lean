import MathProofs.CorrelationGapBlockGridData06
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case06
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
  · have P : 0 < (1506600000 + 1770660000*(n:ℝ) + 832356000*(n:ℝ)^2 + 195627600*(n:ℝ)^3 + 22987860*(n:ℝ)^4 + 1080450*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (191160000 + 222156000*(n:ℝ) + 103269600*(n:ℝ)^2 + 24002160*(n:ℝ)^3 + 2789276*(n:ℝ)^4 + 129654*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (157172400000 + 253789200000*(n:ℝ) + 175603140000*(n:ℝ)^2 + 67492656000*(n:ℝ)^3 + 15562096200*(n:ℝ)^4 + 2152610376*(n:ℝ)^5 + 165395286*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (75926160000 + 106585416000*(n:ℝ) + 62341185600*(n:ℝ)^2 + 19446137760*(n:ℝ)^3 + 3411902536*(n:ℝ)^4 + 319257540*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (9025570800 + 10513230840*(n:ℝ) + 4897876428*(n:ℝ)^2 + 1140774138*(n:ℝ)^3 + 132834786*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (6363597600 + 7427760480*(n:ℝ) + 3467658816*(n:ℝ)^2 + 809372536*(n:ℝ)^3 + 94448382*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (3764188800 + 4401084240*(n:ℝ) + 2058158808*(n:ℝ)^2 + 481215308*(n:ℝ)^3 + 56252490*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (6195495600 + 7294061880*(n:ℝ) + 3434817996*(n:ℝ)^2 + 808702986*(n:ℝ)^3 + 95197494*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (10304971200 + 12137171760*(n:ℝ) + 5717790792*(n:ℝ)^2 + 1346756852*(n:ℝ)^3 + 158598986*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (14740142400 + 17379623520*(n:ℝ) + 8196265584*(n:ℝ)^2 + 1932585704*(n:ℝ)^3 + 227828832*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(1227344400 + 1433202120*(n:ℝ) + 669376404*(n:ℝ)^2 + 156302454*(n:ℝ)^3 + 18247110*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(388260000 + 458136000*(n:ℝ) + 216219600*(n:ℝ)^2 + 51019360*(n:ℝ)^3 + 6018866*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(1697760000 + 1992816000*(n:ℝ) + 935625600*(n:ℝ)^2 + 219629760*(n:ℝ)^3 + 25777136*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(3783780000 + 4443768000*(n:ℝ) + 2087470800*(n:ℝ)^2 + 490278880*(n:ℝ)^3 + 57573138*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(150184476000 + 211218235200*(n:ℝ) + 123768042480*(n:ℝ)^2 + 38678215744*(n:ℝ)^3 + 6798749118*(n:ℝ)^4 + 637342020*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(76775040000 + 107581824000*(n:ℝ) + 62808998400*(n:ℝ)^2 + 19555952640*(n:ℝ)^3 + 3424791104*(n:ℝ)^4 + 319862592*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (1246935600 + 1475885880*(n:ℝ) + 698688396*(n:ℝ)^2 + 165366026*(n:ℝ)^3 + 19567758*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 0 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case06
