import MathProofs.CorrelationGapBlockGridData02
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case02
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
  · have P : 0 < (1172829824 + 1433849384*(n:ℝ) + 701175102*(n:ℝ)^2 + 171440787*(n:ℝ)^3 + 20958819*(n:ℝ)^4 + 1024884*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (199800992 + 247222296*(n:ℝ) + 122344952*(n:ℝ)^2 + 30269379*(n:ℝ)^3 + 3744041*(n:ℝ)^4 + 185220*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (109662616544 + 186410539464*(n:ℝ) + 135783742148*(n:ℝ)^2 + 54940754316*(n:ℝ)^3 + 13336275218*(n:ℝ)^4 + 1942081092*(n:ℝ)^5 + 157097430*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (58223243872 + 85431677628*(n:ℝ) + 52229086085*(n:ℝ)^2 + 17028909919*(n:ℝ)^3 + 3122956984*(n:ℝ)^4 + 305440128*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (12845031148 + 15549360415*(n:ℝ) + 7528083657*(n:ℝ)^2 + 1822049628*(n:ℝ)^3 + 220464720*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (10607306992 + 12862832724*(n:ℝ) + 6238496830*(n:ℝ)^2 + 1512672686*(n:ℝ)^3 + 183371328*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (8422429544 + 10228105554*(n:ℝ) + 4967949758*(n:ℝ)^2 + 1206405928*(n:ℝ)^3 + 146468448*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (300429900 + 373226703*(n:ℝ) + 185433999*(n:ℝ)^2 + 46057928*(n:ℝ)^3 + 5718986*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (1973490616 + 2427525086*(n:ℝ) + 1194388052*(n:ℝ)^2 + 293826022*(n:ℝ)^3 + 36140832*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (3946981232 + 4855050172*(n:ℝ) + 2388776104*(n:ℝ)^2 + 587652044*(n:ℝ)^3 + 72281664*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(6643675412 + 8070206129*(n:ℝ) + 3920916195*(n:ℝ)^2 + 952417466*(n:ℝ)^3 + 115665578*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(4158368064 + 5062252256*(n:ℝ) + 2464935124*(n:ℝ)^2 + 600092780*(n:ℝ)^3 + 73043712*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2079184032 + 2531126128*(n:ℝ) + 1232467562*(n:ℝ)^2 + 300046390*(n:ℝ)^3 + 36521856*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(353276608 + 425027224*(n:ℝ) + 204473754*(n:ℝ)^2 + 49168112*(n:ℝ)^3 + 5909498*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(115107286104 + 169225170030*(n:ℝ) + 103656652894*(n:ℝ)^2 + 33861750874*(n:ℝ)^3 + 6221934054*(n:ℝ)^4 + 609707196*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(58909559280 + 86272213468*(n:ℝ) + 52640846112*(n:ℝ)^2 + 17129765002*(n:ℝ)^3 + 3135308414*(n:ℝ)^4 + 306045180*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (966507500 + 1204243935*(n:ℝ) + 600006545*(n:ℝ)^2 + 149431870*(n:ℝ)^3 + 18602850*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 2 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case02
