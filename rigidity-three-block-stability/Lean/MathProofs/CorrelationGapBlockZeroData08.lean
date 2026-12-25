import MathProofs.CorrelationGapBlockGridData08
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case08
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
  · have P : 0 < (1914844184 + 2189577188*(n:ℝ) + 1001479146*(n:ℝ)^2 + 229028037*(n:ℝ)^3 + 26187903*(n:ℝ)^4 + 1197756*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (3118968 + 7363588*(n:ℝ) + 5105790*(n:ℝ)^2 + 1565277*(n:ℝ)^3 + 224469*(n:ℝ)^4 + 12348*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (174578312384 + 277711565408*(n:ℝ) + 189299736612*(n:ℝ)^2 + 71674146222*(n:ℝ)^3 + 16280025678*(n:ℝ)^4 + 2218336722*(n:ℝ)^5 + 167901930*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (86995461744 + 119384819768*(n:ℝ) + 68261197152*(n:ℝ)^2 + 20815217451*(n:ℝ)^3 + 3570212520*(n:ℝ)^4 + 326579904*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (17880661926 + 20259122931*(n:ℝ) + 9180311697*(n:ℝ)^2 + 2079712908*(n:ℝ)^3 + 235536336*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (14774011576 + 16766577660*(n:ℝ) + 7610367780*(n:ℝ)^2 + 1726998462*(n:ℝ)^3 + 195931008*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (11736383060 + 13337318634*(n:ℝ) + 6062183118*(n:ℝ)^2 + 1377608904*(n:ℝ)^3 + 156516192*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (421789014 + 489586635*(n:ℝ) + 227281353*(n:ℝ)^2 + 52748346*(n:ℝ)^3 + 6120198*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (2761541180 + 3176114046*(n:ℝ) + 1461147642*(n:ℝ)^2 + 336090006*(n:ℝ)^3 + 38652768*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (5523082360 + 6352228092*(n:ℝ) + 2922295284*(n:ℝ)^2 + 672180012*(n:ℝ)^3 + 77305536*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(9258587226 + 10524218733*(n:ℝ) + 4784798319*(n:ℝ)^2 + 1087617468*(n:ℝ)^3 + 123602598*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(5799169696 + 6605373072*(n:ℝ) + 3009332304*(n:ℝ)^2 + 685479564*(n:ℝ)^3 + 78067584*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2899584848 + 3302686536*(n:ℝ) + 1504666152*(n:ℝ)^2 + 342739782*(n:ℝ)^3 + 39033792*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(490810848 + 552872880*(n:ℝ) + 249040608*(n:ℝ)^2 + 56073234*(n:ℝ)^3 + 6310710*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(172120343780 + 236629400326*(n:ℝ) + 135542938608*(n:ℝ)^2 + 41406328824*(n:ℝ)^3 + 7114787946*(n:ℝ)^4 + 651986748*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(87954443320 + 120483290156*(n:ℝ) + 68764489620*(n:ℝ)^2 + 20930514108*(n:ℝ)^3 + 3583418706*(n:ℝ)^4 + 327184956*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (1358130470 + 1580781651*(n:ℝ) + 735785073*(n:ℝ)^2 + 171195192*(n:ℝ)^3 + 19911150*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 2 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case08
