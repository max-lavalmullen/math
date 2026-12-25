import MathProofs.CorrelationGapBlockGridData18
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case18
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
  · have P : 0 < (175375530 + 229700610*(n:ℝ) + 120328740*(n:ℝ)^2 + 31513860*(n:ℝ)^3 + 4126290*(n:ℝ)^4 + 216090*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (844991190 + 1096303734*(n:ℝ) + 568943676*(n:ℝ)^2 + 147630924*(n:ℝ)^3 + 19153806*(n:ℝ)^4 + 994014*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (77484097800 + 138409556922*(n:ℝ) + 105947014878*(n:ℝ)^2 + 45048875760*(n:ℝ)^3 + 11491445700*(n:ℝ)^4 + 1758571290*(n:ℝ)^5 + 149491062*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (41133533400 + 63950775588*(n:ℝ) + 41426258976*(n:ℝ)^2 + 14311846584*(n:ℝ)^3 + 2781182376*(n:ℝ)^4 + 288239364*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (5447532690 + 7019251344*(n:ℝ) + 3617470188*(n:ℝ)^2 + 932077692*(n:ℝ)^3 + 120069306*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (3836479140 + 4954669398*(n:ℝ) + 2559374046*(n:ℝ)^2 + 660997974*(n:ℝ)^3 + 85352022*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (2267219160 + 2933527590*(n:ℝ) + 1518209262*(n:ℝ)^2 + 392851158*(n:ℝ)^3 + 50825250*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (3717265770 + 4846958676*(n:ℝ) + 2527930368*(n:ℝ)^2 + 659205792*(n:ℝ)^3 + 85948254*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (6181511760 + 8063784414*(n:ℝ) + 4207573494*(n:ℝ)^2 + 1097698686*(n:ℝ)^3 + 143183586*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (8836617240 + 11541298608*(n:ℝ) + 6029300088*(n:ℝ)^2 + 1574826792*(n:ℝ)^3 + 205661232*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(739752750 + 955825920*(n:ℝ) + 493975836*(n:ℝ)^2 + 127637244*(n:ℝ)^3 + 16488990*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(232653060 + 304128594*(n:ℝ) + 159014826*(n:ℝ)^2 + 41568114*(n:ℝ)^3 + 5432826*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(1020366720 + 1326004344*(n:ℝ) + 689272416*(n:ℝ)^2 + 179144784*(n:ℝ)^3 + 23280096*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(2273386500 + 2956137282*(n:ℝ) + 1537559658*(n:ℝ)^2 + 399857682*(n:ℝ)^3 + 51993018*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(81263233800 + 126600806682*(n:ℝ) + 82178349930*(n:ℝ)^2 + 28448990346*(n:ℝ)^3 + 5539729398*(n:ℝ)^4 + 575305668*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(41643716760 + 64613777760*(n:ℝ) + 41770895184*(n:ℝ)^2 + 14401418976*(n:ℝ)^3 + 2792822424*(n:ℝ)^4 + 288844416*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (745920090 + 978435612*(n:ℝ) + 513326232*(n:ℝ)^2 + 134643768*(n:ℝ)^3 + 17656758*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 0 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case18
