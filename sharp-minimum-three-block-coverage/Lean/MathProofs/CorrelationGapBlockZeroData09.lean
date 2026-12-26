import MathProofs.CorrelationGapBlockGridData09
import MathProofs.CorrelationGapBlockZeroCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case09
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
  · have P : 0 < (254803968 + 374906880*(n:ℝ) + 220631040*(n:ℝ)^2 + 64915200*(n:ℝ)^3 + 9549120*(n:ℝ)^4 + 561834*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (305233920 + 445685760*(n:ℝ) + 260305920*(n:ℝ)^2 + 76016640*(n:ℝ)^3 + 11099480*(n:ℝ)^4 + 648270*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 < (34159656960 + 68592033792*(n:ℝ) + 59020793856*(n:ℝ)^2 + 28210533120*(n:ℝ)^3 + 8089386480*(n:ℝ)^4 + 1391609310*(n:ℝ)^5 + 132981786*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (20106952704 + 35222888448*(n:ℝ) + 25708423680*(n:ℝ)^2 + 10007088000*(n:ℝ)^3 + 2191016380*(n:ℝ)^4 + 255838212*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_pos.mp
      have P : 0 < (3005703936 + 4362455232*(n:ℝ) + 2532312828*(n:ℝ)^2 + 734877864*(n:ℝ)^3 + 106616454*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (2113800192 + 3075767424*(n:ℝ) + 1790041536*(n:ℝ)^2 + 520838458*(n:ℝ)^3 + 75765858*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · apply neg_pos.mp
      have P : 0 < (1247712768 + 1819348992*(n:ℝ) + 1061078328*(n:ℝ)^2 + 309399314*(n:ℝ)^3 + 45105774*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 < (2035922688 + 2994439104*(n:ℝ) + 1761617916*(n:ℝ)^2 + 518155428*(n:ℝ)^3 + 76200978*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (3384599040 + 4980642048*(n:ℝ) + 2931593832*(n:ℝ)^2 + 862725626*(n:ℝ)^3 + 126938126*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
    · have P : 0 < (4834667520 + 7124219136*(n:ℝ) + 4198966704*(n:ℝ)^2 + 1237348952*(n:ℝ)^3 + 182299992*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
  · intro v Z;fin_cases v
    · exfalso
      have P:0<(407441664 + 593199936*(n:ℝ) + 345423204*(n:ℝ)^2 + 100560432*(n:ℝ)^3 + 14636202*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 0 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(127208448 + 187643520*(n:ℝ) + 110705040*(n:ℝ)^2 + 32653390*(n:ℝ)^3 + 4815230*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 ((center n:ℝ)-1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · norm_num
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(560037888 + 820592640*(n:ℝ) + 480936960*(n:ℝ)^2 + 140931840*(n:ℝ)^3 + 20648600*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(1247284224 + 1828828800*(n:ℝ) + 1072578960*(n:ℝ)^2 + 314517070*(n:ℝ)^3 + 46112430*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (center n):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · intro v Z;fin_cases v
    · norm_num
    · exfalso
      have P:0<(39661968384 + 69639654528*(n:ℝ) + 50945930064*(n:ℝ)^2 + 19876635478*(n:ℝ)^3 + 4361948346*(n:ℝ)^4 + 510503364*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 1 (balEnd (size n) 1):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
    · exfalso
      have P:0<(20386971648 + 35633184768*(n:ℝ) + 25948892160*(n:ℝ)^2 + 10077553920*(n:ℝ)^3 + 2201340680*(n:ℝ)^4 + 256443264*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ):=by positivity
      have V:0<balPoly (coeff n) 2 (balEnd (size n) 2):=by
        convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balA,balB,balC,balPoly,balEnd,choose2,cubic] <;> push_cast <;> ring
      exact (ne_of_gt V) Z
  · have P : 0 < (407013120 + 602679744*(n:ℝ) + 356923836*(n:ℝ)^2 + 105678188*(n:ℝ)^3 + 15642858*(n:ℝ)^4 + 926100*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,center] <;> push_cast <;> ring
theorem zero_contact (n:ℕ)(i k l:ℕ)(ik:i≤k)(kl:k≤l)
    (Z:ZeroAt (size n) (coeff n).a (coeff n).b (coeff n).c (coeff n).d (coeff n).e i k l):
    Contact (size n) (center n) (active n) 0 i k l:=
  all_zero_contact (strict_cert n) i k l ik kl Z
#print axioms zero_contact
end
end MathProofs.CorrelationGapBlockGridReduction.Case09
