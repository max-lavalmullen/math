import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case04
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=88+21*n
def center (n:ℕ):ℕ:=29+7*n
def active (n:ℕ):ℕ:=75+18*n
def coeff (x:ℝ):Coeff:=⟨4433824830600 + 7410330055719*x + 5307767048205*x^2 + 2112057253593*x^3 + 504246363831*x^4 + 72230910192*x^5 + 5748080436*x^6 + 196036848*x^7,(-117559564233) + (-168421657368)*x + (-100535707056)*x^2 + (-32006274720)*x^3 + (-5731471053)*x^4 + (-547380666)*x^5 + (-21781872)*x^6,779225331 + 930392535*x + 444350571*x^2 + 106108863*x^3 + 12669048*x^4 + 605052*x^5,2083114062 + 2487307986*x + 1187950305*x^2 + 283680327*x^3 + 33870564*x^4 + 1617588*x^5,58543812 + 55932615*x + 20038779*x^2 + 3190698*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1806816 + 1296036*x + 309876*x^2 + 24696*x^3,321708 + 230985*x + 55281*x^2 + 4410*x^3,33132000 + 31896180*x + 11514330*x^2 + 1847286*x^3 + 111132*x^4,140370912 + 134374644*x + 48236850*x^2 + 7695702*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=175631436 + 167797845*x + 60116337*x^2 + 9572094*x^3 + 571536*x^4

def counts (n:ℕ):Fin 4→Fin 3→ℕ:=
  ![![active n,0,0],![size n,size n,size n],![center n,center n,center n],![center n+1,center n,center n]]

theorem weight_nonneg (n:ℕ)(v:Fin 4):0≤weights n v:=by
  fin_cases v <;> simp [weights] <;> positivity

theorem mass_positive (n:ℕ):0<mass n:=by unfold mass;positivity

theorem counts_le (n:ℕ)(v:Fin 4)(i:Fin 3):counts n v i≤size n:=by
  fin_cases v <;> fin_cases i <;> simp [counts,size,center,active] <;> omega

theorem cert (n:ℕ):GridCert (size n) (center n) (active n) (coeff n):=by
  constructor
  · unfold center;omega
  · unfold center size;omega
  · unfold active size;omega
  · have P : 0 < (58543812 + 55932615*(n:ℝ) + 20038779*(n:ℝ)^2 + 3190698*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (779225331 + 930392535*(n:ℝ) + 444350571*(n:ℝ)^2 + 106108863*(n:ℝ)^3 + 12669048*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (524663400 + 626522916*(n:ℝ) + 299249163*(n:ℝ)^2 + 71462601*(n:ℝ)^3 + 8532468*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1510290732 + 1803397116*(n:ℝ) + 861346020*(n:ℝ)^2 + 205697730*(n:ℝ)^3 + 24561054*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (1454989914 + 1741057737*(n:ℝ) + 833340717*(n:ℝ)^2 + 199433577*(n:ℝ)^3 + 23863833*(n:ℝ)^4 + 1142190*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (103460748 + 119727333*(n:ℝ) + 55360425*(n:ℝ)^2 + 12784149*(n:ℝ)^3 + 1474263*(n:ℝ)^4 + 67914*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (122904141360 + 205449972858*(n:ℝ) + 147190024704*(n:ℝ)^2 + 58585083480*(n:ℝ)^3 + 13991209218*(n:ℝ)^4 + 2004852150*(n:ℝ)^5 + 159604074*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (65754473223 + 94206840702*(n:ℝ) + 56237387490*(n:ℝ)^2 + 17904550461*(n:ℝ)^3 + 3206425446*(n:ℝ)^4 + 306248922*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (67151111193 + 96208210878*(n:ℝ) + 57432401706*(n:ℝ)^2 + 18285116199*(n:ℝ)^3 + 3274599636*(n:ℝ)^4 + 312762492*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (13228602282 + 15655337928*(n:ℝ) + 7410154986*(n:ℝ)^2 + 1753548930*(n:ℝ)^3 + 207459630*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (10723833156 + 12715844079*(n:ℝ) + 6030742689*(n:ℝ)^2 + 1430001846*(n:ℝ)^3 + 169528338*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (8277607842 + 9832282845*(n:ℝ) + 4671369171*(n:ℝ)^2 + 1109645460*(n:ℝ)^3 + 131787558*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7514307378 + 8818481547*(n:ℝ) + 4138236891*(n:ℝ)^2 + 970641252*(n:ℝ)^3 + 113793876*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7397219754 + 8706616317*(n:ℝ) + 4098159333*(n:ℝ)^2 + 964259856*(n:ℝ)^3 + 113412852*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7280132130 + 8594751087*(n:ℝ) + 4058081775*(n:ℝ)^2 + 957878460*(n:ℝ)^3 + 113031828*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7733636928 + 9289926108*(n:ℝ) + 4463508654*(n:ℝ)^2 + 1072225980*(n:ℝ)^3 + 128778174*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (9887143182 + 11893824267*(n:ℝ) + 5722688277*(n:ℝ)^2 + 1376628876*(n:ℝ)^3 + 165566394*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (11982105624 + 14441789811*(n:ℝ) + 6961829121*(n:ℝ)^2 + 1677841074*(n:ℝ)^3 + 202164102*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5889926340 + 7004654226*(n:ℝ) + 3332034432*(n:ℝ)^2 + 792479772*(n:ℝ)^3 + 94237290*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3502244838 + 4177025607*(n:ℝ) + 1992699693*(n:ℝ)^2 + 475314084*(n:ℝ)^3 + 56687022*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1558450662 + 1860785070*(n:ℝ) + 888701142*(n:ℝ)^2 + 212217726*(n:ℝ)^3 + 25338096*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (385343514 + 455455467*(n:ℝ) + 215297409*(n:ℝ)^2 + 50878632*(n:ℝ)^3 + 6010830*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (1097486730 + 1310433786*(n:ℝ) + 625853448*(n:ℝ)^2 + 149445198*(n:ℝ)^3 + 17841978*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3368080608 + 4026197175*(n:ℝ) + 1925110629*(n:ℝ)^2 + 460229490*(n:ℝ)^3 + 55011222*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5965474188 + 7141483416*(n:ℝ) + 3419626440*(n:ℝ)^2 + 818701716*(n:ℝ)^3 + 98000784*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (132791931654 + 190613024640*(n:ℝ) + 114003457392*(n:ℝ)^2 + 36364534668*(n:ℝ)^3 + 6524638218*(n:ℝ)^4 + 624351924*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (67930336524 + 97138603413*(n:ℝ) + 57876752277*(n:ℝ)^2 + 18391225062*(n:ℝ)^3 + 3287268684*(n:ℝ)^4 + 313367544*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring

theorem zeros (n:ℕ)(v:Fin 4): (coeff n).R (counts n v 0) (counts n v 1) (counts n v 2)=0:=by
  have H:1≤center n:=by unfold center;omega
  fin_cases v <;> simp [coeff,counts,active,size,center,Coeff.R,poly,Nat.cast_sub (show 1≤center n from by exact H)] <;> push_cast <;> ring

def raw (n:ℕ)(v:Fin 4)(i:Fin 3):ℝ:=counts n v i

theorem moments (n:ℕ):
    (∑v,weights n v)=mass n ∧
    (∑v,weights n v*(raw n v 0+raw n v 1+raw n v 2))=mass n*size n ∧
    (∑v,weights n v*(raw n v 0^2+raw n v 1^2+raw n v 2^2))=mass n*((size n:ℝ)^2+2*size n)/3 ∧
    (∑v,weights n v*(raw n v 0*raw n v 1+raw n v 1*raw n v 2+raw n v 2*raw n v 0))=mass n*(size n:ℝ)^2/3:=by
  have H:1≤center n:=by unfold center;omega
  refine ⟨?_,?_,?_,?_⟩ <;>
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤29+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case04
