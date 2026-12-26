import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case14
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=77+21*n
def center (n:ℕ):ℕ:=25+7*n
def active (n:ℕ):ℕ:=66+18*n
def coeff (x:ℝ):Coeff:=⟨1735764646770 + 3316646983650*x + 2716028962416*x^2 + 1235664509184*x^3 + 337304038806*x^4 + 55245550878*x^5 + 5026944888*x^6 + 196036848*x^7,(-52888121715) + (-86555103008)*x + (-59022617376)*x^2 + (-21465720612)*x^3 + (-4391344377)*x^4 + (-479127096)*x^5 + (-21781872)*x^6,402858445 + 548848563*x + 299096721*x^2 + 81496653*x^3 + 11102910*x^4 + 605052*x^5,1075798020 + 1466024925*x + 799107690*x^2 + 217787367*x^3 + 29677242*x^4 + 1617588*x^5,34651320 + 37744791*x + 15417279*x^2 + 2798712*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1201508 + 987420*x + 270480*x^2 + 24696*x^3,218020 + 178227*x + 48561*x^2 + 4410*x^3,20358492 + 22137654*x + 9026388*x^2 + 1635606*x^3 + 111132*x^4,82175940 + 89931072*x + 36906408*x^2 + 6731424*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=103953960 + 113234373*x + 46251837*x^2 + 8396136*x^3 + 571536*x^4

def counts (n:ℕ):Fin 4→Fin 3→ℕ:=
  ![![active n,0,0],![size n,size n,size n],![center n+1,center n,center n],![center n+1,center n+1,center n]]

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
  · have P : 0 < (34651320 + 37744791*(n:ℝ) + 15417279*(n:ℝ)^2 + 2798712*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (402858445 + 548848563*(n:ℝ) + 299096721*(n:ℝ)^2 + 81496653*(n:ℝ)^3 + 11102910*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (270081130 + 368327799*(n:ℝ) + 200914248*(n:ℝ)^2 + 54794061*(n:ℝ)^3 + 7471422*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (786636730 + 1070304576*(n:ℝ) + 582469962*(n:ℝ)^2 + 158483010*(n:ℝ)^3 + 21559314*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (113665420 + 153037235*(n:ℝ) + 82398657*(n:ℝ)^2 + 22177113*(n:ℝ)^3 + 2983659*(n:ℝ)^4 + 160524*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (692051470 + 944659891*(n:ℝ) + 515794785*(n:ℝ)^2 + 140816193*(n:ℝ)^3 + 19222161*(n:ℝ)^4 + 1049580*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (51926995120 + 98220837176*(n:ℝ) + 79611547092*(n:ℝ)^2 + 35843724798*(n:ℝ)^3 + 9681372078*(n:ℝ)^4 + 1568720790*(n:ℝ)^5 + 141193206*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (29948325825 + 48920574637*(n:ℝ) + 33295198179*(n:ℝ)^2 + 12085168137*(n:ℝ)^3 + 2467337964*(n:ℝ)^4 + 268649262*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (30622702385 + 50012249045*(n:ℝ) + 34031384991*(n:ℝ)^2 + 12349892835*(n:ℝ)^3 + 2520872424*(n:ℝ)^4 + 274421952*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (7591040820 + 10208547213*(n:ℝ) + 5490627741*(n:ℝ)^2 + 1476334188*(n:ℝ)^3 + 198450000*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (6262339930 + 8437923894*(n:ℝ) + 4547258106*(n:ℝ)^2 + 1225147518*(n:ℝ)^3 + 165025728*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (4968290360 + 6705045366*(n:ℝ) + 3619305750*(n:ℝ)^2 + 976759560*(n:ℝ)^3 + 131791968*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3986102670 + 5311869957*(n:ℝ) + 2830108905*(n:ℝ)^2 + 753560010*(n:ℝ)^3 + 100272816*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3916800030 + 5236380375*(n:ℝ) + 2799274347*(n:ℝ)^2 + 747962586*(n:ℝ)^3 + 99891792*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3847497390 + 5160890793*(n:ℝ) + 2768439789*(n:ℝ)^2 + 742365162*(n:ℝ)^3 + 99510768*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3431681550 + 4707953301*(n:ℝ) + 2583432441*(n:ℝ)^2 + 708780618*(n:ℝ)^3 + 97224624*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4552474520 + 6252107874*(n:ℝ) + 3434298402*(n:ℝ)^2 + 943175016*(n:ℝ)^3 + 129505824*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5638616170 + 7758517656*(n:ℝ) + 4269747084*(n:ℝ)^2 + 1174770702*(n:ℝ)^3 + 161596512*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3918407130 + 5289757539*(n:ℝ) + 2856232851*(n:ℝ)^2 + 771068928*(n:ℝ)^3 + 104072178*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2449493860 + 3314777892*(n:ℝ) + 1794235596*(n:ℝ)^2 + 485581068*(n:ℝ)^3 + 65705472*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1224746930 + 1657388946*(n:ℝ) + 897117798*(n:ℝ)^2 + 242790534*(n:ℝ)^3 + 32852736*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (209515020 + 279845910*(n:ℝ) + 149462178*(n:ℝ)^2 + 39898614*(n:ℝ)^3 + 5323458*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (174863700 + 242101119*(n:ℝ) + 134044899*(n:ℝ)^2 + 37099902*(n:ℝ)^3 + 5132946*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1155444290 + 1581899364*(n:ℝ) + 866283240*(n:ℝ)^2 + 237193110*(n:ℝ)^3 + 32471712*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2310888580 + 3163798728*(n:ℝ) + 1732566480*(n:ℝ)^2 + 474386220*(n:ℝ)^3 + 64943424*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (60458768040 + 98954193514*(n:ℝ) + 67480300020*(n:ℝ)^2 + 24541302660*(n:ℝ)^3 + 5020185534*(n:ℝ)^4 + 547670844*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (31025560830 + 50561097608*(n:ℝ) + 34330481712*(n:ℝ)^2 + 12431389488*(n:ℝ)^3 + 2531975334*(n:ℝ)^4 + 275027004*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤25+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case14
