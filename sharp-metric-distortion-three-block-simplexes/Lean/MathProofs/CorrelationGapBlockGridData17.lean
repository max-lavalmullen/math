import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case17
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=80+21*n
def center (n:ℕ):ℕ:=26+7*n
def active (n:ℕ):ℕ:=68+18*n
def coeff (x:ℝ):Coeff:=⟨2231084221440 + 4112943963328*x + 3249489403080*x^2 + 1426288252788*x^3 + 375623841516*x^4 + 59354372574*x^5 + 5210534952*x^6 + 196036848*x^7,(-65417810496) + (-103334440128)*x + (-68011700698)*x^2 + (-23873807776)*x^3 + (-4713930193)*x^4 + (-496414296)*x^5 + (-21781872)*x^6,479525712 + 630934172*x + 332057306*x^2 + 87379397*x^3 + 11496674*x^4 + 605052*x^5,1280560056 + 1685316478*x + 887184353*x^2 + 233510991*x^3 + 30729958*x^4 + 1617588*x^5,39696204 + 41795945*x + 16501719*x^2 + 2895480*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1348160 + 1066212*x + 281064*x^2 + 24696*x^3,239652 + 189823*x + 50115*x^2 + 4410*x^3,22166400 + 23598040*x + 9419562*x^2 + 1670886*x^3 + 111132*x^4,95334400 + 100533760*x + 39754416*x^2 + 6986448*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=119088612 + 125387835*x + 49505157*x^2 + 8686440*x^3 + 571536*x^4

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
  · have P : 0 < (39696204 + 41795945*(n:ℝ) + 16501719*(n:ℝ)^2 + 2895480*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (479525712 + 630934172*(n:ℝ) + 332057306*(n:ℝ)^2 + 87379397*(n:ℝ)^3 + 11496674*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (321508632 + 423448134*(n:ℝ) + 223069741*(n:ℝ)^2 + 58752197*(n:ℝ)^3 + 7736610*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (936084840 + 1230111062*(n:ℝ) + 646553400*(n:ℝ)^2 + 169904714*(n:ℝ)^3 + 22322734*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (681839376 + 895401276*(n:ℝ) + 470334196*(n:ℝ)^2 + 123526165*(n:ℝ)^3 + 16220911*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (277212048 + 366467068*(n:ℝ) + 193780416*(n:ℝ)^2 + 51232629*(n:ℝ)^3 + 6772437*(n:ℝ)^4 + 358092*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (66623938560 + 121599825792*(n:ℝ) + 95106519864*(n:ℝ)^2 + 41320574862*(n:ℝ)^3 + 10770222246*(n:ℝ)^4 + 1684166358*(n:ℝ)^5 + 146292930*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (37026993984 + 58382639288*(n:ℝ) + 38354693580*(n:ℝ)^2 + 13437942917*(n:ℝ)^3 + 2648197258*(n:ℝ)^4 + 278321862*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (37859793216 + 59684027312*(n:ℝ) + 39201910722*(n:ℝ)^2 + 13732055603*(n:ℝ)^3 + 2705620456*(n:ℝ)^4 + 284300352*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (9013686996 + 11712763439*(n:ℝ) + 6087016233*(n:ℝ)^2 + 1581418860*(n:ℝ)^3 + 205393104*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (7438629456 + 9684010300*(n:ℝ) + 5042260376*(n:ℝ)^2 + 1312540670*(n:ℝ)^3 + 170811648*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (5903268120 + 7697053106*(n:ℝ) + 4014006238*(n:ℝ)^2 + 1046557960*(n:ℝ)^3 + 136420704*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4725172620 + 6086259417*(n:ℝ) + 3134267571*(n:ℝ)^2 + 806634570*(n:ℝ)^3 + 103744368*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4645780212 + 6002667527*(n:ℝ) + 3101264133*(n:ℝ)^2 + 800843610*(n:ℝ)^3 + 103363344*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4566387804 + 5919075637*(n:ℝ) + 3068260695*(n:ℝ)^2 + 795052650*(n:ℝ)^3 + 102982320*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4090033356 + 5417524297*(n:ℝ) + 2870240067*(n:ℝ)^2 + 760306890*(n:ℝ)^3 + 100696176*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5426913672 + 7195501766*(n:ℝ) + 3815985610*(n:ℝ)^2 + 1011812200*(n:ℝ)^3 + 134134560*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6724097784 + 8931683290*(n:ℝ) + 4745229434*(n:ℝ)^2 + 1260422030*(n:ℝ)^3 + 167382432*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4656061740 + 6072640337*(n:ℝ) + 3167821863*(n:ℝ)^2 + 826187208*(n:ℝ)^3 + 107728558*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2911937856 + 3806730608*(n:ℝ) + 1990501400*(n:ℝ)^2 + 520383500*(n:ℝ)^3 + 68019840*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1455968928 + 1903365304*(n:ℝ) + 995250700*(n:ℝ)^2 + 260191750*(n:ℝ)^3 + 34009920*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (248458752 + 320748480*(n:ℝ) + 165568044*(n:ℝ)^2 + 42716478*(n:ℝ)^3 + 5508286*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (208762548 + 278952535*(n:ℝ) + 149066325*(n:ℝ)^2 + 39820998*(n:ℝ)^3 + 5317774*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1376576520 + 1819773414*(n:ℝ) + 962247262*(n:ℝ)^2 + 254400790*(n:ℝ)^3 + 33628896*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2753153040 + 3639546828*(n:ℝ) + 1924494524*(n:ℝ)^2 + 508801580*(n:ℝ)^3 + 67257792*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (74783501592 + 118137943562*(n:ℝ) + 77757268044*(n:ℝ)^2 + 27294206492*(n:ℝ)^3 + 5388918178*(n:ℝ)^4 + 567427644*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (38339318928 + 60314961484*(n:ℝ) + 39533968028*(n:ℝ)^2 + 13819435000*(n:ℝ)^3 + 2717117130*(n:ℝ)^4 + 284905404*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤26+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case17
