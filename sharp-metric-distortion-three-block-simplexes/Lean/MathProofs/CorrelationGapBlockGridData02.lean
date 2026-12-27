import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case02
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=86+21*n
def center (n:ℕ):ℕ:=28+7*n
def active (n:ℕ):ℕ:=73+18*n
def coeff (x:ℝ):Coeff:=⟨3692890361600 + 6334921531784*x + 4657370507862*x^2 + 1902257928165*x^3 + 466177059411*x^4 + 68546507778*x^5 + 5599496952*x^6 + 196036848*x^7,(-100688563984) + (-148018900872)*x + (-90665669257)*x^2 + (-29618788794)*x^3 + (-5442699157)*x^4 + (-533408904)*x^5 + (-21781872)*x^6,686315408 + 840535840*x + 411760027*x^2 + 100855083*x^3 + 12351430*x^4 + 605052*x^5,1832984432 + 2245368768*x + 1100190541*x^2 + 269531549*x^3 + 33015122*x^4 + 1617588*x^5,52846708 + 51800521*x + 19039755*x^2 + 3110184*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1676312 + 1232868*x + 302232*x^2 + 24696*x^3,296684 + 218855*x + 53811*x^2 + 4410*x^3,29237592 + 29047568*x + 10819782*x^2 + 1790838*x^3 + 111132*x^4,127329536 + 124902272*x + 45943440*x^2 + 7510608*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=158540124 + 155401563*x + 57119265*x^2 + 9330552*x^3 + 571536*x^4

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
  · have P : 0 < (52846708 + 51800521*(n:ℝ) + 19039755*(n:ℝ)^2 + 3110184*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (686315408 + 840535840*(n:ℝ) + 411760027*(n:ℝ)^2 + 100855083*(n:ℝ)^3 + 12351430*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (460353616 + 564297088*(n:ℝ) + 276670487*(n:ℝ)^2 + 67821383*(n:ℝ)^3 + 8312262*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1339201640 + 1638185226*(n:ℝ) + 801519276*(n:ℝ)^2 + 196068964*(n:ℝ)^3 + 23979914*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (1172829824 + 1433849384*(n:ℝ) + 701175102*(n:ℝ)^2 + 171440787*(n:ℝ)^3 + 20958819*(n:ℝ)^4 + 1024884*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (199800992 + 247222296*(n:ℝ) + 122344952*(n:ℝ)^2 + 30269379*(n:ℝ)^3 + 3744041*(n:ℝ)^4 + 185220*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (109662616544 + 186410539464*(n:ℝ) + 135783742148*(n:ℝ)^2 + 54940754316*(n:ℝ)^3 + 13336275218*(n:ℝ)^4 + 1942081092*(n:ℝ)^5 + 157097430*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (56948097168 + 83575486248*(n:ℝ) + 51103461397*(n:ℝ)^2 + 16664925781*(n:ℝ)^3 + 3056763864*(n:ℝ)^4 + 299021226*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (58223243872 + 85431677628*(n:ℝ) + 52229086085*(n:ℝ)^2 + 17028909919*(n:ℝ)^3 + 3122956984*(n:ℝ)^4 + 305440128*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (12845031148 + 15549360415*(n:ℝ) + 7528083657*(n:ℝ)^2 + 1822049628*(n:ℝ)^3 + 220464720*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (10607306992 + 12862832724*(n:ℝ) + 6238496830*(n:ℝ)^2 + 1512672686*(n:ℝ)^3 + 183371328*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (8422429544 + 10228105554*(n:ℝ) + 4967949758*(n:ℝ)^2 + 1206405928*(n:ℝ)^3 + 146468448*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6713172468 + 8059583073*(n:ℝ) + 3868760481*(n:ℝ)^2 + 928130826*(n:ℝ)^3 + 111280176*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6607479052 + 7955982031*(n:ℝ) + 3830680971*(n:ℝ)^2 + 921910458*(n:ℝ)^3 + 110899152*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6501785636 + 7852380989*(n:ℝ) + 3792601461*(n:ℝ)^2 + 915690090*(n:ℝ)^3 + 110518128*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5867625140 + 7230774737*(n:ℝ) + 3564124401*(n:ℝ)^2 + 878367882*(n:ℝ)^3 + 108231984*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7788269048 + 9606499302*(n:ℝ) + 4739472698*(n:ℝ)^2 + 1169083720*(n:ℝ)^3 + 144182304*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (9656066248 + 11930423346*(n:ℝ) + 5895781240*(n:ℝ)^2 + 1456689374*(n:ℝ)^3 + 179942112*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6643675412 + 8070206129*(n:ℝ) + 3920916195*(n:ℝ)^2 + 952417466*(n:ℝ)^3 + 115665578*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4158368064 + 5062252256*(n:ℝ) + 2464935124*(n:ℝ)^2 + 600092780*(n:ℝ)^3 + 73043712*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2079184032 + 2531126128*(n:ℝ) + 1232467562*(n:ℝ)^2 + 300046390*(n:ℝ)^3 + 36521856*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (353276608 + 425027224*(n:ℝ) + 204473754*(n:ℝ)^2 + 49168112*(n:ℝ)^3 + 5909498*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (300429900 + 373226703*(n:ℝ) + 185433999*(n:ℝ)^2 + 46057928*(n:ℝ)^3 + 5718986*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1973490616 + 2427525086*(n:ℝ) + 1194388052*(n:ℝ)^2 + 293826022*(n:ℝ)^3 + 36140832*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3946981232 + 4855050172*(n:ℝ) + 2388776104*(n:ℝ)^2 + 587652044*(n:ℝ)^3 + 72281664*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (115107286104 + 169225170030*(n:ℝ) + 103656652894*(n:ℝ)^2 + 33861750874*(n:ℝ)^3 + 6221934054*(n:ℝ)^4 + 609707196*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (58909559280 + 86272213468*(n:ℝ) + 52640846112*(n:ℝ)^2 + 17129765002*(n:ℝ)^3 + 3135308414*(n:ℝ)^4 + 306045180*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤28+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case02
