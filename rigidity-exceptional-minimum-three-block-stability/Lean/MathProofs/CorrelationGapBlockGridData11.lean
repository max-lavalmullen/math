import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case11
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=74+21*n
def center (n:ℕ):ℕ:=24+7*n
def active (n:ℕ):ℕ:=63+18*n
def coeff (x:ℝ):Coeff:=⟨1296221845968 + 2582286824664*x + 2204733016782*x^2 + 1045775007333*x^3 + 297628868313*x^4 + 50823719730*x^5 + 4821572952*x^6 + 196036848*x^7,(-41105570368) + (-70158480560)*x + (-49894192065)*x^2 + (-18924315858)*x^3 + (-4037519493)*x^4 + (-459419688)*x^5 + (-21781872)*x^6,325882864 + 463213752*x + 263365809*x^2 + 74869599*x^3 + 10641918*x^4 + 605052*x^5,870159168 + 1237204710*x + 703614465*x^2 + 200072985*x^3 + 28444794*x^4 + 1617588*x^5,29167482 + 33170277*x + 14145147*x^2 + 2680776*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1065896 + 911652*x + 259896*x^2 + 24696*x^3,190438 + 162855*x + 46419*x^2 + 4410*x^3,16459968 + 18875076*x + 8116110*x^2 + 1550934*x^3 + 111132*x^4,69786144 + 79561248*x + 34013016*x^2 + 6462288*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=87502446 + 99510831*x + 42435441*x^2 + 8042328*x^3 + 571536*x^4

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
  · have P : 0 < (29167482 + 33170277*(n:ℝ) + 14145147*(n:ℝ)^2 + 2680776*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (325882864 + 463213752*(n:ℝ) + 263365809*(n:ℝ)^2 + 74869599*(n:ℝ)^3 + 10641918*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (218393440 + 310777206*(n:ℝ) + 176882847*(n:ℝ)^2 + 50333787*(n:ℝ)^3 + 7160958*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (636468772 + 903485406*(n:ℝ) + 512970612*(n:ℝ)^2 + 145613328*(n:ℝ)^3 + 20665554*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (370212368 + 524978456*(n:ℝ) + 297770868*(n:ℝ)^2 + 84446859*(n:ℝ)^3 + 11974179*(n:ℝ)^4 + 679140*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (281553360 + 401449048*(n:ℝ) + 228960750*(n:ℝ)^2 + 65292339*(n:ℝ)^3 + 9309657*(n:ℝ)^4 + 530964*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (38944202000 + 76744732760*(n:ℝ) + 64808566536*(n:ℝ)^2 + 30401723604*(n:ℝ)^3 + 8555971242*(n:ℝ)^4 + 1444592520*(n:ℝ)^5 + 135488430*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (23286208064 + 39668010508*(n:ℝ) + 28154577255*(n:ℝ)^2 + 10656988797*(n:ℝ)^3 + 2268927948*(n:ℝ)^4 + 257622498*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (23812481064 + 40555753748*(n:ℝ) + 28778441559*(n:ℝ)^2 + 10890780327*(n:ℝ)^3 + 2318202936*(n:ℝ)^4 + 263160576*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (6156441942 + 8634105219*(n:ℝ) + 4842673713*(n:ℝ)^2 + 1357820604*(n:ℝ)^3 + 190321488*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (5076894568 + 7134275508*(n:ℝ) + 4009628658*(n:ℝ)^2 + 1126602414*(n:ℝ)^3 + 158251968*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (4026514676 + 5667616074*(n:ℝ) + 3190728750*(n:ℝ)^2 + 898065000*(n:ℝ)^3 + 126372960*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3238642122 + 4499489133*(n:ℝ) + 2499135165*(n:ℝ)^2 + 693654570*(n:ℝ)^3 + 96208560*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3180307158 + 4433148579*(n:ℝ) + 2470844871*(n:ℝ)^2 + 688293018*(n:ℝ)^3 + 95827536*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3121972194 + 4366808025*(n:ℝ) + 2442554577*(n:ℝ)^2 + 682931466*(n:ℝ)^3 + 95446512*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (2771962410 + 3968764701*(n:ℝ) + 2272812813*(n:ℝ)^2 + 650762154*(n:ℝ)^3 + 93160368*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3676504892 + 5269572750*(n:ℝ) + 3020986986*(n:ℝ)^2 + 865895688*(n:ℝ)^3 + 124086816*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4551879892 + 6537210522*(n:ℝ) + 3755016012*(n:ℝ)^2 + 1078348446*(n:ℝ)^3 + 154822752*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3175441866 + 4471072605*(n:ℝ) + 2517912987*(n:ℝ)^2 + 708926694*(n:ℝ)^3 + 99791538*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1984089856 + 2800637760*(n:ℝ) + 1581219228*(n:ℝ)^2 + 446351724*(n:ℝ)^3 + 62995968*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (992044928 + 1400318880*(n:ℝ) + 790609614*(n:ℝ)^2 + 223175862*(n:ℝ)^3 + 31497984*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (170139600 + 236945688*(n:ℝ) + 131938998*(n:ℝ)^2 + 36718332*(n:ℝ)^3 + 5107074*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (140972118 + 203775411*(n:ℝ) + 117793851*(n:ℝ)^2 + 34037556*(n:ℝ)^3 + 4916562*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (933709964 + 1333978326*(n:ℝ) + 762319320*(n:ℝ)^2 + 217814310*(n:ℝ)^3 + 31116960*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1867419928 + 2667956652*(n:ℝ) + 1524638640*(n:ℝ)^2 + 435628620*(n:ℝ)^3 + 62233920*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (46988493356 + 80208022090*(n:ℝ) + 57043912506*(n:ℝ)^2 + 21635947326*(n:ℝ)^3 + 4615740318*(n:ℝ)^4 + 525148092*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (24138363928 + 41018967500*(n:ℝ) + 29041807368*(n:ℝ)^2 + 10965649926*(n:ℝ)^3 + 2328844854*(n:ℝ)^4 + 263765628*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤24+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case11
