import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case12
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=75+21*n
def center (n:ℕ):ℕ:=25+7*n
def active (n:ℕ):ℕ:=64+18*n
def coeff (x:ℝ):Coeff:=⟨1406250000000 + 2769257812500*x + 2337117187500*x^2 + 1095766875000*x^3 + 308247975000*x^4 + 52026754500*x^5 + 4878361404*x^6 + 196036848*x^7,(-44272656250) + (-74637718750)*x + (-52428232500)*x^2 + (-19641115900)*x^3 + (-4138900738)*x^4 + (-465155334)*x^5 + (-21781872)*x^6,348437500 + 488687500*x + 274155000*x^2 + 76900600*x^3 + 10785292*x^4 + 605052*x^5,929437500 + 1304165000*x + 731978700*x^2 + 205413012*x^3 + 28821800*x^4 + 1617588*x^5,30836250 + 34582050*x + 14543262*x^2 + 2718198*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1125000 + 945000*x + 264600*x^2 + 24696*x^3,198750 + 167550*x + 47082*x^2 + 4410*x^3,17437500 + 19710000*x + 8353800*x^2 + 1573488*x^3 + 111132*x^4,73747500 + 82923600*x + 34964304*x^2 + 6552000*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=92508750 + 103746150*x + 43629786*x^2 + 8154594*x^3 + 571536*x^4

def counts (n:ℕ):Fin 4→Fin 3→ℕ:=
  ![![active n,0,0],![size n,size n,size n],![center n-1,center n,center n],![center n,center n,center n]]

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
  · have P : 0 < (30836250 + 34582050*(n:ℝ) + 14543262*(n:ℝ)^2 + 2718198*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (348437500 + 488687500*(n:ℝ) + 274155000*(n:ℝ)^2 + 76900600*(n:ℝ)^3 + 10785292*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (232562500 + 326790000*(n:ℝ) + 183668700*(n:ℝ)^2 + 51611812*(n:ℝ)^3 + 7251216*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (686406250 + 959675000*(n:ℝ) + 536679000*(n:ℝ)^2 + 150059140*(n:ℝ)^3 + 20978174*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (21093750 + 30656250*(n:ℝ) + 17797500*(n:ℝ)^2 + 5159700*(n:ℝ)^3 + 747054*(n:ℝ)^4 + 43218*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (675781250 + 946718750*(n:ℝ) + 530512500*(n:ℝ)^2 + 148641500*(n:ℝ)^3 + 20823530*(n:ℝ)^4 + 1166886*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (45761718750 + 88148437500*(n:ℝ) + 72756093750*(n:ℝ)^2 + 33355612500*(n:ℝ)^3 + 9173498250*(n:ℝ)^4 + 1513440852*(n:ℝ)^5 + 138686562*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (25435156250 + 42692843750*(n:ℝ) + 29857635000*(n:ℝ)^2 + 11136412700*(n:ℝ)^3 + 2336407514*(n:ℝ)^4 + 261421566*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (26045312500 + 43697312500*(n:ℝ) + 30546465000*(n:ℝ)^2 + 11388281800*(n:ℝ)^3 + 2388197476*(n:ℝ)^4 + 267099588*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (3733260000 + 5188039350*(n:ℝ) + 2883638034*(n:ℝ)^2 + 801328038*(n:ℝ)^3 + 111329862*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (2626813750 + 3659398200*(n:ℝ) + 2039052648*(n:ℝ)^2 + 568061788*(n:ℝ)^3 + 79124514*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (1551203750 + 2165339100*(n:ℝ) + 1209010524*(n:ℝ)^2 + 337513736*(n:ℝ)^3 + 47109678*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3319338750 + 4585923450*(n:ℝ) + 2533756158*(n:ℝ)^2 + 699798750*(n:ℝ)^3 + 96616044*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3257666250 + 4516759350*(n:ℝ) + 2504669634*(n:ℝ)^2 + 694362354*(n:ℝ)^3 + 96235020*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3195993750 + 4447595250*(n:ℝ) + 2475583110*(n:ℝ)^2 + 688925958*(n:ℝ)^3 + 95853996*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5392177500 + 7636015650*(n:ℝ) + 4324962366*(n:ℝ)^2 + 1224676866*(n:ℝ)^3 + 173374446*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6313606250 + 8957164500*(n:ℝ) + 5082288180*(n:ℝ)^2 + 1441633928*(n:ℝ)^3 + 204436722*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7204198750 + 10243731300*(n:ℝ) + 5825070732*(n:ℝ)^2 + 1655872792*(n:ℝ)^3 + 235308486*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (506430000 + 705862050*(n:ℝ) + 393511662*(n:ℝ)^2 + 109683882*(n:ℝ)^3 + 15285354*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (158531250 + 223760000*(n:ℝ) + 126322800*(n:ℝ)^2 + 35655228*(n:ℝ)^3 + 5031614*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (696875000 + 977375000*(n:ℝ) + 548310000*(n:ℝ)^2 + 153801200*(n:ℝ)^3 + 21570584*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1552281250 + 2178510000*(n:ℝ) + 1222942800*(n:ℝ)^2 + 343257628*(n:ℝ)^3 + 48172782*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (2535382500 + 3568822950*(n:ℝ) + 2009355138*(n:ℝ)^2 + 565651086*(n:ℝ)^3 + 79616082*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4215358750 + 5936510900*(n:ℝ) + 3344077476*(n:ℝ)^2 + 941845744*(n:ℝ)^3 + 132629966*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6023030000 + 8493376800*(n:ℝ) + 4790579352*(n:ℝ)^2 + 1350977432*(n:ℝ)^3 + 190484952*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (51404218750 + 86434950000*(n:ℝ) + 60556251000*(n:ℝ)^2 + 22626504460*(n:ℝ)^3 + 4755416778*(n:ℝ)^4 + 533026116*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (26393750000 + 44186000000*(n:ℝ) + 30820620000*(n:ℝ)^2 + 11465182400*(n:ℝ)^3 + 2398982768*(n:ℝ)^4 + 267704640*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case12
