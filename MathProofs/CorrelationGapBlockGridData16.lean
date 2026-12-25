import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case16
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=79+21*n
def center (n:ℕ):ℕ:=26+7*n
def active (n:ℕ):ℕ:=68+18*n
def coeff (x:ℝ):Coeff:=⟨2126579108784 + 3947687717064*x + 3140608026708*x^2 + 1388029167462*x^3 + 368062052736*x^4 + 58557296826*x^5 + 5175528372*x^6 + 196036848*x^7,(-62809303388) + (-99897112324)*x + (-66199962939)*x^2 + (-23396360792)*x^3 + (-4651021543)*x^4 + (-493098858)*x^5 + (-21781872)*x^6,463765900 + 614313248*x + 325484103*x^2 + 86224075*x^3 + 11420528*x^4 + 605052*x^5,1239729042 + 1642252903*x + 870153570*x^2 + 230517693*x^3 + 30532684*x^4 + 1617588*x^5,38810946 + 41095245*x + 16316865*x^2 + 2879226*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1306344 + 1044036*x + 278124*x^2 + 24696*x^3,238374 + 189167*x + 50031*x^2 + 4410*x^3,23293308 + 24496666*x + 9658440*x^2 + 1692054*x^3 + 111132*x^4,91594812 + 97555866*x + 38964000*x^2 + 6916518*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=116432838 + 123285735*x + 48950595*x^2 + 8637678*x^3 + 571536*x^4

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
  · have P : 0 < (38810946 + 41095245*(n:ℝ) + 16316865*(n:ℝ)^2 + 2879226*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (463765900 + 614313248*(n:ℝ) + 325484103*(n:ℝ)^2 + 86224075*(n:ℝ)^3 + 11420528*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (312197242 + 413626407*(n:ℝ) + 219185364*(n:ℝ)^2 + 58069543*(n:ℝ)^3 + 7691628*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (898803892 + 1190674822*(n:ℝ) + 630910704*(n:ℝ)^2 + 167147176*(n:ℝ)^3 + 22140454*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (200906888 + 269251444*(n:ℝ) + 144332106*(n:ℝ)^2 + 38682959*(n:ℝ)^3 + 5183563*(n:ℝ)^4 + 277830*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (726624912 + 959375052*(n:ℝ) + 506636100*(n:ℝ)^2 + 133765191*(n:ℝ)^3 + 17657493*(n:ℝ)^4 + 932274*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (59007123032 + 109524709288*(n:ℝ) + 87130001310*(n:ℝ)^2 + 38510291372*(n:ℝ)^3 + 10213259728*(n:ℝ)^4 + 1625293152*(n:ℝ)^5 + 143699850*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (35129290930 + 55875176895*(n:ℝ) + 37029480054*(n:ℝ)^2 + 13087761925*(n:ℝ)^3 + 2601932046*(n:ℝ)^4 + 275876958*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (35876216538 + 57063015775*(n:ℝ) + 37816636824*(n:ℝ)^2 + 13365989763*(n:ℝ)^3 + 2657254516*(n:ℝ)^4 + 281744316*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (7912667436 + 10378324890*(n:ℝ) + 5444262576*(n:ℝ)^2 + 1427801340*(n:ℝ)^3 + 187203030*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (6407413906 + 8422212837*(n:ℝ) + 4427847045*(n:ℝ)^2 + 1163835988*(n:ℝ)^3 + 152940858*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (4940971322 + 6507196029*(n:ℝ) + 3427748379*(n:ℝ)^2 + 902749862*(n:ℝ)^3 + 118869198*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4515760590 + 5868336159*(n:ℝ) + 3049246593*(n:ℝ)^2 + 791896056*(n:ℝ)^3 + 102786516*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4438138698 + 5786145669*(n:ℝ) + 3016612863*(n:ℝ)^2 + 786137604*(n:ℝ)^3 + 102405492*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4360516806 + 5703955179*(n:ℝ) + 2983979133*(n:ℝ)^2 + 780379152*(n:ℝ)^3 + 102024468*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4586718792 + 6117111972*(n:ℝ) + 3262921848*(n:ℝ)^2 + 870147726*(n:ℝ)^3 + 116012694*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5859106646 + 7826652555*(n:ℝ) + 4181436189*(n:ℝ)^2 + 1116837722*(n:ℝ)^3 + 149131794*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7092683554 + 9495097893*(n:ℝ) + 5083633665*(n:ℝ)^2 + 1360648492*(n:ℝ)^3 + 182060382*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3513339684 + 4633274466*(n:ℝ) + 2443966578*(n:ℝ)^2 + 644542962*(n:ℝ)^3 + 84988050*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2085708046 + 2759352903*(n:ℝ) + 1460184777*(n:ℝ)^2 + 386336062*(n:ℝ)^3 + 51106902*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (927531800 + 1228626496*(n:ℝ) + 650968206*(n:ℝ)^2 + 172448150*(n:ℝ)^3 + 22841056*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (230644446 + 302099911*(n:ℝ) + 158248365*(n:ℝ)^2 + 41439762*(n:ℝ)^3 + 5424790*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (653122392 + 865204488*(n:ℝ) + 458428230*(n:ℝ)^2 + 121440060*(n:ℝ)^3 + 16083858*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2003132138 + 2656935561*(n:ℝ) + 1409576301*(n:ℝ)^2 + 373888508*(n:ℝ)^3 + 49583982*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3544975384 + 4709671300*(n:ℝ) + 2502655872*(n:ℝ)^2 + 664897492*(n:ℝ)^3 + 88318384*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (70853629184 + 112935356728*(n:ℝ) + 75002362944*(n:ℝ)^2 + 26564832350*(n:ℝ)^3 + 5292368578*(n:ℝ)^4 + 562315572*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (36339982438 + 57677329023*(n:ℝ) + 38142120927*(n:ℝ)^2 + 13452213838*(n:ℝ)^3 + 2668675044*(n:ℝ)^4 + 282349368*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case16
