import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case20
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=83+21*n
def center (n:ℕ):ℕ:=27+7*n
def active (n:ℕ):ℕ:=71+18*n
def coeff (x:ℝ):Coeff:=⟨2924487924244 + 5186736886081*x + 3942437428179*x^2 + 1664814719085*x^3 + 421814286033*x^4 + 64125528642*x^5 + 5415906888*x^6 + 196036848*x^7,(-82634239296) + (-125543835684)*x + (-79473350749)*x^2 + (-26831713790)*x^3 + (-5095653325)*x^4 + (-516121704)*x^5 + (-21781872)*x^6,583722092 + 738404699*x + 373630460*x^2 + 94527811*x^3 + 11957666*x^4 + 605052*x^5,1558885732 + 1972456425*x + 998284376*x^2 + 252618373*x^3 + 31962406*x^4 + 1617588*x^5,46573004 + 47115647*x + 17873571*x^2 + 3013416*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1506284 + 1148028*x + 291648*x^2 + 24696*x^3,271708 + 206395*x + 52257*x^2 + 4410*x^3,27028120 + 27378118*x + 10399392*x^2 + 1755558*x^3 + 111132*x^4,110912900 + 112614400*x + 42877416*x^2 + 7255584*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=139719012 + 141346941*x + 53620713*x^2 + 9040248*x^3 + 571536*x^4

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
  · have P : 0 < (46573004 + 47115647*(n:ℝ) + 17873571*(n:ℝ)^2 + 3013416*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (583722092 + 738404699*(n:ℝ) + 373630460*(n:ℝ)^2 + 94527811*(n:ℝ)^3 + 11957666*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (391441548 + 495647027*(n:ℝ) + 251023456*(n:ℝ)^2 + 63562751*(n:ℝ)^3 + 8047074*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1139229416 + 1439365962*(n:ℝ) + 727389684*(n:ℝ)^2 + 183784524*(n:ℝ)^3 + 23216494*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (329424324 + 414777813*(n:ℝ) + 208886725*(n:ℝ)^2 + 52595879*(n:ℝ)^3 + 6621223*(n:ℝ)^4 + 333396*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (838019860 + 1062031585*(n:ℝ) + 538374195*(n:ℝ)^2 + 136459743*(n:ℝ)^3 + 17294109*(n:ℝ)^4 + 876708*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (87107554464 + 153004683216*(n:ℝ) + 115169228874*(n:ℝ)^2 + 48156454584*(n:ℝ)^3 + 12080413548*(n:ℝ)^4 + 1818098940*(n:ℝ)^5 + 151997706*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (46753276460 + 70906647963*(n:ℝ) + 44805837384*(n:ℝ)^2 + 15099583065*(n:ℝ)^3 + 2862212206*(n:ℝ)^4 + 289348626*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (47802765068 + 72484544619*(n:ℝ) + 45794191590*(n:ℝ)^2 + 15429715791*(n:ℝ)^3 + 2924231800*(n:ℝ)^4 + 295561728*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (10947651620 + 13682541053*(n:ℝ) + 6839341677*(n:ℝ)^2 + 1709121372*(n:ℝ)^3 + 213521616*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (9037659176 + 11315738858*(n:ℝ) + 5666683184*(n:ℝ)^2 + 1418743214*(n:ℝ)^3 + 177585408*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (7174239736 + 8996052310*(n:ℝ) + 4511898262*(n:ℝ)^2 + 1131378472*(n:ℝ)^3 + 141839712*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5729977332 + 7100406585*(n:ℝ) + 3517975479*(n:ℝ)^2 + 871134474*(n:ℝ)^3 + 107808624*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5636831324 + 7006175291*(n:ℝ) + 3482228337*(n:ℝ)^2 + 865107642*(n:ℝ)^3 + 107427600*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5543685316 + 6911943997*(n:ℝ) + 3446481195*(n:ℝ)^2 + 859080810*(n:ℝ)^3 + 107046576*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4984809268 + 6346556233*(n:ℝ) + 3231998343*(n:ℝ)^2 + 822919818*(n:ℝ)^3 + 104760432*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6615363688 + 8430664546*(n:ℝ) + 4297415410*(n:ℝ)^2 + 1095217480*(n:ℝ)^3 + 139553568*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8199345104 + 10467657212*(n:ℝ) + 5344958906*(n:ℝ)^2 + 1364501726*(n:ℝ)^3 + 174156192*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5658807924 + 7097804337*(n:ℝ) + 3560875341*(n:ℝ)^2 + 893168290*(n:ℝ)^3 + 112009198*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3540546864 + 4450910508*(n:ℝ) + 2238075560*(n:ℝ)^2 + 562675820*(n:ℝ)^3 + 70729344*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1770273432 + 2225455254*(n:ℝ) + 1119037780*(n:ℝ)^2 + 281337910*(n:ℝ)^3 + 35364672*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (301414624 + 374322928*(n:ℝ) + 185888430*(n:ℝ)^2 + 46141144*(n:ℝ)^3 + 5724670*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (254841620 + 327207281*(n:ℝ) + 168014859*(n:ℝ)^2 + 43127728*(n:ℝ)^3 + 5534158*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1677127424 + 2131223960*(n:ℝ) + 1083290638*(n:ℝ)^2 + 275311078*(n:ℝ)^3 + 34983648*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3354254848 + 4262447920*(n:ℝ) + 2166581276*(n:ℝ)^2 + 550622156*(n:ℝ)^3 + 69967296*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (94466300720 + 143529723276*(n:ℝ) + 90860993496*(n:ℝ)^2 + 30675647058*(n:ℝ)^3 + 5825247106*(n:ℝ)^4 + 589950396*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (48386487160 + 73222949318*(n:ℝ) + 46167822050*(n:ℝ)^2 + 15524243602*(n:ℝ)^3 + 2936189466*(n:ℝ)^4 + 296166780*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤27+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case20
