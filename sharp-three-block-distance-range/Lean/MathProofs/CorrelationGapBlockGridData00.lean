import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case00
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=84+21*n
def center (n:ℕ):ℕ:=28+7*n
def active (n:ℕ):ℕ:=71+18*n
def coeff (x:ℝ):Coeff:=⟨3057284192256 + 5388505984512*x + 4070170282752*x^2 + 1707940785600*x^3 + 430004405880*x^4 + 64955054934*x^5 + 5450913468*x^6 + 196036848*x^7,(-85828105216) + (-129585465856)*x + (-81519059328)*x^2 + (-27349426048)*x^3 + (-5161160788)*x^4 + (-519437142)*x^5 + (-21781872)*x^6,602362880 + 757256192*x + 380779392*x^2 + 95732672*x^3 + 12033812*x^4 + 605052*x^5,1607105920 + 2021241376*x + 1016791944*x^2 + 255738742*x^3 + 32159680*x^4 + 1617588*x^5,47576256 + 47877312*x + 18066300*x^2 + 3029670*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1580544 + 1185408*x + 296352*x^2 + 24696*x^3,272832 + 206976*x + 52332*x^2 + 4410*x^3,25288704 + 26078976*x + 10075968*x^2 + 1728720*x^3 + 111132*x^4,115586688 + 116160576*x + 43774248*x^2 + 7331184*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=142728768 + 143631936*x + 54198900*x^2 + 9089010*x^3 + 571536*x^4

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
  · have P : 0 < (47576256 + 47877312*(n:ℝ) + 18066300*(n:ℝ)^2 + 3029670*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (602362880 + 757256192*(n:ℝ) + 380779392*(n:ℝ)^2 + 95732672*(n:ℝ)^3 + 12033812*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (402380160 + 506728992*(n:ℝ) + 255233160*(n:ℝ)^2 + 64273398*(n:ℝ)^3 + 8092056*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1184573824 + 1485041824*(n:ℝ) + 744642024*(n:ℝ)^2 + 186680494*(n:ℝ)^3 + 23398774*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (894939136 + 1127279104*(n:ℝ) + 567942144*(n:ℝ)^2 + 143061184*(n:ℝ)^3 + 18017104*(n:ℝ)^4 + 907578*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (309786624 + 387233280*(n:ℝ) + 193616640*(n:ℝ)^2 + 48404160*(n:ℝ)^3 + 6050520*(n:ℝ)^4 + 302526*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (97995835392 + 169272574464*(n:ℝ) + 125295781632*(n:ℝ)^2 + 51518160960*(n:ℝ)^3 + 12708108840*(n:ℝ)^4 + 1880602458*(n:ℝ)^5 + 154590786*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (49168792064 + 73948034048*(n:ℝ) + 46337532864*(n:ℝ)^2 + 15485259104*(n:ℝ)^3 + 2910765914*(n:ℝ)^4 + 291793530*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (50335409152 + 75671529472*(n:ℝ) + 47398275456*(n:ℝ)^2 + 15833384896*(n:ℝ)^3 + 2975021476*(n:ℝ)^4 + 298117764*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (6421947840 + 8007463968*(n:ℝ) + 3993289692*(n:ℝ)^2 + 995598660*(n:ℝ)^3 + 124095342*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (4524551808 + 5654033952*(n:ℝ) + 2825943288*(n:ℝ)^2 + 706156542*(n:ℝ)^3 + 88220874*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (2674732032 + 3348481248*(n:ℝ) + 1676663184*(n:ℝ)^2 + 419744094*(n:ℝ)^3 + 52536918*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5692188096 + 7060290048*(n:ℝ) + 3502039212*(n:ℝ)^2 + 868326354*(n:ℝ)^3 + 107623404*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5597035584 + 6964535424*(n:ℝ) + 3465906612*(n:ℝ)^2 + 862267014*(n:ℝ)^3 + 107242380*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5501883072 + 6868780800*(n:ℝ) + 3429774012*(n:ℝ)^2 + 856207674*(n:ℝ)^3 + 106861356*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (9370057536 + 11880718752*(n:ℝ) + 6025037844*(n:ℝ)^2 + 1527579312*(n:ℝ)^3 + 193631046*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (10981996032 + 13946884896*(n:ℝ) + 7083986448*(n:ℝ)^2 + 1798843410*(n:ℝ)^3 + 228362442*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (12546358272 + 15965173728*(n:ℝ) + 8124868752*(n:ℝ)^2 + 2067077838*(n:ℝ)^3 + 262903326*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (872488512 + 1090805856*(n:ℝ) + 545449380*(n:ℝ)^2 + 136361316*(n:ℝ)^3 + 17043474*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (274970752 + 347642848*(n:ℝ) + 175794360*(n:ℝ)^2 + 44443882*(n:ℝ)^3 + 5617654*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1204725760 + 1514512384*(n:ℝ) + 761558784*(n:ℝ)^2 + 191465344*(n:ℝ)^3 + 24067624*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2684422272 + 3376667616*(n:ℝ) + 1698911928*(n:ℝ)^2 + 427374570*(n:ℝ)^3 + 53752902*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4391513280 + 5538588384*(n:ℝ) + 2793993132*(n:ℝ)^2 + 704698008*(n:ℝ)^3 + 88865322*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7303330048 + 9215021536*(n:ℝ) + 4650633120*(n:ℝ)^2 + 1173486790*(n:ℝ)^3 + 148045366*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (10442541312 + 13191220224*(n:ℝ) + 6665001168*(n:ℝ)^2 + 1683689784*(n:ℝ)^3 + 212652552*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (99486244480 + 149858017120*(n:ℝ) + 94051908888*(n:ℝ)^2 + 31480089298*(n:ℝ)^3 + 5926644178*(n:ℝ)^4 + 595062468*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (50937772032 + 76428785664*(n:ℝ) + 47779054848*(n:ℝ)^2 + 15929117568*(n:ℝ)^3 + 2987055288*(n:ℝ)^4 + 298722816*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case00
