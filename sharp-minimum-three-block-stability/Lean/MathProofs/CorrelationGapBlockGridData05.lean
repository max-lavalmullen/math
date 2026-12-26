import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case05
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=89+21*n
def center (n:ℕ):ℕ:=29+7*n
def active (n:ℕ):ℕ:=76+18*n
def coeff (x:ℝ):Coeff:=⟨4752124951108 + 7863466836590*x + 5576554499604*x^2 + 2197089915804*x^3 + 519377915112*x^4 + 73666988766*x^5 + 5804868888*x^6 + 196036848*x^7,(-125181164175) + (-177464877816)*x + (-104827711852)*x^2 + (-33024789700)*x^3 + (-5852320537)*x^4 + (-553116312)*x^5 + (-21781872)*x^6,824384267 + 973270339*x + 459617599*x^2 + 108524857*x^3 + 12812422*x^4 + 605052*x^5,2201752918 + 2599981759*x + 1228078186*x^2 + 290031931*x^3 + 34247570*x^4 + 1617588*x^5,61334402 + 57921619*x + 20511327*x^2 + 3228120*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1858676 + 1320732*x + 312816*x^2 + 24696*x^3,333550 + 236627*x + 55953*x^2 + 4410*x^3,35209112 + 33383162*x + 11869164*x^2 + 1875510*x^3 + 111132*x^4,146601868 + 138824336*x + 49296048*x^2 + 7779744*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=184003206 + 173764857*x + 61533981*x^2 + 9684360*x^3 + 571536*x^4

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
  · have P : 0 < (61334402 + 57921619*(n:ℝ) + 20511327*(n:ℝ)^2 + 3228120*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (824384267 + 973270339*(n:ℝ) + 459617599*(n:ℝ)^2 + 108524857*(n:ℝ)^3 + 12812422*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (552984384 + 653441081*(n:ℝ) + 308842988*(n:ℝ)^2 + 72982217*(n:ℝ)^3 + 8622726*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1608240326 + 1896524096*(n:ℝ) + 894548718*(n:ℝ)^2 + 210958902*(n:ℝ)^3 + 24873674*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (699139858 + 823223015*(n:ℝ) + 387722199*(n:ℝ)^2 + 91302729*(n:ℝ)^3 + 10749963*(n:ℝ)^4 + 506268*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (949628676 + 1123317663*(n:ℝ) + 531512999*(n:ℝ)^2 + 125746985*(n:ℝ)^3 + 14874881*(n:ℝ)^4 + 703836*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (140949118440 + 231111008556*(n:ℝ) + 162394701248*(n:ℝ)^2 + 63389880470*(n:ℝ)^3 + 14845274906*(n:ℝ)^4 + 2085817986*(n:ℝ)^5 + 162802206*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (70774845527 + 100170310013*(n:ℝ) + 59070863641*(n:ℝ)^2 + 18577694065*(n:ℝ)^3 + 3286383744*(n:ℝ)^4 + 310047990*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (72358543487 + 102393381377*(n:ℝ) + 60370978277*(n:ℝ)^2 + 18983171291*(n:ℝ)^3 + 3357510184*(n:ℝ)^4 + 316701504*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (15398615138 + 17975663329*(n:ℝ) + 8392570917*(n:ℝ)^2 + 1958941068*(n:ℝ)^3 + 228593232*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (12719732878 + 14873529806*(n:ℝ) + 6956204998*(n:ℝ)^2 + 1626532670*(n:ℝ)^3 + 190145088*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (10102185020 + 11829317902*(n:ℝ) + 5540350406*(n:ℝ)^2 + 1297352392*(n:ℝ)^3 + 151887456*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (8036646780 + 9306400569*(n:ℝ) + 4309097757*(n:ℝ)^2 + 997225194*(n:ℝ)^3 + 115344432*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7913977976 + 9190557331*(n:ℝ) + 4268075103*(n:ℝ)^2 + 990768954*(n:ℝ)^3 + 114963408*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7791309172 + 9074714093*(n:ℝ) + 4227052449*(n:ℝ)^2 + 984312714*(n:ℝ)^3 + 114582384*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7055296348 + 8379654665*(n:ℝ) + 3980916525*(n:ℝ)^2 + 945575274*(n:ℝ)^3 + 112296240*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (9366172196 + 11134258474*(n:ℝ) + 5294214482*(n:ℝ)^2 + 1258614952*(n:ℝ)^3 + 149601312*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (11615713642 + 13830940664*(n:ℝ) + 6587001112*(n:ℝ)^2 + 1568426510*(n:ℝ)^3 + 186715872*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7969026824 + 9333941611*(n:ℝ) + 4372805511*(n:ℝ)^2 + 1024237396*(n:ℝ)^3 + 119946218*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4989758108 + 5856737332*(n:ℝ) + 2749663876*(n:ℝ)^2 + 645448076*(n:ℝ)^3 + 75753216*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2494879054 + 2928368666*(n:ℝ) + 1374831938*(n:ℝ)^2 + 322724038*(n:ℝ)^3 + 37876608*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (423055260 + 490913994*(n:ℝ) + 227798370*(n:ℝ)^2 + 52837162*(n:ℝ)^3 + 6125882*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (361720858 + 432992375*(n:ℝ) + 207287043*(n:ℝ)^2 + 49609042*(n:ℝ)^3 + 5935370*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2372210250 + 2812525428*(n:ℝ) + 1333809284*(n:ℝ)^2 + 316267798*(n:ℝ)^3 + 37495584*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4744420500 + 5625050856*(n:ℝ) + 2667618568*(n:ℝ)^2 + 632535596*(n:ℝ)^3 + 74991168*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (143108846648 + 202890238658*(n:ℝ) + 119847407836*(n:ℝ)^2 + 37755383680*(n:ℝ)^3 + 6690146694*(n:ℝ)^4 + 632229948*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (73182927754 + 103366651716*(n:ℝ) + 60830595876*(n:ℝ)^2 + 19091696148*(n:ℝ)^3 + 3370322606*(n:ℝ)^4 + 317306556*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case05
