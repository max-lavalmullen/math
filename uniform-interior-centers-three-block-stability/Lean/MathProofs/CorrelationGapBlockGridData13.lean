import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case13
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=76+21*n
def center (n:ℕ):ℕ:=25+7*n
def active (n:ℕ):ℕ:=65+18*n
def coeff (x:ℝ):Coeff:=⟨1601866012500 + 3096431916375*x + 2565123662655*x^2 + 1180512867681*x^3 + 325966138869*x^4 + 54002459196*x^5 + 4970156436*x^6 + 196036848*x^7,(-49179650625) + (-81473017200)*x + (-56236821432)*x^2 + (-20702189368)*x^3 + (-4286709973)*x^4 + (-473391450)*x^5 + (-21781872)*x^6,377470125 + 521010135*x + 287649705*x^2 + 79404647*x^3 + 10959536*x^4 + 605052*x^5,1009015110 + 1392800688*x + 769000533*x^2 + 212285675*x^3 + 29300236*x^4 + 1617588*x^5,32835330 + 36251139*x + 15007779*x^2 + 2761290*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1162800 + 966084*x + 267540*x^2 + 24696*x^3,209110 + 173333*x + 47889*x^2 + 4410*x^3,18993920 + 21013912*x + 8717922*x^2 + 1607382*x^3 + 111132*x^4,78140160 + 86600088*x + 35989986*x^2 + 6647382*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=98505990 + 108753417*x + 45023337*x^2 + 8283870*x^3 + 571536*x^4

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
  · have P : 0 < (32835330 + 36251139*(n:ℝ) + 15007779*(n:ℝ)^2 + 2761290*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (377470125 + 521010135*(n:ℝ) + 287649705*(n:ℝ)^2 + 79404647*(n:ℝ)^3 + 10959536*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (254074860 + 350780418*(n:ℝ) + 193701123*(n:ℝ)^2 + 53476381*(n:ℝ)^3 + 7381164*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (731529720 + 1009807536*(n:ℝ) + 557565180*(n:ℝ)^2 + 153926430*(n:ℝ)^3 + 21246694*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (486004500 + 673785285*(n:ℝ) + 373644627*(n:ℝ)^2 + 103600525*(n:ℝ)^3 + 14362537*(n:ℝ)^4 + 796446*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (268935750 + 368234985*(n:ℝ) + 201654783*(n:ℝ)^2 + 55208769*(n:ℝ)^3 + 7556535*(n:ℝ)^4 + 413658*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (44480007000 + 85949124810*(n:ℝ) + 71185244748*(n:ℝ)^2 + 32757794608*(n:ℝ)^3 + 9045637258*(n:ℝ)^4 + 1498868154*(n:ℝ)^5 + 137995074*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (27505497735 + 45569152398*(n:ℝ) + 31456033524*(n:ℝ)^2 + 11580533125*(n:ℝ)^3 + 2398107138*(n:ℝ)^4 + 264850194*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (28090760985 + 46538344458*(n:ℝ) + 32124878412*(n:ℝ)^2 + 11826744335*(n:ℝ)^3 + 2449096636*(n:ℝ)^4 + 270482940*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (6452675550 + 8815953720*(n:ℝ) + 4817283678*(n:ℝ)^2 + 1315975542*(n:ℝ)^3 + 179723670*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (5222965590 + 7151830227*(n:ℝ) + 3916864761*(n:ℝ)^2 + 1072484434*(n:ℝ)^3 + 146816250*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (4026090960 + 5523957873*(n:ℝ) + 3031453623*(n:ℝ)^2 + 831754616*(n:ℝ)^3 + 114099342*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3689129880 + 4992370479*(n:ℝ) + 2701256751*(n:ℝ)^2 + 730473324*(n:ℝ)^3 + 98722260*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3623459220 + 4919868201*(n:ℝ) + 2671241193*(n:ℝ)^2 + 724950744*(n:ℝ)^3 + 98341236*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3557788560 + 4847365923*(n:ℝ) + 2641225635*(n:ℝ)^2 + 719428164*(n:ℝ)^3 + 97960212*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3728160180 + 5182376964*(n:ℝ) + 2881276542*(n:ℝ)^2 + 800889600*(n:ℝ)^3 + 111299286*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4760858160 + 6628993623*(n:ℝ) + 3691648785*(n:ℝ)^2 + 1027812968*(n:ℝ)^3 + 143063634*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5760720810 + 8039359143*(n:ℝ) + 4487013249*(n:ℝ)^2 + 1251975046*(n:ℝ)^3 + 174637470*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (2862051660 + 3932336658*(n:ℝ) + 2161050264*(n:ℝ)^2 + 593786088*(n:ℝ)^3 + 81572946*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1698012360 + 2340715443*(n:ℝ) + 1290646905*(n:ℝ)^2 + 355817560*(n:ℝ)^3 + 49046550*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (754940250 + 1042020270*(n:ℝ) + 575299410*(n:ℝ)^2 + 158809294*(n:ℝ)^3 + 21919072*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (188131860 + 256674903*(n:ℝ) + 140048085*(n:ℝ)^2 + 38198972*(n:ℝ)^3 + 5208406*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (531560250 + 733773570*(n:ℝ) + 405136476*(n:ℝ)^2 + 111835626*(n:ℝ)^3 + 15434706*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1629928890 + 2252892507*(n:ℝ) + 1245524277*(n:ℝ)^2 + 344281574*(n:ℝ)^3 + 47580078*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2883594060 + 3992435208*(n:ℝ) + 2210952384*(n:ℝ)^2 + 612165204*(n:ℝ)^3 + 84743344*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (55449992250 + 92066881380*(n:ℝ) + 63692191644*(n:ℝ)^2 + 23499562240*(n:ℝ)^3 + 4876946578*(n:ℝ)^4 + 539792820*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (28468231110 + 47059354593*(n:ℝ) + 32412528117*(n:ℝ)^2 + 11906148982*(n:ℝ)^3 + 2460056172*(n:ℝ)^4 + 271087992*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case13
