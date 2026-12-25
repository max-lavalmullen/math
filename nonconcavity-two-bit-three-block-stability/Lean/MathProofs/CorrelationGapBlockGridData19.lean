import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case19
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=82+21*n
def center (n:ℕ):ℕ:=27+7*n
def active (n:ℕ):ℕ:=70+18*n
def coeff (x:ℝ):Coeff:=⟨2714793958800 + 4866709267260*x + 3738932019006*x^2 + 1595796879978*x^3 + 408647874558*x^4 + 62785943514*x^5 + 5359118436*x^6 + 196036848*x^7,(-77248428840) + (-118693895852)*x + (-75988511721)*x^2 + (-25945274544)*x^3 + (-4982911381)*x^4 + (-510386058)*x^5 + (-21781872)*x^6,549509400 + 703586015*x + 360342066*x^2 + 92273811*x^3 + 11814292*x^4 + 605052*x^5,1468951440 + 1880919202*x + 963346467*x^2 + 246691725*x^3 + 31585400*x^4 + 1617588*x^5,44304480 + 45383169*x + 17432547*x^2 + 2975994*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1461240 + 1125012*x + 288708*x^2 + 24696*x^3,261384 + 201127*x + 51585*x^2 + 4410*x^3,25332096 + 26079092*x + 10067742*x^2 + 1727334*x^3 + 111132*x^4,105858720 + 108744276*x + 41889606*x^2 + 7171542*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=132913440 + 136149507*x + 52297641*x^2 + 8927982*x^3 + 571536*x^4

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
  · have P : 0 < (44304480 + 45383169*(n:ℝ) + 17432547*(n:ℝ)^2 + 2975994*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (549509400 + 703586015*(n:ℝ) + 360342066*(n:ℝ)^2 + 92273811*(n:ℝ)^3 + 11814292*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (369932640 + 473747172*(n:ℝ) + 242662335*(n:ℝ)^2 + 62144103*(n:ℝ)^3 + 7956816*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1064997120 + 1363722706*(n:ℝ) + 698484804*(n:ℝ)^2 + 178875648*(n:ℝ)^3 + 22903874*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (866622240 + 1113101367*(n:ℝ) + 571868007*(n:ℝ)^2 + 146900439*(n:ℝ)^3 + 18867597*(n:ℝ)^4 + 969318*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (232396560 + 294070663*(n:ℝ) + 148816125*(n:ℝ)^2 + 37647183*(n:ℝ)^3 + 4760987*(n:ℝ)^4 + 240786*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (75323999520 + 135015540216*(n:ℝ) + 103726177836*(n:ℝ)^2 + 44274234312*(n:ℝ)^3 + 11339531490*(n:ℝ)^4 + 1742689704*(n:ℝ)^5 + 148799574*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (43205589240 + 66389458952*(n:ℝ) + 42505201815*(n:ℝ)^2 + 14513722713*(n:ℝ)^3 + 2787617644*(n:ℝ)^4 + 285549558*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (44124174600 + 67800742460*(n:ℝ) + 43408728939*(n:ℝ)^2 + 14822261307*(n:ℝ)^3 + 2846888632*(n:ℝ)^4 + 291622716*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (9358818480 + 11869694874*(n:ℝ) + 6021002256*(n:ℝ)^2 + 1526926212*(n:ℝ)^3 + 193591650*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (7581425280 + 9635488779*(n:ℝ) + 4898049453*(n:ℝ)^2 + 1244826492*(n:ℝ)^3 + 158172294*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (5848336560 + 7446665853*(n:ℝ) + 3792529197*(n:ℝ)^2 + 965702766*(n:ℝ)^3 + 122943450*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5332179600 + 6702618285*(n:ℝ) + 3368858409*(n:ℝ)^2 + 846299160*(n:ℝ)^3 + 106258068*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5243570640 + 6611851947*(n:ℝ) + 3333993315*(n:ℝ)^2 + 840347172*(n:ℝ)^3 + 105877044*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5154961680 + 6521085609*(n:ℝ) + 3299128221*(n:ℝ)^2 + 834395184*(n:ℝ)^3 + 105496020*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5441499360 + 7012814418*(n:ℝ) + 3614894202*(n:ℝ)^2 + 931619430*(n:ℝ)^3 + 120038730*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6953065680 + 8974721499*(n:ℝ) + 4633251723*(n:ℝ)^2 + 1195863186*(n:ℝ)^3 + 154315014*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8420327520 + 10891245411*(n:ℝ) + 5634176697*(n:ℝ)^2 + 1457130948*(n:ℝ)^3 + 188400786*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4159552320 + 5303226096*(n:ℝ) + 2704441488*(n:ℝ)^2 + 689555034*(n:ℝ)^3 + 87905118*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2470768080 + 3159786339*(n:ℝ) + 1616353779*(n:ℝ)^2 + 413407302*(n:ℝ)^3 + 52866786*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1099018800 + 1407172030*(n:ℝ) + 720684132*(n:ℝ)^2 + 184547622*(n:ℝ)^3 + 23628584*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (272730480 + 345442279*(n:ℝ) + 174985515*(n:ℝ)^2 + 44312058*(n:ℝ)^3 + 5609618*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (773886960 + 990943668*(n:ℝ) + 507523998*(n:ℝ)^2 + 129960180*(n:ℝ)^3 + 16638342*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2374062240 + 3043617087*(n:ℝ) + 1560746613*(n:ℝ)^2 + 400155924*(n:ℝ)^3 + 51295650*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4202663520 + 5396349616*(n:ℝ) + 2771522196*(n:ℝ)^2 + 711687732*(n:ℝ)^3 + 91372064*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (87183352080 + 134237762214*(n:ℝ) + 86118973074*(n:ℝ)^2 + 29465646966*(n:ℝ)^3 + 5670873390*(n:ℝ)^4 + 582072372*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (44673684000 + 68504328475*(n:ℝ) + 43769071005*(n:ℝ)^2 + 14914535118*(n:ℝ)^3 + 2858702924*(n:ℝ)^4 + 292227768*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case19
