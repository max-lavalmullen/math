import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case10
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=73+21*n
def center (n:ℕ):ℕ:=24+7*n
def active (n:ℕ):ℕ:=63+18*n
def coeff (x:ℝ):Coeff:=⟨1230524628480 + 2470040153280*x + 2124828316296*x^2 + 1015439352165*x^3 + 291150878193*x^4 + 50085969948*x^5 + 4786566372*x^6 + 196036848*x^7,(-39331858608) + (-67633712622)*x + (-48456712794)*x^2 + (-18515118048)*x^3 + (-3979280151)*x^4 + (-456104250)*x^5 + (-21781872)*x^6,314281296 + 450004338*x + 257725986*x^2 + 73799439*x^3 + 10565772*x^4 + 605052*x^5,840141162 + 1203013371*x + 689011302*x^2 + 197301195*x^3 + 28247520*x^4 + 1617588*x^5,28463022 + 32568543*x + 13973841*x^2 + 2664522*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1030176 + 891156*x + 256956*x^2 + 24696*x^3,189306 + 162237*x + 46335*x^2 + 4410*x^3,17336916 + 19635366*x + 8335836*x^2 + 1572102*x^3 + 111132*x^4,66832668 + 77016870*x + 33282396*x^2 + 6392358*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=85389066 + 97705629*x + 41921523*x^2 + 7993566*x^3 + 571536*x^4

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
  · have P : 0 < (28463022 + 32568543*(n:ℝ) + 13973841*(n:ℝ)^2 + 2664522*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (314281296 + 450004338*(n:ℝ) + 257725986*(n:ℝ)^2 + 73799439*(n:ℝ)^3 + 10565772*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (211578570 + 303004695*(n:ℝ) + 173559330*(n:ℝ)^2 + 49702317*(n:ℝ)^3 + 7115976*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (609096852 + 872205054*(n:ℝ) + 499566522*(n:ℝ)^2 + 143060694*(n:ℝ)^3 + 20483274*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (46696608 + 69043716*(n:ℝ) + 40808376*(n:ℝ)^2 + 12052677*(n:ℝ)^3 + 1778847*(n:ℝ)^4 + 104958*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (581865984 + 830964960*(n:ℝ) + 474643596*(n:ℝ)^2 + 135546201*(n:ℝ)^3 + 19352697*(n:ℝ)^4 + 1105146*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (34103976480 + 68469671844*(n:ℝ) + 58913448510*(n:ℝ)^2 + 28161762552*(n:ℝ)^3 + 8077186950*(n:ℝ)^4 + 1390008186*(n:ℝ)^5 + 132895350*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (21998446218 + 37829227863*(n:ℝ) + 27104393043*(n:ℝ)^2 + 10357106529*(n:ℝ)^3 + 2226113904*(n:ℝ)^4 + 255177594*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (22465623978 + 38632774971*(n:ℝ) + 27680269197*(n:ℝ)^2 + 10577221095*(n:ℝ)^3 + 2273439672*(n:ℝ)^4 + 260604540*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (5383874412 + 7627176522*(n:ℝ) + 4321462572*(n:ℝ)^2 + 1224066942*(n:ℝ)^3 + 173335050*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (4355865486 + 6185207847*(n:ℝ) + 3512770443*(n:ℝ)^2 + 997402938*(n:ℝ)^3 + 141584814*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (3356319582 + 4775807715*(n:ℝ) + 2718052155*(n:ℝ)^2 + 773403456*(n:ℝ)^3 + 110025090*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3084026778 + 4325906025*(n:ℝ) + 2426076387*(n:ℝ)^2 + 679992012*(n:ℝ)^3 + 95250708*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3027100734 + 4260768939*(n:ℝ) + 2398128705*(n:ℝ)^2 + 674662968*(n:ℝ)^3 + 94869684*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2970174690 + 4195631853*(n:ℝ) + 2370181023*(n:ℝ)^2 + 669333924*(n:ℝ)^3 + 94488660*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3099704328 + 4471190892*(n:ℝ) + 2579472882*(n:ℝ)^2 + 743967000*(n:ℝ)^3 + 107273250*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3956935122 + 5717748309*(n:ℝ) + 3304321965*(n:ℝ)^2 + 954643872*(n:ℝ)^3 + 137880414*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4785702894 + 6931737183*(n:ℝ) + 4015197207*(n:ℝ)^2 + 1162656222*(n:ℝ)^3 + 168297066*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (2385236700 + 3398976126*(n:ℝ) + 1937307708*(n:ℝ)^2 + 552068496*(n:ℝ)^3 + 78655878*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1414153818 + 2022144537*(n:ℝ) + 1156563261*(n:ℝ)^2 + 330733536*(n:ℝ)^3 + 47286666*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (628562592 + 900008676*(n:ℝ) + 515451972*(n:ℝ)^2 + 147598878*(n:ℝ)^3 + 21131544*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (157028634 + 222127185*(n:ℝ) + 125659317*(n:ℝ)^2 + 35535780*(n:ℝ)^3 + 5023578*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (442622880 + 633813012*(n:ℝ) + 363004110*(n:ℝ)^2 + 103942818*(n:ℝ)^3 + 14880222*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1356779718 + 1945507515*(n:ℝ) + 1115800875*(n:ℝ)^2 + 319948734*(n:ℝ)^3 + 45868410*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2399502168 + 3446760660*(n:ℝ) + 1980283116*(n:ℝ)^2 + 568825908*(n:ℝ)^3 + 81689664*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (44322151104 + 76393344888*(n:ℝ) + 54860971872*(n:ℝ)^2 + 21011381496*(n:ℝ)^3 + 4526396070*(n:ℝ)^4 + 520036020*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (22779905274 + 39082779309*(n:ℝ) + 27937995183*(n:ℝ)^2 + 10651020534*(n:ℝ)^3 + 2284005444*(n:ℝ)^4 + 261209592*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case10
