import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case03
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=87+21*n
def center (n:ℕ):ℕ:=29+7*n
def active (n:ℕ):ℕ:=74+18*n
def coeff (x:ℝ):Coeff:=⟨3961523317860 + 6728313228768*x + 4897408853556*x^2 + 1980373142160*x^3 + 480476335500*x^4 + 69942529440*x^5 + 5656285404*x^6 + 196036848*x^7,(-107338379122) + (-156127207838)*x + (-94620361668)*x^2 + (-30583211036)*x^3 + (-5560295482)*x^4 + (-539144550)*x^5 + (-21781872)*x^6,727084868 + 880247788*x + 426265896*x^2 + 103210072*x^3 + 12494804*x^4 + 605052*x^5,1939998616 + 2349656444*x + 1138301736*x^2 + 275721488*x^3 + 33392128*x^4 + 1617588*x^5,55440402 + 53694834*x + 19500918*x^2 + 3147606*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1756008 + 1271592*x + 306936*x^2 + 24696*x^3,307806 + 224286*x + 54474*x^2 + 4410*x^3,30730140 + 30154896*x + 11093544*x^2 + 1813392*x^3 + 111132*x^4,133527252 + 129433728*x + 47047800*x^2 + 7600320*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=166321206 + 161084502*x + 58502754*x^2 + 9442818*x^3 + 571536*x^4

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
  · have P : 0 < (55440402 + 53694834*(n:ℝ) + 19500918*(n:ℝ)^2 + 3147606*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (727084868 + 880247788*(n:ℝ) + 426265896*(n:ℝ)^2 + 103210072*(n:ℝ)^3 + 12494804*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (485828880 + 589160868*(n:ℝ) + 285769944*(n:ℝ)^2 + 69301344*(n:ℝ)^3 + 8402520*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1429146622 + 1725546980*(n:ℝ) + 833337852*(n:ℝ)^2 + 201219368*(n:ℝ)^3 + 24292534*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (456903526 + 555727754*(n:ℝ) + 270354588*(n:ℝ)^2 + 65758196*(n:ℝ)^3 + 7996702*(n:ℝ)^4 + 388962*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (997266210 + 1204767822*(n:ℝ) + 582177204*(n:ℝ)^2 + 140661948*(n:ℝ)^3 + 16992906*(n:ℝ)^4 + 821142*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (126389700138 + 210503800344*(n:ℝ) + 150242434806*(n:ℝ)^2 + 59568080460*(n:ℝ)^3 + 14169231510*(n:ℝ)^4 + 2022042624*(n:ℝ)^5 + 160295562*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (61441500470 + 89032873726*(n:ℝ) + 53754674688*(n:ℝ)^2 + 17308894876*(n:ℝ)^3 + 3134970902*(n:ℝ)^4 + 302820294*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (62894255644 + 91101792596*(n:ℝ) + 54982205016*(n:ℝ)^2 + 17697285032*(n:ℝ)^3 + 3204086284*(n:ℝ)^4 + 309379140*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (7740634644 + 9297161562*(n:ℝ) + 4466303286*(n:ℝ)^2 + 1072704066*(n:ℝ)^3 + 128808750*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (5455689786 + 6566734596*(n:ℝ) + 3161446188*(n:ℝ)^2 + 760972128*(n:ℝ)^3 + 91579530*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (3226185330 + 3890002464*(n:ℝ) + 1876090008*(n:ℝ)^2 + 452387796*(n:ℝ)^3 + 54540822*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6854834574 + 8191280898*(n:ℝ) + 3914571294*(n:ℝ)^2 + 935195814*(n:ℝ)^3 + 111687660*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6743953770 + 8083891230*(n:ℝ) + 3875569458*(n:ℝ)^2 + 928900602*(n:ℝ)^3 + 111306636*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6633072966 + 7976501562*(n:ℝ) + 3836567622*(n:ℝ)^2 + 922605390*(n:ℝ)^3 + 110925612*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (11326978224 + 13826920614*(n:ℝ) + 6750885810*(n:ℝ)^2 + 1647898014*(n:ℝ)^3 + 201110406*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (13279280670 + 16235178576*(n:ℝ) + 7938737400*(n:ℝ)^2 + 1940744316*(n:ℝ)^3 + 237196554*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (15176142714 + 18589741704*(n:ℝ) + 9107088072*(n:ℝ)^2 + 2230443012*(n:ℝ)^3 + 273092190*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (1052121276 + 1266965166*(n:ℝ) + 610234746*(n:ℝ)^2 + 146951070*(n:ℝ)^3 + 17692626*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (332226958 + 404423444*(n:ℝ) + 196911276*(n:ℝ)^2 + 47934488*(n:ℝ)^3 + 5834038*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1454169736 + 1760495576*(n:ℝ) + 852531792*(n:ℝ)^2 + 206420144*(n:ℝ)^3 + 24989608*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3240566430 + 3925414596*(n:ℝ) + 1901974860*(n:ℝ)^2 + 460774776*(n:ℝ)^3 + 55813254*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5303749680 + 6441062226*(n:ℝ) + 3128828286*(n:ℝ)^2 + 759916290*(n:ℝ)^3 + 92280426*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8821102666 + 10717205432*(n:ℝ) + 5208213504*(n:ℝ)^2 + 1265477948*(n:ℝ)^3 + 153737206*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (12615242208 + 15344077248*(n:ℝ) + 7465009080*(n:ℝ)^2 + 1815826488*(n:ℝ)^3 + 220837512*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (124359364666 + 180478038212*(n:ℝ) + 109131072180*(n:ℝ)^2 + 35193350696*(n:ℝ)^3 + 6383880034*(n:ℝ)^4 + 617585220*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (63621340512 + 91982040384*(n:ℝ) + 55408470912*(n:ℝ)^2 + 17800495104*(n:ℝ)^3 + 3216581088*(n:ℝ)^4 + 309984192*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case03
