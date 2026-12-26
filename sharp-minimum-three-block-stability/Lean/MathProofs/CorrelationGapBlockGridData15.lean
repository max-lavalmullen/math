import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case15
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=78+21*n
def center (n:ℕ):ℕ:=26+7*n
def active (n:ℕ):ℕ:=66+18*n
def coeff (x:ℝ):Coeff:=⟨1820844634752 + 3455873688384*x + 2810957520384*x^2 + 1270183692960*x^3 + 344364569640*x^4 + 56015751204*x^5 + 5061951468*x^6 + 196036848*x^7,(-55094854464) + (-89561882592)*x + (-60661325088)*x^2 + (-21912259824)*x^3 + (-4452182532)*x^4 + (-482442534)*x^5 + (-21781872)*x^6,416762112 + 563978688*x + 305270784*x^2 + 82616352*x^3 + 11179056*x^4 + 605052*x^5,1111717152 + 1505141040*x + 815080968*x^2 + 220686228*x^3 + 29874516*x^4 + 1617588*x^5,35457552 + 38403144*x + 15596460*x^2 + 2814966*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1265472 + 1022112*x + 275184*x^2 + 24696*x^3,219024 + 178776*x + 48636*x^2 + 4410*x^3,18982080 + 21026304*x + 8727264*x^2 + 1608768*x^3 + 111132*x^4,85906080 + 92982240*x + 37738296*x^2 + 6807024*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=106372656 + 115209432*x + 46789380*x^2 + 8444898*x^3 + 571536*x^4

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
  · have P : 0 < (35457552 + 38403144*(n:ℝ) + 15596460*(n:ℝ)^2 + 2814966*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (416762112 + 563978688*(n:ℝ) + 305270784*(n:ℝ)^2 + 82616352*(n:ℝ)^3 + 11179056*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (278192928 + 377183664*(n:ℝ) + 204539400*(n:ℝ)^2 + 55453524*(n:ℝ)^3 + 7516404*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (820447680 + 1106955408*(n:ℝ) + 597367368*(n:ℝ)^2 + 161174076*(n:ℝ)^3 + 21741594*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (499017792 + 677238432*(n:ℝ) + 367619616*(n:ℝ)^2 + 99769488*(n:ℝ)^3 + 13537524*(n:ℝ)^4 + 734706*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (334506432 + 450718944*(n:ℝ) + 242921952*(n:ℝ)^2 + 65463216*(n:ℝ)^3 + 8820588*(n:ℝ)^4 + 475398*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (59026675968 + 109613919168*(n:ℝ) + 87228352224*(n:ℝ)^2 + 38559175200*(n:ℝ)^3 + 10225837440*(n:ℝ)^4 + 1626935436*(n:ℝ)^5 + 143786286*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (31619083392 + 51185178720*(n:ℝ) + 34522952256*(n:ℝ)^2 + 12417966288*(n:ℝ)^3 + 2512440504*(n:ℝ)^4 + 271094166*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (32375835648 + 52386744384*(n:ℝ) + 35317766016*(n:ℝ)^2 + 12698326368*(n:ℝ)^3 + 2568059424*(n:ℝ)^4 + 276977988*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (4457162736 + 5978802024*(n:ℝ) + 3207558924*(n:ℝ)^2 + 860299902*(n:ℝ)^3 + 115355898*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (3137624256 + 4218722352*(n:ℝ) + 2268725976*(n:ℝ)^2 + 609978516*(n:ℝ)^3 + 81993366*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (1853543328 + 2497045824*(n:ℝ) + 1345489488*(n:ℝ)^2 + 362472096*(n:ℝ)^3 + 48821346*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3958615440 + 5280239016*(n:ℝ) + 2816498844*(n:ℝ)^2 + 750964158*(n:ℝ)^3 + 100087596*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3887700336 + 5203432728*(n:ℝ) + 2785305924*(n:ℝ)^2 + 745334226*(n:ℝ)^3 + 99706572*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3816785232 + 5126626440*(n:ℝ) + 2754113004*(n:ℝ)^2 + 739704294*(n:ℝ)^3 + 99325548*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6461329680 + 8825030136*(n:ℝ) + 4820833188*(n:ℝ)^2 + 1316588490*(n:ℝ)^3 + 179763066*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7568122848 + 10354690944*(n:ℝ) + 5666087376*(n:ℝ)^2 + 1550020080*(n:ℝ)^3 + 211982526*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8639458464 + 11845948608*(n:ℝ) + 6495745104*(n:ℝ)^2 + 1780636704*(n:ℝ)^3 + 244011474*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (604919952 + 813772440*(n:ℝ) + 437849460*(n:ℝ)^2 + 117780642*(n:ℝ)^3 + 15839838*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (189820800 + 258456432*(n:ℝ) + 140751000*(n:ℝ)^2 + 38321892*(n:ℝ)^3 + 5216442*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (833524224 + 1127957376*(n:ℝ) + 610541568*(n:ℝ)^2 + 165232704*(n:ℝ)^3 + 22358112*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1856869248 + 2514371184*(n:ℝ) + 1361834136*(n:ℝ)^2 + 368787300*(n:ℝ)^3 + 49932666*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3034577520 + 4120838280*(n:ℝ) + 2238281244*(n:ℝ)^2 + 607848822*(n:ℝ)^3 + 82533150*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5045810016 + 6855262752*(n:ℝ) + 3725269920*(n:ℝ)^2 + 1012143048*(n:ℝ)^3 + 137491746*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7211405760 + 9809740512*(n:ℝ) + 5337413136*(n:ℝ)^2 + 1451944200*(n:ℝ)^3 + 197476272*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (63931223616 + 103666533360*(n:ℝ) + 70038164664*(n:ℝ)^2 + 25235478660*(n:ℝ)^3 + 5114377254*(n:ℝ)^4 + 552782916*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (32792597760 + 52950723072*(n:ℝ) + 35623036800*(n:ℝ)^2 + 12780942720*(n:ℝ)^3 + 2579238480*(n:ℝ)^4 + 277583040*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case15
