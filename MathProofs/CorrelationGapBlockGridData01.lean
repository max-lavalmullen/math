import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case01
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=85+21*n
def center (n:ℕ):ℕ:=28+7*n
def active (n:ℕ):ℕ:=73+18*n
def coeff (x:ℝ):Coeff:=⟨3532107791520 + 6098291297952*x + 4512266628450*x^2 + 1854803661501*x^3 + 457447693143*x^4 + 67690106064*x^5 + 5564490372*x^6 + 196036848*x^7,(-96956990424) + (-143441533662)*x + (-88419784362)*x^2 + (-29067832360)*x^3 + (-5375121199)*x^4 + (-530093466)*x^5 + (-21781872)*x^6,665369208 + 819961758*x + 404182044*x^2 + 99614599*x^3 + 12275284*x^4 + 605052*x^5,1778653764 + 2192017785*x + 1080545622*x^2 + 266316743*x^3 + 32817848*x^4 + 1617588*x^5,51752124 + 50993331*x + 18841353*x^2 + 3093930*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1627920 + 1209012*x + 299292*x^2 + 24696*x^3,295252 + 218161*x + 53727*x^2 + 4410*x^3,30657800 + 30096050*x + 11077812*x^2 + 1812006*x^3 + 111132*x^4,122675400 + 121456770*x + 45093228*x^2 + 7440678*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=155256372 + 152979993*x + 56524059*x^2 + 9281790*x^3 + 571536*x^4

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
  · have P : 0 < (51752124 + 50993331*(n:ℝ) + 18841353*(n:ℝ)^2 + 3093930*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (665369208 + 819961758*(n:ℝ) + 404182044*(n:ℝ)^2 + 99614599*(n:ℝ)^3 + 12275284*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (447915348 + 552094269*(n:ℝ) + 272181534*(n:ℝ)^2 + 67087545*(n:ℝ)^3 + 8267280*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1289538360 + 1589286438*(n:ℝ) + 783465246*(n:ℝ)^2 + 193106522*(n:ℝ)^3 + 23797634*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (478455264 + 593787264*(n:ℝ) + 294764694*(n:ℝ)^2 + 73161921*(n:ℝ)^3 + 9079455*(n:ℝ)^4 + 450702*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (852283152 + 1046136252*(n:ℝ) + 513599394*(n:ℝ)^2 + 126067277*(n:ℝ)^3 + 15471113*(n:ℝ)^4 + 759402*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (98056133280 + 169255911888*(n:ℝ) + 125219315466*(n:ℝ)^2 + 51470949432*(n:ℝ)^3 + 12695238402*(n:ℝ)^4 + 1878919014*(n:ℝ)^5 + 154504350*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (54228579516 + 80231707107*(n:ℝ) + 49458966993*(n:ℝ)^2 + 16260548857*(n:ℝ)^3 + 3007047484*(n:ℝ)^4 + 296576322*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (55382181084 + 81937945683*(n:ℝ) + 50510594115*(n:ℝ)^2 + 16606275679*(n:ℝ)^3 + 3070988368*(n:ℝ)^4 + 302884092*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (11313043992 + 13813951254*(n:ℝ) + 6746383788*(n:ℝ)^2 + 1647207786*(n:ℝ)^3 + 201071010*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (9167860620 + 11217168447*(n:ℝ) + 5489426799*(n:ℝ)^2 + 1343102334*(n:ℝ)^3 + 164296902*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (7074429372 + 8671378971*(n:ℝ) + 4251311163*(n:ℝ)^2 + 1042090812*(n:ℝ)^3 + 127713306*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6435550116 + 7790348421*(n:ℝ) + 3770870967*(n:ℝ)^2 + 912316356*(n:ℝ)^3 + 110322324*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6332045868 + 7688361759*(n:ℝ) + 3733188261*(n:ℝ)^2 + 906128496*(n:ℝ)^3 + 109941300*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6228541620 + 7586375097*(n:ℝ) + 3695505555*(n:ℝ)^2 + 899940636*(n:ℝ)^3 + 109560276*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6596299008 + 8180274072*(n:ℝ) + 4057512582*(n:ℝ)^2 + 1006205172*(n:ℝ)^3 + 124752138*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8430969636 + 10471096893*(n:ℝ) + 5201421453*(n:ℝ)^2 + 1291747044*(n:ℝ)^3 + 160383174*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (10213888140 + 12710926383*(n:ℝ) + 6326488971*(n:ℝ)^2 + 1574194986*(n:ℝ)^3 + 195823698*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (5032750248 + 6176582826*(n:ℝ) + 3032036880*(n:ℝ)^2 + 744173220*(n:ℝ)^3 + 91320222*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2991071124 + 3681786681*(n:ℝ) + 1812762597*(n:ℝ)^2 + 446255628*(n:ℝ)^3 + 54927138*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1330738416 + 1639923516*(n:ℝ) + 808364088*(n:ℝ)^2 + 199229198*(n:ℝ)^3 + 24550568*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (329594292 + 401939649*(n:ℝ) + 196034421*(n:ℝ)^2 + 47797232*(n:ℝ)^3 + 5826002*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (937030752 + 1154825616*(n:ℝ) + 569261910*(n:ℝ)^2 + 140297766*(n:ℝ)^3 + 17287494*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2875205628 + 3547635099*(n:ℝ) + 1750853487*(n:ℝ)^2 + 432027498*(n:ℝ)^3 + 53299554*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5091222672 + 6291390900*(n:ℝ) + 3109638132*(n:ℝ)^2 + 768460532*(n:ℝ)^3 + 94947104*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (109474823808 + 162286604928*(n:ℝ) + 100237722984*(n:ℝ)^2 + 33019444836*(n:ℝ)^3 + 6118179102*(n:ℝ)^4 + 604595124*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (56047550292 + 82757907441*(n:ℝ) + 50914776159*(n:ℝ)^2 + 16705890278*(n:ℝ)^3 + 3083263652*(n:ℝ)^4 + 303489144*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case01
