import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case08
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=92+21*n
def center (n:ℕ):ℕ:=30+7*n
def active (n:ℕ):ℕ:=78+18*n
def coeff (x:ℝ):Coeff:=⟨5909001191808 + 9478225963344*x + 6515744738724*x^2 + 2488452924888*x^3 + 570225946878*x^4 + 78400125342*x^5 + 5988458952*x^6 + 196036848*x^7,(-150556988464) + (-206975824064)*x + (-118556745654)*x^2 + (-36218538720)*x^3 + (-6223826385)*x^4 + (-570403512)*x^5 + (-21781872)*x^6,958981576 + 1098470388*x + 503292468*x^2 + 115296657*x^3 + 13206186*x^4 + 605052*x^5,2561465868 + 2934613068*x + 1344821973*x^2 + 308134659*x^3 + 35300286*x^4 + 1617588*x^5,69021834 + 63286245*x + 21759255*x^2 + 3324888*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![2053808 + 1411620*x + 323400*x^2 + 24696*x^3,362110 + 249951*x + 57507*x^2 + 4410*x^3,37874928 + 35275500*x + 12316770*x^2 + 1910790*x^3 + 111132*x^4,166774656 + 152921664*x + 52580088*x^2 + 8034768*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=207065502 + 189858735*x + 65277765*x^2 + 9974664*x^3 + 571536*x^4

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
  · have P : 0 < (69021834 + 63286245*(n:ℝ) + 21759255*(n:ℝ)^2 + 3324888*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (958981576 + 1098470388*(n:ℝ) + 503292468*(n:ℝ)^2 + 115296657*(n:ℝ)^3 + 13206186*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (643502716 + 737672292*(n:ℝ) + 338237037*(n:ℝ)^2 + 77541345*(n:ℝ)^3 + 8887914*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1870579708 + 2140239210*(n:ℝ) + 979455696*(n:ℝ)^2 + 224106078*(n:ℝ)^3 + 25637094*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (1914844184 + 2189577188*(n:ℝ) + 1001479146*(n:ℝ)^2 + 229028037*(n:ℝ)^3 + 26187903*(n:ℝ)^4 + 1197756*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (3118968 + 7363588*(n:ℝ) + 5105790*(n:ℝ)^2 + 1565277*(n:ℝ)^3 + 224469*(n:ℝ)^4 + 12348*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (174578312384 + 277711565408*(n:ℝ) + 189299736612*(n:ℝ)^2 + 71674146222*(n:ℝ)^3 + 16280025678*(n:ℝ)^4 + 2218336722*(n:ℝ)^5 + 167901930*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (85097871392 + 116799361420*(n:ℝ) + 66793750290*(n:ℝ)^2 + 20371111341*(n:ℝ)^3 + 3494627766*(n:ℝ)^4 + 319720590*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (86995461744 + 119384819768*(n:ℝ) + 68261197152*(n:ℝ)^2 + 20815217451*(n:ℝ)^3 + 3570212520*(n:ℝ)^4 + 326579904*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (17880661926 + 20259122931*(n:ℝ) + 9180311697*(n:ℝ)^2 + 2079712908*(n:ℝ)^3 + 235536336*(n:ℝ)^4 + 10668672*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (14774011576 + 16766577660*(n:ℝ) + 7610367780*(n:ℝ)^2 + 1726998462*(n:ℝ)^3 + 195931008*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (11736383060 + 13337318634*(n:ℝ) + 6062183118*(n:ℝ)^2 + 1377608904*(n:ℝ)^3 + 156516192*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (9319951050 + 10477635813*(n:ℝ) + 4709831751*(n:ℝ)^2 + 1058143338*(n:ℝ)^3 + 118815984*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (9181907382 + 10351063323*(n:ℝ) + 4666313241*(n:ℝ)^2 + 1051493562*(n:ℝ)^3 + 118434960*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (9043863714 + 10224490833*(n:ℝ) + 4622794731*(n:ℝ)^2 + 1044843786*(n:ℝ)^3 + 118053936*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (8215601706 + 9465055893*(n:ℝ) + 4361683671*(n:ℝ)^2 + 1004945130*(n:ℝ)^3 + 115767792*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (10908121052 + 12577883694*(n:ℝ) + 5801072058*(n:ℝ)^2 + 1337710248*(n:ℝ)^3 + 154230048*(n:ℝ)^4 + 7112448*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (13531618564 + 15627425250*(n:ℝ) + 7218701190*(n:ℝ)^2 + 1667150478*(n:ℝ)^3 + 192501792*(n:ℝ)^4 + 8890560*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (9258587226 + 10524218733*(n:ℝ) + 4784798319*(n:ℝ)^2 + 1087617468*(n:ℝ)^3 + 123602598*(n:ℝ)^4 + 5618340*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5799169696 + 6605373072*(n:ℝ) + 3009332304*(n:ℝ)^2 + 685479564*(n:ℝ)^3 + 78067584*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2899584848 + 3302686536*(n:ℝ) + 1504666152*(n:ℝ)^2 + 342739782*(n:ℝ)^3 + 39033792*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (490810848 + 552872880*(n:ℝ) + 249040608*(n:ℝ)^2 + 56073234*(n:ℝ)^3 + 6310710*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (421789014 + 489586635*(n:ℝ) + 227281353*(n:ℝ)^2 + 52748346*(n:ℝ)^3 + 6120198*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2761541180 + 3176114046*(n:ℝ) + 1461147642*(n:ℝ)^2 + 336090006*(n:ℝ)^3 + 38652768*(n:ℝ)^4 + 1778112*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5523082360 + 6352228092*(n:ℝ) + 2922295284*(n:ℝ)^2 + 672180012*(n:ℝ)^3 + 77305536*(n:ℝ)^4 + 3556224*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (172120343780 + 236629400326*(n:ℝ) + 135542938608*(n:ℝ)^2 + 41406328824*(n:ℝ)^3 + 7114787946*(n:ℝ)^4 + 651986748*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (87954443320 + 120483290156*(n:ℝ) + 68764489620*(n:ℝ)^2 + 20930514108*(n:ℝ)^3 + 3583418706*(n:ℝ)^4 + 327184956*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
  simp [weights,raw,counts,center,size,active,mass,Fin.sum_univ_succ,Nat.cast_sub (show 1≤30+7*n from by omega)] <;> push_cast <;> ring

#print axioms cert
#print axioms zeros
#print axioms moments
end
end MathProofs.CorrelationGapBlockGridReduction.Case08
