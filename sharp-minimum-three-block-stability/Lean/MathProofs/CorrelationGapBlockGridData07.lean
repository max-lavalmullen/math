import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case07
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=91+21*n
def center (n:ℕ):ℕ:=30+7*n
def active (n:ℕ):ℕ:=78+18*n
def coeff (x:ℝ):Coeff:=⟨5668677869400 + 9147452670720*x + 6326054923734*x^2 + 2430437082570*x^3 + 560245224294*x^4 + 77484397662*x^5 + 5953452372*x^6 + 196036848*x^7,(-145345147740) + (-200995955316)*x + (-115812380919)*x^2 + (-35588812560)*x^3 + (-6151579119)*x^4 + (-567088074)*x^5 + (-21781872)*x^6,931663980 + 1073361612*x + 494638305*x^2 + 113971011*x^3 + 13130040*x^4 + 605052*x^5,2490537036 + 2869454817*x + 1322376402*x^2 + 304698345*x^3 + 35103012*x^4 + 1617588*x^5,67687308 + 62365041*x + 21547305*x^2 + 3308634*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1998360 + 1386084*x + 320460*x^2 + 24696*x^3,360516 + 249219*x + 57423*x^2 + 4410*x^3,39635232 + 36485358*x + 12593952*x^2 + 1931958*x^3 + 111132*x^4,161067816 + 148974462*x + 51670080*x^2 + 7964838*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=203061924 + 187095123*x + 64641915*x^2 + 9925902*x^3 + 571536*x^4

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
  · have P : 0 < (67687308 + 62365041*(n:ℝ) + 21547305*(n:ℝ)^2 + 3308634*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (931663980 + 1073361612*(n:ℝ) + 494638305*(n:ℝ)^2 + 113971011*(n:ℝ)^3 + 13130040*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (627209076 + 722731593*(n:ℝ) + 333099792*(n:ℝ)^2 + 76756323*(n:ℝ)^3 + 8842932*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1805680032 + 2080474158*(n:ℝ) + 958817604*(n:ℝ)^2 + 220938732*(n:ℝ)^3 + 25454814*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (937230840 + 1085002176*(n:ℝ) + 502425612*(n:ℝ)^2 + 116326875*(n:ℝ)^3 + 13466523*(n:ℝ)^4 + 623574*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (926097120 + 1061721048*(n:ℝ) + 486850998*(n:ℝ)^2 + 111615147*(n:ℝ)^3 + 12793557*(n:ℝ)^4 + 586530*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (157378843440 + 253899874956*(n:ℝ) + 175564898418*(n:ℝ)^2 + 67449155004*(n:ℝ)^3 + 15549018492*(n:ℝ)^4 + 2150885772*(n:ℝ)^5 + 165308850*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (81293722536 + 112425710787*(n:ℝ) + 64782422820*(n:ℝ)^2 + 19908641277*(n:ℝ)^3 + 3441460218*(n:ℝ)^4 + 317275686*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (83023160376 + 114816718263*(n:ℝ) + 66159936462*(n:ℝ)^2 + 20331953019*(n:ℝ)^3 + 3514641228*(n:ℝ)^4 + 324023868*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (15793039080 + 18039126510*(n:ℝ) + 8241108480*(n:ℝ)^2 + 1882286280*(n:ℝ)^3 + 214938990*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (12806813604 + 14655923301*(n:ℝ) + 6708386025*(n:ℝ)^2 + 1535201976*(n:ℝ)^3 + 175652946*(n:ℝ)^4 + 8038548*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (9888275436 + 11335085133*(n:ℝ) + 5197210875*(n:ℝ)^2 + 1191426306*(n:ℝ)^3 + 136557414*(n:ℝ)^4 + 6260436*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (8958676428 + 10149609627*(n:ℝ) + 4598167365*(n:ℝ)^2 + 1041252912*(n:ℝ)^3 + 117858132*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8823301812 + 10024879545*(n:ℝ) + 4555072755*(n:ℝ)^2 + 1034635644*(n:ℝ)^3 + 117477108*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8687927196 + 9900149463*(n:ℝ) + 4511978145*(n:ℝ)^2 + 1028018376*(n:ℝ)^3 + 117096084*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (9255432888 + 10725846264*(n:ℝ) + 4971616380*(n:ℝ)^2 + 1152139338*(n:ℝ)^3 + 133491582*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (11835534516 + 13734859227*(n:ℝ) + 6375055005*(n:ℝ)^2 + 1479371838*(n:ℝ)^3 + 171634554*(n:ℝ)^4 + 7964460*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (14347948836 + 16681507149*(n:ℝ) + 7756946325*(n:ℝ)^2 + 1803295704*(n:ℝ)^3 + 209587014*(n:ℝ)^4 + 9742572*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7037424576 + 8076612006*(n:ℝ) + 3707583030*(n:ℝ)^2 + 850959270*(n:ℝ)^3 + 97652394*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4186573716 + 4818138879*(n:ℝ) + 2217955185*(n:ℝ)^2 + 510492234*(n:ℝ)^3 + 58747374*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1863327960 + 2146723224*(n:ℝ) + 989276610*(n:ℝ)^2 + 227942022*(n:ℝ)^3 + 26260080*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (459917796 + 524692431*(n:ℝ) + 239401965*(n:ℝ)^2 + 54608190*(n:ℝ)^3 + 6227214*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (1312066080 + 1511712252*(n:ℝ) + 696658590*(n:ℝ)^2 + 160515936*(n:ℝ)^3 + 18491130*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4027542324 + 4645455297*(n:ℝ) + 2143191825*(n:ℝ)^2 + 494365704*(n:ℝ)^3 + 57015126*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7135249056 + 8241525732*(n:ℝ) + 3807579720*(n:ℝ)^2 + 879515028*(n:ℝ)^3 + 101575824*(n:ℝ)^4 + 4692240*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (164240640720 + 227552962368*(n:ℝ) + 131361055320*(n:ℝ)^2 + 40442967306*(n:ℝ)^3 + 7003827642*(n:ℝ)^4 + 646874676*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (83954824356 + 115890079875*(n:ℝ) + 66654574767*(n:ℝ)^2 + 20445924030*(n:ℝ)^3 + 3527771268*(n:ℝ)^4 + 324628920*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case07
