import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case09
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=72+21*n
def center (n:ℕ):ℕ:=24+7*n
def active (n:ℕ):ℕ:=61+18*n
def coeff (x:ℝ):Coeff:=⟨1040412377088 + 2139021582336*x + 1884672976896*x^2 + 922512810240*x^3 + 270924469200*x^4 + 47737929834*x^5 + 4672989468*x^6 + 196036848*x^7,(-34137096192) + (-60101443584)*x + (-44087984640)*x^2 + (-17248156800)*x^3 + (-3795562540)*x^4 + (-445447926)*x^5 + (-21781872)*x^6,280018944 + 410296320*x + 240468480*x^2 + 70465920*x^3 + 10324300*x^4 + 605052*x^5,746800128 + 1094822784*x + 641984688*x^2 + 188216266*x^3 + 27589352*x^4 + 1617588*x^5,25816320 + 30269376*x + 13308084*x^2 + 2600262*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![995328 + 870912*x + 254016*x^2 + 24696*x^3,172800 + 152640*x + 44940*x^2 + 4410*x^3,13934592 + 16671744*x + 7475328*x^2 + 1488816*x^3 + 111132*x^4,62346240 + 73112832*x + 32149968*x^2 + 6282864*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=77448960 + 90808128*x + 39924252*x^2 + 7800786*x^3 + 571536*x^4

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
  · have P : 0 < (25816320 + 30269376*(n:ℝ) + 13308084*(n:ℝ)^2 + 2600262*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (280018944 + 410296320*(n:ℝ) + 240468480*(n:ℝ)^2 + 70465920*(n:ℝ)^3 + 10324300*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (186762240 + 274230144*(n:ℝ) + 161047728*(n:ℝ)^2 + 47284426*(n:ℝ)^3 + 6940752*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (551937024 + 806122368*(n:ℝ) + 470917296*(n:ℝ)^2 + 137540522*(n:ℝ)^3 + 20084414*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (254803968 + 374906880*(n:ℝ) + 220631040*(n:ℝ)^2 + 64915200*(n:ℝ)^3 + 9549120*(n:ℝ)^4 + 561834*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (305233920 + 445685760*(n:ℝ) + 260305920*(n:ℝ)^2 + 76016640*(n:ℝ)^3 + 11099480*(n:ℝ)^4 + 648270*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (34159656960 + 68592033792*(n:ℝ) + 59020793856*(n:ℝ)^2 + 28210533120*(n:ℝ)^3 + 8089386480*(n:ℝ)^4 + 1391609310*(n:ℝ)^5 + 132981786*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (19632513024 + 34408599552*(n:ℝ) + 25126191360*(n:ℝ)^2 + 9785092800*(n:ℝ)^3 + 2143412390*(n:ℝ)^4 + 250394802*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (20106952704 + 35222888448*(n:ℝ) + 25708423680*(n:ℝ)^2 + 10007088000*(n:ℝ)^3 + 2191016380*(n:ℝ)^4 + 255838212*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (3005703936 + 4362455232*(n:ℝ) + 2532312828*(n:ℝ)^2 + 734877864*(n:ℝ)^3 + 106616454*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (2113800192 + 3075767424*(n:ℝ) + 1790041536*(n:ℝ)^2 + 520838458*(n:ℝ)^3 + 75765858*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (1247712768 + 1819348992*(n:ℝ) + 1061078328*(n:ℝ)^2 + 309399314*(n:ℝ)^3 + 45105774*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (2675711232 + 3860063424*(n:ℝ) + 2226813876*(n:ℝ)^2 + 642118218*(n:ℝ)^3 + 92551788*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2624078592 + 3799524672*(n:ℝ) + 2200197708*(n:ℝ)^2 + 636917694*(n:ℝ)^3 + 92170764*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2572445952 + 3738985920*(n:ℝ) + 2173581540*(n:ℝ)^2 + 631717170*(n:ℝ)^3 + 91789740*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4324389120 + 6400461888*(n:ℝ) + 3788810532*(n:ℝ)^2 + 1121269716*(n:ℝ)^3 + 165895086*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5061394944 + 7505533440*(n:ℝ) + 4451233320*(n:ℝ)^2 + 1319707550*(n:ℝ)^3 + 195602610*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (5772584448 + 8580335616*(n:ℝ) + 5100348024*(n:ℝ)^2 + 1515545122*(n:ℝ)^3 + 225119622*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (407441664 + 593199936*(n:ℝ) + 345423204*(n:ℝ)^2 + 100560432*(n:ℝ)^3 + 14636202*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (127208448 + 187643520*(n:ℝ) + 110705040*(n:ℝ)^2 + 32653390*(n:ℝ)^3 + 4815230*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (560037888 + 820592640*(n:ℝ) + 480936960*(n:ℝ)^2 + 140931840*(n:ℝ)^3 + 20648600*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1247284224 + 1828828800*(n:ℝ) + 1072578960*(n:ℝ)^2 + 314517070*(n:ℝ)^3 + 46112430*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (2035922688 + 2994439104*(n:ℝ) + 1761617916*(n:ℝ)^2 + 518155428*(n:ℝ)^3 + 76200978*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3384599040 + 4980642048*(n:ℝ) + 2931593832*(n:ℝ)^2 + 862725626*(n:ℝ)^3 + 126938126*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4834667520 + 7124219136*(n:ℝ) + 4198966704*(n:ℝ)^2 + 1237348952*(n:ℝ)^3 + 182299992*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (39661968384 + 69639654528*(n:ℝ) + 50945930064*(n:ℝ)^2 + 19876635478*(n:ℝ)^3 + 4361948346*(n:ℝ)^4 + 510503364*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (20386971648 + 35633184768*(n:ℝ) + 25948892160*(n:ℝ)^2 + 10077553920*(n:ℝ)^3 + 2201340680*(n:ℝ)^4 + 256443264*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case09
