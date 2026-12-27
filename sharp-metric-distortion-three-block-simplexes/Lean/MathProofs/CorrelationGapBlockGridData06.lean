import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case06
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=90+21*n
def center (n:ℕ):ℕ:=30+7*n
def active (n:ℕ):ℕ:=76+18*n
def coeff (x:ℝ):Coeff:=⟨4953117600000 + 8148470400000*x + 5744937960000*x^2 + 2250146304000*x^3 + 528781402800*x^4 + 74555841024*x^5 + 5839875468*x^6 + 196036848*x^7,(-129687480000) + (-182787948000)*x + (-107342776800)*x^2 + (-33618935280)*x^3 + (-5922497308)*x^4 + (-556431750)*x^5 + (-21781872)*x^6,848880000 + 996408000*x + 467812800*x^2 + 109814880*x^3 + 12888568*x^4 + 605052*x^5,2265192000 + 2659910400*x + 1249306560*x^2 + 293373808*x^3 + 34444844*x^4 + 1617588*x^5,62564400 + 58794120*x + 20717604*x^2 + 3244374*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1944000 + 1360800*x + 317520*x^2 + 24696*x^3,334800 + 237240*x + 56028*x^2 + 4410*x^3,33048000 + 31881600*x + 11521440*x^2 + 1848672*x^3 + 111132*x^4,152366400 + 142902720*x + 50257824*x^2 + 7855344*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=187693200 + 176382360*x + 62152812*x^2 + 9733122*x^3 + 571536*x^4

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
  · have P : 0 < (62564400 + 58794120*(n:ℝ) + 20717604*(n:ℝ)^2 + 3244374*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (848880000 + 996408000*(n:ℝ) + 467812800*(n:ℝ)^2 + 109814880*(n:ℝ)^3 + 12888568*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (567432000 + 667094400*(n:ℝ) + 313680960*(n:ℝ)^2 + 73744048*(n:ℝ)^3 + 8667708*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1667844000 + 1952596800*(n:ℝ) + 914328720*(n:ℝ)^2 + 214059776*(n:ℝ)^3 + 25055954*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (1506600000 + 1770660000*(n:ℝ) + 832356000*(n:ℝ)^2 + 195627600*(n:ℝ)^3 + 22987860*(n:ℝ)^4 + 1080450*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (191160000 + 222156000*(n:ℝ) + 103269600*(n:ℝ)^2 + 24002160*(n:ℝ)^3 + 2789276*(n:ℝ)^4 + 129654*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (157172400000 + 253789200000*(n:ℝ) + 175603140000*(n:ℝ)^2 + 67492656000*(n:ℝ)^3 + 15562096200*(n:ℝ)^4 + 2152610376*(n:ℝ)^5 + 165395286*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (74179800000 + 104173020000*(n:ℝ) + 60952932000*(n:ℝ)^2 + 19020145200*(n:ℝ)^3 + 3338388620*(n:ℝ)^4 + 312492894*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (75926160000 + 106585416000*(n:ℝ) + 62341185600*(n:ℝ)^2 + 19446137760*(n:ℝ)^3 + 3411902536*(n:ℝ)^4 + 319257540*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (9025570800 + 10513230840*(n:ℝ) + 4897876428*(n:ℝ)^2 + 1140774138*(n:ℝ)^3 + 132834786*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (6363597600 + 7427760480*(n:ℝ) + 3467658816*(n:ℝ)^2 + 809372536*(n:ℝ)^3 + 94448382*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (3764188800 + 4401084240*(n:ℝ) + 2058158808*(n:ℝ)^2 + 481215308*(n:ℝ)^3 + 56252490*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7985919600 + 9256411080*(n:ℝ) + 4290652836*(n:ℝ)^2 + 994204806*(n:ℝ)^3 + 115159212*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7860790800 + 9138822840*(n:ℝ) + 4249217628*(n:ℝ)^2 + 987716058*(n:ℝ)^3 + 114778188*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (7735662000 + 9021234600*(n:ℝ) + 4207782420*(n:ℝ)^2 + 981227310*(n:ℝ)^3 + 114397164*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (13242949200 + 15668561160*(n:ℝ) + 7414706772*(n:ℝ)^2 + 1754242182*(n:ℝ)^3 + 207499026*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (15529536000 + 18401266800*(n:ℝ) + 8720618760*(n:ℝ)^2 + 2066177540*(n:ℝ)^3 + 244742358*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (17753558400 + 21075178320*(n:ℝ) + 10005813144*(n:ℝ)^2 + 2374868524*(n:ℝ)^3 + 281795178*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (1227344400 + 1433202120*(n:ℝ) + 669376404*(n:ℝ)^2 + 156302454*(n:ℝ)^3 + 18247110*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (388260000 + 458136000*(n:ℝ) + 216219600*(n:ℝ)^2 + 51019360*(n:ℝ)^3 + 6018866*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1697760000 + 1992816000*(n:ℝ) + 935625600*(n:ℝ)^2 + 219629760*(n:ℝ)^3 + 25777136*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (3783780000 + 4443768000*(n:ℝ) + 2087470800*(n:ℝ)^2 + 490278880*(n:ℝ)^3 + 57573138*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (6195495600 + 7294061880*(n:ℝ) + 3434817996*(n:ℝ)^2 + 808702986*(n:ℝ)^3 + 95197494*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (10304971200 + 12137171760*(n:ℝ) + 5717790792*(n:ℝ)^2 + 1346756852*(n:ℝ)^3 + 158598986*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (14740142400 + 17379623520*(n:ℝ) + 8196265584*(n:ℝ)^2 + 1932585704*(n:ℝ)^3 + 227828832*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (150184476000 + 211218235200*(n:ℝ) + 123768042480*(n:ℝ)^2 + 38678215744*(n:ℝ)^3 + 6798749118*(n:ℝ)^4 + 637342020*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (76775040000 + 107581824000*(n:ℝ) + 62808998400*(n:ℝ)^2 + 19555952640*(n:ℝ)^3 + 3424791104*(n:ℝ)^4 + 319862592*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case06
