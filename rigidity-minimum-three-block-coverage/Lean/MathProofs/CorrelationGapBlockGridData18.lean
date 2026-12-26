import MathProofs.CorrelationGapBlockGridCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.Case18
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def size (n:ℕ):ℕ:=81+21*n
def center (n:ℕ):ℕ:=27+7*n
def active (n:ℕ):ℕ:=69+18*n
def coeff (x:ℝ):Coeff:=⟨2405881236690 + 4387924458414*x + 3429733146768*x^2 + 1489299629580*x^3 + 388014718770*x^4 + 60653900790*x^5 + 5267323404*x^6 + 196036848*x^7,(-70070495850) + (-109427599134)*x + (-71203567428)*x^2 + (-24709835052)*x^3 + (-4823418978)*x^4 + (-502149942)*x^5 + (-21781872)*x^6,510183360 + 663002172*x + 344636208*x^2 + 89572392*x^3 + 11640048*x^4 + 605052*x^5,1361079450 + 1769567310*x + 920242458*x^2 + 239275974*x^3 + 31106964*x^4 + 1617588*x^5,41793570 + 43440138*x + 16931358*x^2 + 2932902*x^3 + 190512*x^4⟩
def weights (x:ℝ):Fin 4→ℝ:=![1417176 + 1102248*x + 285768*x^2 + 24696*x^3,249318 + 194886*x + 50778*x^2 + 4410*x^3,23383404 + 24564384*x + 9675288*x^2 + 1693440*x^3 + 111132*x^4,100330812 + 104458896*x + 40782240*x^2 + 7076160*x^3 + 460404*x^4]
def mass (x:ℝ):ℝ:=125380710 + 130320414*x + 50794074*x^2 + 8798706*x^3 + 571536*x^4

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
  · have P : 0 < (41793570 + 43440138*(n:ℝ) + 16931358*(n:ℝ)^2 + 2932902*(n:ℝ)^3 + 190512*(n:ℝ)^4:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · have P : 0 ≤ (510183360 + 663002172*(n:ℝ) + 344636208*(n:ℝ)^2 + 89572392*(n:ℝ)^3 + 11640048*(n:ℝ)^4 + 605052*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_pos.mp
    have P : 0 < (340712730 + 443562966*(n:ℝ) + 230970042*(n:ℝ)^2 + 60131190*(n:ℝ)^3 + 7826868*(n:ℝ)^4 + 407484*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff] <;> push_cast <;> ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (1003833000 + 1300744494*(n:ℝ) + 674168022*(n:ℝ)^2 + 174702822*(n:ℝ)^3 + 22635354*(n:ℝ)^4 + 1173060*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,active,Coeff.R,poly];push_cast;ring
  · have P : 0 ≤ (175375530 + 229700610*(n:ℝ) + 120328740*(n:ℝ)^2 + 31513860*(n:ℝ)^3 + 4126290*(n:ℝ)^4 + 216090*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (844991190 + 1096303734*(n:ℝ) + 568943676*(n:ℝ)^2 + 147630924*(n:ℝ)^3 + 19153806*(n:ℝ)^4 + 994014*(n:ℝ)^5:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,active,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (77484097800 + 138409556922*(n:ℝ) + 105947014878*(n:ℝ)^2 + 45048875760*(n:ℝ)^3 + 11491445700*(n:ℝ)^4 + 1758571290*(n:ℝ)^5 + 149491062*(n:ℝ)^6 + 5445468*(n:ℝ)^7:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size,Coeff.R,poly] <;> push_cast <;> ring
  · have P : 0 ≤ (40176939600 + 62490021426*(n:ℝ) + 40496985180*(n:ℝ)^2 + 13996610460*(n:ℝ)^3 + 2721040560*(n:ℝ)^4 + 282120930*(n:ℝ)^5 + 12187476*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · simp [coeff,size,Coeff.R,poly];push_cast;ring
  · apply neg_nonneg.mp
    have P : 0 ≤ (41133533400 + 63950775588*(n:ℝ) + 41426258976*(n:ℝ)^2 + 14311846584*(n:ℝ)^3 + 2781182376*(n:ℝ)^4 + 288239364*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
    convert P using 1 <;> simp [coeff,size] <;> push_cast <;> ring
  · intro v;fin_cases v
    · apply neg_nonneg.mp
      have P : 0 ≤ (5447532690 + 7019251344*(n:ℝ) + 3617470188*(n:ℝ)^2 + 932077692*(n:ℝ)^3 + 120069306*(n:ℝ)^4 + 6186348*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (3836479140 + 4954669398*(n:ℝ) + 2559374046*(n:ℝ)^2 + 660997974*(n:ℝ)^3 + 85352022*(n:ℝ)^4 + 4408236*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · apply neg_nonneg.mp
      have P : 0 ≤ (2267219160 + 2933527590*(n:ℝ) + 1518209262*(n:ℝ)^2 + 392851158*(n:ℝ)^3 + 50825250*(n:ℝ)^4 + 2630124*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (4833160650 + 6193745838*(n:ℝ) + 3174288426*(n:ℝ)^2 + 813239154*(n:ℝ)^3 + 104151852*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4749573510 + 6106865562*(n:ℝ) + 3140425710*(n:ℝ)^2 + 807373350*(n:ℝ)^3 + 103770828*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (4665986370 + 6019985286*(n:ℝ) + 3106562994*(n:ℝ)^2 + 801507546*(n:ℝ)^3 + 103389804*(n:ℝ)^4 + 5334336*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (7923522870 + 10389102444*(n:ℝ) + 5448248424*(n:ℝ)^2 + 1428451416*(n:ℝ)^3 + 187242426*(n:ℝ)^4 + 9816660*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (9283815000 + 12193043562*(n:ℝ) + 6404756418*(n:ℝ)^2 + 1681933722*(n:ℝ)^3 + 220816638*(n:ℝ)^4 + 11594772*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (10602313560 + 13953544542*(n:ℝ) + 7344333054*(n:ℝ)^2 + 1932483126*(n:ℝ)^3 + 254200338*(n:ℝ)^4 + 13372884*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (739752750 + 955825920*(n:ℝ) + 493975836*(n:ℝ)^2 + 127637244*(n:ℝ)^3 + 16488990*(n:ℝ)^4 + 852012*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (232653060 + 304128594*(n:ℝ) + 159014826*(n:ℝ)^2 + 41568114*(n:ℝ)^3 + 5432826*(n:ℝ)^4 + 284004*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (1020366720 + 1326004344*(n:ℝ) + 689272416*(n:ℝ)^2 + 179144784*(n:ℝ)^3 + 23280096*(n:ℝ)^4 + 1210104*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (2273386500 + 2956137282*(n:ℝ) + 1537559658*(n:ℝ)^2 + 399857682*(n:ℝ)^3 + 51993018*(n:ℝ)^4 + 2704212*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (3717265770 + 4846958676*(n:ℝ) + 2527930368*(n:ℝ)^2 + 659205792*(n:ℝ)^3 + 85948254*(n:ℝ)^4 + 4482324*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (6181511760 + 8063784414*(n:ℝ) + 4207573494*(n:ℝ)^2 + 1097698686*(n:ℝ)^3 + 143183586*(n:ℝ)^4 + 7470540*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
    · have P : 0 ≤ (8836617240 + 11541298608*(n:ℝ) + 6029300088*(n:ℝ)^2 + 1574826792*(n:ℝ)^3 + 205661232*(n:ℝ)^4 + 10742760*(n:ℝ)^5:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd] <;> push_cast <;> ring
  · intro v;fin_cases v
    · have P : 0 ≤ (0:ℝ) := by norm_num
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (81263233800 + 126600806682*(n:ℝ) + 82178349930*(n:ℝ)^2 + 28448990346*(n:ℝ)^3 + 5539729398*(n:ℝ)^4 + 575305668*(n:ℝ)^5 + 24893568*(n:ℝ)^6:ℝ) := by positivity
      convert P using 1 <;> simp [coeff,center,size,delta,deltaSlope,balPoly,balA,balB,balC,choose2,cubic,balEnd, Nat.cast_sub (show 1≤size n from by unfold size;omega)] <;> push_cast <;> ring
    · have P : 0 ≤ (41643716760 + 64613777760*(n:ℝ) + 41770895184*(n:ℝ)^2 + 14401418976*(n:ℝ)^3 + 2792822424*(n:ℝ)^4 + 288844416*(n:ℝ)^5 + 12446784*(n:ℝ)^6:ℝ) := by positivity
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
end MathProofs.CorrelationGapBlockGridReduction.Case18
