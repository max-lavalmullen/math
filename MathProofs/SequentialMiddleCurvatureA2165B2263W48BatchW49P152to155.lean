import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P152
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨219031763387221904757281754592305719678,219031763387221904757281754592305719679⟩,⟨474203767733335423799514998692341883102,495668880545283170465728610642387843634⟩,⟨484279228849147631418349959403587946207,484498260612534853323107241158180251931⟩,⟨200646298077669835561197003954631189821,200737047194846529290532687809879779241⟩⟩
def K : DyadicBox := ⟨2039782920919051904326322315372540911144,2042634773530506053630119623479522742088⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-44271976782949621877978571308981986,-42181135772307714110526842037766292⟩
def obs : Array DyadicBox := #[⟨-1827824189475092169555733374539388352,-1634282408473016074013859623177908229⟩,⟨-5102723229720991493142622343116106642,-4908869679857113872258929907648850471⟩,⟨-3609905994428364381334427392869122877,-3482749922523449928277849407374432011⟩,⟨-1054944698131008016251441558847577098,-1020994629486089133870957198749741356⟩,⟨-100346351634391405135985754191209314,-96490689915309631943780092342232576⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P152



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P153
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨244989646050421454510956346451014568670,244989646050421454510956346451014568671⟩,⟨530402583699162449016220490066446541170,554411569012103751558294212018645968903⟩,⟨541672107417481835923724482003193211329,541917097063532257378235438349644225901⟩,⟨280771513680740436174181892388191609092,280898502153685140125413996364848412180⟩⟩
def K : DyadicBox := ⟨2630311096190788455373885857808219367924,2634594584687082309898618357422446966824⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-59148930458879625583406041806650881,-56234954523163223061683722743196730⟩
def obs : Array DyadicBox := #[⟨-2764421220750503367139304001624412253,-2464811227919598103563914489988271873⟩,⟨-6712492229506159231178216239813760146,-6529449027872648749039885888802162222⟩,⟨-4460888712536509931659130725960515034,-4257802347256976352136570740657381813⟩,⟨-1523684317403605950489781906525885697,-1445747504324924898964187003388730707⟩,⟨-164442746354056099456423398619248295,-158306691697009132420375075960798254⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P153



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P154
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217900827880997579881485495461048098395,217900827880997579881485495461048098396⟩,⟨471755292362359760443416097673169133025,493109573494697523271801676228351846671⟩,⟨481778730444885649117964430464377345551,481996631272766646697845915959838393653⟩,⟨197554302914923104648405545698184344743,197643653572053327671765294927355843778⟩⟩
def K : DyadicBox := ⟨2018616776131431557119734488792890482847,2021419958633806278779907066705781539361⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-32881057462705829229704109254284091,-31278883126542999635612328134032037⟩
def obs : Array DyadicBox := #[⟨-1793812226888989592506970054126681780,-1604039020072434537875010214229041116⟩,⟨-5037160924541746129312648654954888890,-4844394037707886753007574300510021322⟩,⟨-3566988970712302690390932990301578891,-3443148010665070833833417185245805101⟩,⟨-1046269484601275098802542507930028862,-993994624158446426102495618396885097⟩,⟨-98127122670777193941931073288870371,-94365877447422514812340886024802565⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P154



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P155
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246120581556645779386752605582272189953,246120581556645779386752605582272189954⟩,⟨532851059070138112372319391085619291248,556970876062689398752221146432681965866⟩,⟨544172605821743818224110010942403811985,544418726403300464003496763547986084179⟩,⟨284677832447426691556404315097980134723,284806587685982741620428016733031233842⟩⟩
def K : DyadicBox := ⟨2661331033252781933034269664918369831212,2665693314995714110295097241751486409806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45022920768260911297801600210700708,-42803261556058732308939762400028807⟩
def obs : Array DyadicBox := #[⟨-2812247537380962780800059595107740356,-2506959276315040147798609492281198988⟩,⟨-6789144482176667895911066268616939969,-6608317327934830565347199686187188561⟩,⟨-4490610151029898132670148181783347294,-4284681545652252744606388123684890300⟩,⟨-1544702132826988930268653793777972912,-1463797424177963535802368123891256520⟩,⟨-167857430730387297281762715333802944,-161631009954541481248722320546949382⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P155
