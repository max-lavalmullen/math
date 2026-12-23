import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P152
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨219031763387221904757281754592305719678,219031763387221904757281754592305719679⟩,⟨453395750211549342847573232006072839732,474203767733335423799514998692341883106⟩,⟨484279228849147631418349959403587946207,484498260612534853323107241158180251931⟩,⟨200646298077669835561197003954631189821,200737047194846529290532687809879779241⟩⟩
def K : DyadicBox := ⟨2039782920919051904326322315372540911144,2042634773530506053630119623479522742088⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-44818569291214272294085857410521895,-42713676306101920315970005486871055⟩
def obs : Array DyadicBox := #[⟨-1817573374740123168151783738562706157,-1628334552439207153712619342589203706⟩,⟨-5158729706304861549759517776645653557,-4957243998431936410615953978258942849⟩,⟨-3706554169196127591032574400673053432,-3579715019804838593662913146396353742⟩,⟨-1060445199177047523937076549666128560,-1025845538239025129817719150410354921⟩,⟨-96840497319481203123808451876745502,-92934462439849567017199874328075316⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P152



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P153
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨244989646050421454510956346451014568670,244989646050421454510956346451014568671⟩,⟨507128567324372410837679637153600157146,530402583699162449016220490066446541174⟩,⟨541672107417481835923724482003193211329,541917097063532257378235438349644225901⟩,⟨280771513680740436174181892388191609092,280898502153685140125413996364848412180⟩⟩
def K : DyadicBox := ⟨2630311096190788455373885857808219367924,2634594584687082309898618357422446966824⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-60001985557307208099915778452791741,-57089959316599375384607224170372612⟩
def obs : Array DyadicBox := #[⟨-2764923689307840222013827278509791647,-2475157021435860795171146973059938839⟩,⟨-6740376508283114808943864232748734421,-6544915161721491931880970229509386550⟩,⟨-4637553993251474989823067401223304885,-4423331809777175868014973685532848261⟩,⟨-1549466016422375708686400208904056185,-1486178471139783668205401493781430255⟩,⟨-158968607210355414058857555589735445,-152408992187528787987243422799203095⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P153



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P154
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217900827880997579881485495461048098395,217900827880997579881485495461048098396⟩,⟨451054713713664990354674975604369563677,471755292362359760443416097673169133028⟩,⟨481778730444885649117964430464377345551,481996631272766646697845915959838393653⟩,⟨197554302914923104648405545698184344743,197643653572053327671765294927355843778⟩⟩
def K : DyadicBox := ⟨2018616776131431557119734488792890482847,2021419958633806278779907066705781539361⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-33284370725081456600671341475114438,-31667457560149679738579950556740478⟩
def obs : Array DyadicBox := #[⟨-1783710321027588654632056809642770960,-1598097153810586220495097722422097472⟩,⟨-5093059316762973382473172944792974052,-4892967426291395670013063147893534166⟩,⟨-3660394319094108488836405987634621206,-3537100897473397440764585161994654400⟩,⟨-1052065323892618856204281581075357502,-997277709623139373200936520689967832⟩,⟨-94705988867694510305692184345020018,-90901097724507504864344515615705122⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P154



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P155
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246120581556645779386752605582272189953,246120581556645779386752605582272189954⟩,⟨509469603822256763330577893555303433202,532851059070138112372319391085619291251⟩,⟨544172605821743818224110010942403811985,544418726403300464003496763547986084179⟩,⟨284677832447426691556404315097980134723,284806587685982741620428016733031233842⟩⟩
def K : DyadicBox := ⟨2661331033252781933034269664918369831212,2665693314995714110295097241751486409806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45674810575025122756141088081260282,-43456704721052855616330769905840974⟩
def obs : Array DyadicBox := #[⟨-2814213794306936769721315648636924203,-2519134172553999381420968324348679207⟩,⟨-6814149967010942911546812875483746226,-6620916875284065460752252703222875637⟩,⟨-4670596231179517528148881613277022678,-4452716999331250425780847230114564277⟩,⟨-1572125689783556236470448538313500183,-1506368141681980515781610626029315289⟩,⟨-162311332184720921317768897380615395,-155630956565858250118093973363388430⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P155
