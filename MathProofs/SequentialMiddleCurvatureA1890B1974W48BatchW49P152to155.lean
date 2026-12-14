import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P152
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨219031763387221904757281754592305719678,219031763387221904757281754592305719679⟩,⟨413970032801849399991262516179457810190,432368700926376039990874183565211490647⟩,⟨484279228849147631418349959403587946207,484498260612534853323107241158180251931⟩,⟨200646298077669835561197003954631189821,200737047194846529290532687809879779241⟩⟩
def K : DyadicBox := ⟨2039782920919051904326322315372540911144,2042634773530506053630119623479522742088⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45662611285779896360332733864773989,-43639938242942687887102573852416665⟩
def obs : Array DyadicBox := #[⟨-1764727299438647320720205954043538491,-1593400821439744347045436976835076654⟩,⟨-5260638557276195301059168149388778302,-5052333681470515496138366352981285415⟩,⟨-3887731254898887853186373156600456355,-3770785170198434974800463749670770715⟩,⟨-1060496787428518121020927685416767699,-1026391717806424075830062030483936471⟩,⟨-89527559208600707908707642741742810,-85861507342763893909588343472608285⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P152



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P153
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨244989646050421454510956346451014568670,244989646050421454510956346451014568671⟩,⟨463030431035296549025707494792417534785,483609561303531951204627827894302758558⟩,⟨541672107417481835923724482003193211329,541917097063532257378235438349644225901⟩,⟨280771513680740436174181892388191609092,280898502153685140125413996364848412180⟩⟩
def K : DyadicBox := ⟨2630311096190788455373885857808219367924,2634594584687082309898618357422446966824⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-61376130668173487146142136299728782,-58489669862812877883119891258802444⟩
def obs : Array DyadicBox := #[⟨-2677182023365695131242528837902639352,-2420704502850811408813218345532661956⟩,⟨-6794067564762996281567280397973911812,-6570427489890604301999487694233392917⟩,⟨-5003123404805142956365330011141025782,-4786203428120569627427279155436559050⟩,⟨-1593401197133714265854823998852131529,-1534493406562074010663229733416073537⟩,⟨-146535461518688917802046759297483525,-139937327435151528919610474979638799⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P153



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P154
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217900827880997579881485495461048098395,217900827880997579881485495461048098396⟩,⟨411832564695085425976007586421380905966,430136234237089222686052368040108946235⟩,⟨481778730444885649117964430464377345551,481996631272766646697845915959838393653⟩,⟨197554302914923104648405545698184344743,197643653572053327671765294927355843778⟩⟩
def K : DyadicBox := ⟨2018616776131431557119734488792890482847,2021419958633806278779907066705781539361⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-33871954685926431898831362654460869,-32374068452213871982144099192211617⟩
def obs : Array DyadicBox := #[⟨-1732671730863132169232525927037291112,-1564526535039049415652225372959913609⟩,⟨-5194467313304118832148753820092005317,-4988324063977665555389620308518711810⟩,⟨-3834764568611407220567708449495013745,-3721455935260396818372688778785365949⟩,⟨-1040707541126936010902489525064673929,-1006060592634615484199004383681884098⟩,⟨-87585878075216506926091917914558761,-84021382488188629749058513173807975⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P154



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P155
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246120581556645779386752605582272189953,246120581556645779386752605582272189954⟩,⟨465167899142060523040962424550494439010,485842027992818768509449643419405302970⟩,⟨544172605821743818224110010942403811985,544418726403300464003496763547986084179⟩,⟨284677832447426691556404315097980134723,284806587685982741620428016733031233842⟩⟩
def K : DyadicBox := ⟨2661331033252781933034269664918369831212,2665693314995714110295097241751486409806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-46724345348456325090797505951088959,-44522939145003675861772505030715661⟩
def obs : Array DyadicBox := #[⟨-2725813513432642731718261559892719005,-2464992167386177374236248053190304158⟩,⟨-6862327970795856973592749413440695910,-6639963452749416341391544197485347644⟩,⟨-5044805044702854510076454816146341268,-4823076180446532292491024048760787283⟩,⟨-1619231227036456634684958821492133399,-1558128650036921374464785845211082519⟩,⟨-149641316324876009584102200889111624,-142890892465722405715070789682477036⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P155
