import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P152
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨219031763387221904757281754592305719678,219031763387221904757281754592305719679⟩,⟨432368700926376039990874183565211490644,453395750211549342847573232006072839736⟩,⟨484279228849147631418349959403587946207,484498260612534853323107241158180251931⟩,⟨200646298077669835561197003954631189821,200737047194846529290532687809879779241⟩⟩
def K : DyadicBox := ⟨2039782920919051904326322315372540911144,2042634773530506053630119623479522742088⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45344521915081811681102935015133191,-43147948461549936220253340515872550⟩
def obs : Array DyadicBox := #[⟨-1800616479732857686577532145944485719,-1608681858256423104992825512177657975⟩,⟨-5217630727392662601223417096576072389,-4999888016792045804633638049435289559⟩,⟨-3804302397249772203126279834776094626,-3674384231662046719236357849313653411⟩,⟨-1063269061893758902505410359076862726,-1026639046266169232930029157832968877⟩,⟨-93270131447017514041224376013448564,-89206177803525341486250912212791704⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P152



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P153
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨244989646050421454510956346451014568670,244989646050421454510956346451014568671⟩,⟨483609561303531951204627827894302758554,507128567324372410837679637153600157150⟩,⟨541672107417481835923724482003193211329,541917097063532257378235438349644225901⟩,⟨280771513680740436174181892388191609092,280898502153685140125413996364848412180⟩⟩
def K : DyadicBox := ⟨2630311096190788455373885857808219367924,2634594584687082309898618357422446966824⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-60839871877746205387753536716488916,-57760542026457678085340676987551380⟩
def obs : Array DyadicBox := #[⟨-2741550145154134408036156680449569527,-2451080797375671248824404316459203408⟩,⟨-6772347078424493603851818742109613101,-6552125014333945858581295637259150350⟩,⟨-4828525564794821436258010346267618788,-4597437267980545594128970362028131171⟩,⟨-1577178379882963289489227192146427425,-1512566273743669608007291095120387318⟩,⟨-153039955406772616426446630288226363,-145936243798979556508927864197740718⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P153



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P154
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217900827880997579881485495461048098395,217900827880997579881485495461048098396⟩,⟨430136234237089222686052368040108946231,451054713713664990354674975604369563680⟩,⟨481778730444885649117964430464377345551,481996631272766646697845915959838393653⟩,⟨197554302914923104648405545698184344743,197643653572053327671765294927355843778⟩⟩
def K : DyadicBox := ⟨2018616776131431557119734488792890482847,2021419958633806278779907066705781539361⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-33673119931799625283945368357925100,-31983272265549111114641975349484762⟩
def obs : Array DyadicBox := #[⟨-1767349602700985611424485296533980439,-1579031686754461479443384633655801946⟩,⟨-5151725466433942604616118742280001317,-4935830632553881579626645761458649335⟩,⟨-3754608463196308732245574414351301916,-3628554030161640834941879391663215527⟩,⟨-1055488225116297094966063348627451996,-996516367216857407078175395565715893⟩,⟨-91227578318375555815479587308362445,-87273167680767046318768636309860594⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P154



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P155
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246120581556645779386752605582272189953,246120581556645779386752605582272189954⟩,⟨485842027992818768509449643419405302967,509469603822256763330577893555303433205⟩,⟨544172605821743818224110010942403811985,544418726403300464003496763547986084179⟩,⟨284677832447426691556404315097980134723,284806587685982741620428016733031233842⟩⟩
def K : DyadicBox := ⟨2661331033252781933034269664918369831212,2665693314995714110295097241751486409806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-46314788934474348718683702085612907,-43968027764883066539812431965837338⟩
def obs : Array DyadicBox := #[⟨-2791208080765129138481647706764525416,-2495617856173429610073022874208554105⟩,⟨-6843132485572758717922243673663410148,-6624968274435856507027926380760728445⟩,⟨-4865796263266177304597608422066519137,-4630120293151400770627024534242746816⟩,⟨-1601634808496987139517937006727503940,-1534526602535995002786167829072265267⟩,⟨-156279337454644952310489100434814170,-149025730824223487346687212331535931⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P155
