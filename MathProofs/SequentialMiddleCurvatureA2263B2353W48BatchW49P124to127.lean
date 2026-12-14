import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P124
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨195295689889606856595774936587575093637,195295689889606856595774936587575093638⟩,⟨441954146220180316476238681497682436899,459530758310244933569858425790564195331⟩,⟨431798770345920759933258384795128532031,431994066035810366789854159731716107128⟩,⟨142228892587714699458060220939997939698,142293220445058758571338402858107391510⟩⟩
def K : DyadicBox := ⟨1657393745821409827306336381096193535385,1659399262968583325562991349449099222911⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-53736516212875772112139359660239626,-51566394988246721839663067374295431⟩
def obs : Array DyadicBox := #[⟨-1211030485693043507593996652535844006,-1096375615113691257511209534540273522⟩,⟨-3724989739474381546376900325562450618,-3587540349587879899647657386570214955⟩,⟨-2623515773452616668566947509328067837,-2560992236432339810327179994573126330⟩,⟨-696511829173173228868836619399567640,-677098308106907406537713129416543733⟩,⟨-63696902404918712692907120025901273,-61749662432701646304358444741510400⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P124



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P125
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨206856198289684054770031417649969156264,206856198289684054770031417649969156265⟩,⟨468115576729555015944581098141880200624,486732634575626580873883925730377424692⟩,⟨457359054418491445096539464424081804499,457565910616781129151309495841731773659⟩,⟨169011193575275102745011393934293181760,169087634639759623370404886197492771628⟩⟩
def K : DyadicBox := ⟨1828295265754666882671899735878388105063,1830670123149911850114515555200440034201⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-63532340167479511592541910330114776,-60863547615638905680865429300318851⟩
def obs : Array DyadicBox := #[⟨-1482341086235015253337416803221293189,-1339309385881902763401236239936554953⟩,⟨-4350250071301524402008861691311782011,-4192923657030956462902602064614983325⟩,⟨-3065345802771018945834044254411747400,-2979208803228538735484853473219223579⟩,⟨-857497373097707702273726936856273518,-833394189445586813441678388475281857⟩,⟨-80946763791575755420745272921420911,-78349820570995469240865813388795767⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P125



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P126
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨193174169880298586029422523333408023701,193174169880298586029422523333408023702⟩,⟨437153146439115700184583170303502357634,454538821728342572927231197403509079771⟩,⟨427108089605340173711053199090165140402,427301263775220472297082621613498548430⟩,⟨137643914933252720267791308175109450016,137706169078405706572751865076138445705⟩⟩
def K : DyadicBox := ⟨1628809513452043060034059374651278828941,1630754773716087679576161387877013498685⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-48189904007191336263214801837525251,-46262974354341946976884691093458521⟩
def obs : Array DyadicBox := #[⟨-1165756537346079388704364170238701419,-1055861125647062844565002070325374649⟩,⟨-3613018268060729782951392916373068813,-3479696267393938198008672848695450236⟩,⟨-2542169040257136557614662906301669139,-2483480111193294164183244443137448495⟩,⟨-668788432712348089202080090838003788,-650621479911771789016452435686795665⟩,⟨-60908237338128306310697294733688560,-59067258158600547004131561030931635⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P126



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P127
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨208977718298992325336383830904136226201,208977718298992325336383830904136226202⟩,⟨472916576510619632236236609336060279892,491724571157528941516511154117432540254⟩,⟨462049735159072031318744650129045196130,462258712877371023644081033959949332360⟩,⟨174264852008418636930478065665840214648,174343669218734520529270683515530780105⟩⟩
def K : DyadicBox := ⟨1862661508487493076000488572895451277531,1865112430871442332833086436050487781743⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-60599677563940110234333174794565425,-58034167874088898725968870466039858⟩
def obs : Array DyadicBox := #[⟨-1536959809155203691590068716390844240,-1388233517455489752912688500789776180⟩,⟨-4467823394628283575606769839069490481,-4307487598322042496658482183057402057⟩,⟨-3145108119133287350157864489238028090,-3054195923196377211665483580394725288⟩,⟨-889414701278398496105044977278513791,-863521435992128723918239859063536830⟩,⟨-84520314257019391889404971176493341,-81791943280711968792023271753451272⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P127
