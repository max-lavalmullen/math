import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P136
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186165823677851488866278568728954981391,186165823677851488866278568728954981392⟩,⟨367491335940078839022033894670957133265,385363255013152581953196637268936811482⟩,⟨411612636151729641883341915459719463855,411798801975407493372208194028448418840⟩,⟨123199720098848506341978306392446776206,123255441365288510189260974102257923555⟩⟩
def K : DyadicBox := ⟨1539919310278681757607828726684905195413,1541680129232452375806804550956560674207⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13574821883848626007401631639994105,-13004735572251373077962508427929025⟩
def obs : Array DyadicBox := #[⟨-1025001550335800913321502284881216807,-921411321156918232702546564063030801⟩,⟨-3353480597310388445947541751747279042,-3215815928956264380771665741680604015⟩,⟨-2354975183784702860907918944248265822,-2308037146621584799482739195054104156⟩,⟨-574044429445882007391207603686890785,-555020698796293009271526892396393839⟩,⟨-48054014201462145789511402323589934,-46367793200546918038953581686366436⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P136



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P137
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215986064501439422499527785508589268510,215986064501439422499527785508589268511⟩,⟨426356491325841420014067848593955216038,447091153517979604574022516002779785818⟩,⟨477545188612682563146455933759490872675,477761174677184002568955461544999461947⟩,⟨192392016351905633162553957985053549573,192479032189242542087548328838959046437⟩⟩
def K : DyadicBox := ⟨1983524500498721465803078156977906307002,1986247435193626323292850320396686034500⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21262055690127510587031456154865613,-20239222918859185796764899101076203⟩
def obs : Array DyadicBox := #[⟨-1712297667074792339911590606693812346,-1529997061857456107450925058867837693⟩,⟨-5040361613106353820852967958220427479,-4827835764259864000380871860298967603⟩,⟨-3669982035230600140145367111400829636,-3550316430754172498911270689845175280⟩,⟨-1010402093842827349723861878771947031,-974443035316748042914986083350521361⟩,⟨-87861826904063267808618055378250304,-84088103157310102832022969410329549⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P137



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P138
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨185714846344755451178545508135464379560,185714846344755451178545508135464379561⟩,⟨366601106684547260626448833059406685251,384429731933643783939589201840411265692⟩,⟨410615525268254302555764118487511743207,410801240114599058006942663995647207590⟩,⟨122306551898411344342883947634792631211,122361869199134280274291855345165671758⟩⟩
def K : DyadicBox := ⟨1534477337476051451998841235377077675880,1536227013162426516015081838540453030700⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-5844037521421787726913328318855628,-5597555667194837252580586851341537⟩
def obs : Array DyadicBox := #[⟨-1016596960282771686133680017380916569,-914000558300753466102315355212778458⟩,⟨-3329046249666773689622753123736283002,-3192625513469660400001144437194485271⟩,⟨-2336168781848950996590564632146852710,-2289958293411635937717374345496479930⟩,⟨-569822512022576649784312362417466889,-548856830319842134597104047618979287⟩,⟨-47603225309779368336697050606855062,-45939227216290461047265533049718230⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P138



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P139
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨216437041834535460187260846102079870342,216437041834535460187260846102079870343⟩,⟨427246720581372998409652910205505664055,448024676597488402587629951431305331611⟩,⟨478542299496157902474033730731698593326,478758736537992437934220991577800673199⟩,⟨193599673821618298100086889329379426158,193687235863147750066663138487827811250⟩⟩
def K : DyadicBox := ⟨1991706585307057291689780965356886855034,1994448180542443606352240319391593777099⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-9278286760169260187029381847289643,-8831164884920051344998645422100291⟩
def obs : Array DyadicBox := #[⟨-1725122013256835658863803155215930673,-1541416008101494220892288124168456367⟩,⟨-5066566231488451150122042664619837923,-4853220645033116861306770388655403180⟩,⟨-3689964472430614224976150644571574864,-3568811713344784114734491424667414094⟩,⟨-1018338572844394530563916031737350049,-981900773586764489969917951302444839⟩,⟨-88644226653482504564854531055518599,-84828486942194938801563883607746922⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P139
