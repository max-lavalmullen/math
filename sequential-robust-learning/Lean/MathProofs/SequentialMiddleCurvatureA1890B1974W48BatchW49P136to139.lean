import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P136
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186165823677851488866278568728954981391,186165823677851488866278568728954981392⟩,⟨351853406751139313957266494897724914828,367491335940078839022033894670957133269⟩,⟨411612636151729641883341915459719463855,411798801975407493372208194028448418840⟩,⟨123199720098848506341978306392446776206,123255441365288510189260974102257923555⟩⟩
def K : DyadicBox := ⟨1539919310278681757607828726684905195413,1541680129232452375806804550956560674207⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13617357133781230644336353089653416,-13092623030616842679370597010781388⟩
def obs : Array DyadicBox := #[⟨-1014801928709908519298872055021987113,-922034605224720618903005837008759714⟩,⟨-3373835227655177475577860656773937918,-3247567729121275513742488697273751676⟩,⟨-2379835369351597768114708174314446655,-2324925572756108542448641676041372483⟩,⟨-563619781419038326600421795548056973,-554738631592887894629067446461507985⟩,⟨-46511313871043230507066411681751074,-45008418854050955618746404630627172⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P136



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P137
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215986064501439422499527785508589268510,215986064501439422499527785508589268511⟩,⟨408213661907720508524107514611233717483,426356491325841420014067848593955216042⟩,⟨477545188612682563146455933759490872675,477761174677184002568955461544999461947⟩,⟨192392016351905633162553957985053549573,192479032189242542087548328838959046437⟩⟩
def K : DyadicBox := ⟨1983524500498721465803078156977906307002,1986247435193626323292850320396686034500⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21403554435491407722525871874217476,-20464682033804709969347238069982945⟩
def obs : Array DyadicBox := #[⟨-1679630351158215161410624513532019191,-1516786015147848752579710473842248124⟩,⟨-5082503504324681443863345225175387740,-4880213431399948129857873571298612236⟩,⟨-3744761519293803818847593513665645200,-3637443145309454164337933297950425292⟩,⟨-1006294709441710696626741881005737772,-973414266708799767762083334283934751⟩,⟨-84386648813867169058417146889097085,-80989198264511504051290334721511365⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P137



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P138
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨185714846344755451178545508135464379560,185714846344755451178545508135464379561⟩,⟨351001059591587802727451010376027677367,366601106684547260626448833059406685254⟩,⟨410615525268254302555764118487511743207,410801240114599058006942663995647207590⟩,⟨122306551898411344342883947634792631211,122361869199134280274291855345165671758⟩⟩
def K : DyadicBox := ⟨1534477337476051451998841235377077675880,1536227013162426516015081838540453030700⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-5860280865393531975182080063715106,-5636522571435674694823774067309358⟩
def obs : Array DyadicBox := #[⟨-1006602106710970978832370567638700673,-914725752213549643465228907563395480⟩,⟨-3349028741525234537015385016045573150,-3223953974465516026871715816440585297⟩,⟨-2360417882145197911331679781550758260,-2306338429581573905159763743252915859⟩,⟨-557395894367138052080419803295250084,-550434037210256222647151638408951841⟩,⟨-46081137908995135887542292650601422,-44598125116290435665254990882122949⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P138



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P139
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨216437041834535460187260846102079870342,216437041834535460187260846102079870343⟩,⟨409066009067272019753922999132930954945,427246720581372998409652910205505664058⟩,⟨478542299496157902474033730731698593326,478758736537992437934220991577800673199⟩,⟨193599673821618298100086889329379426158,193687235863147750066663138487827811250⟩⟩
def K : DyadicBox := ⟨1991706585307057291689780965356886855034,1994448180542443606352240319391593777099⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-9340473160364046949495057506022288,-8929956297966838670105120119670184⟩
def obs : Array DyadicBox := #[⟨-1691985950217379505528138818868336791,-1527902667373536543763376101648400723⟩,⟨-5108865621363194928090285435805636592,-4905647053058470840385290248814458539⟩,⟨-3765991543346440510317148525622496570,-3657281484172688634465334744097342156⟩,⟨-1014333275043511091577169144594472137,-981043418411793046718713783556331946⟩,⟨-85130311543657676195871184700404373,-81694068265837586037125830794747185⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P139
