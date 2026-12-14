import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P196
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278970105565380160719926188937619039061,278970105565380160719926188937619039062⟩,⟨631309348894455303709192965565831885394,656416658395339518173986322570217598913⟩,⟨616802903405055535351756803741075695363,617081873510620915512476729930013314406⟩,⟨414555663722970428676026818842800554376,414743160631031473646029544676741214972⟩⟩
def K : DyadicBox := ⟨3830272212317021717329765651745928148282,3837814654078447469417827626524351452546⟩
def mask : ℕ := 1267650600228223490522171310079
def R : DyadicBox := ⟨-39257590061136871879658776751124533,-36218657508684136760279350416774817⟩
def obs : Array DyadicBox := #[⟨-4220817811888887985119791845571225364,-3725235433615402816991044427029587250⟩,⟨-9851383860571194002714108645902057010,-9217691488210636571136219322331767646⟩,⟨-4970499443099102956806855280019034201,-4607765281372177245169721125837140335⟩,⟨-1923741501744008664777915153752902977,-1797575269990527266102626310649095213⟩,⟨-305394004981971051856426937999566073,-276914918379575069742959009201558053⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P196



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P197
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨308790346388968094353175405717253326180,308790346388968094353175405717253326181⟩,⟨698792553878234797521235943138144277144,726583685053241926013021729652697076504⟩,⟨682735455866008456614870822040847104183,683044246212397424709223997446564357513⟩,⟨562213146375839296503944773205383219232,562467426405860028885900424391817132953⟩⟩
def K : DyadicBox := ⟨5545115542364304950879243611261904332204,5557894984874663040833439341752707034438⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-50498208203462407907828393672603989,-45535926867999766419427391772851859⟩
def obs : Array DyadicBox := #[⟨-5540360420658720038500818974100301126,-4732192263077336568493156578932350295⟩,⟨-13981236563338587325613560495084421254,-12717437461298258317478250037921458204⟩,⟨-5410795864756226255995916874142571544,-5017700785953674541577147453083234063⟩,⟨-2001285679715017057890077801401715368,-1806839957100775573352663579423306034⟩,⟨-428918945022032012886087678739468250,-399600777109908597980785998217164071⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P197



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P198
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278519128232284123032193128344128437230,278519128232284123032193128344128437231⟩,⟨630288787189658970421853049442762653450,655355508730564541494750430993734212805⟩,⟨615805792521580196024179006768867974715,616084311649812480147211199897212103156⟩,⟨412548425612095359712805038544770684979,412735014678405669690060943130272616549⟩⟩
def K : DyadicBox := ⟨3809998302098935893518249274123948765459,3817482490537744276223880943706905065303⟩
def mask : ℕ := 1267650600228223490522171310079
def R : DyadicBox := ⟨-16963690405429848667041007079906625,-15655523399533517470874141775728397⟩
def obs : Array DyadicBox := #[⟨-4199805692527111615160552713652050600,-3708001696342994374814494956935530735⟩,⟨-9800358946794762868564755768107854845,-9173452683618007372714054541945583258⟩,⟨-4964433269790781850873382241225347802,-4602355447546518524400816258540695136⟩,⟨-1919815070044863796936260488905622596,-1794849091733638507614287959323272885⟩,⟨-303337540706375890113416343795843531,-275183205879992331211687685406189413⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P198



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P199
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨309241323722064132040908466310743928012,309241323722064132040908466310743928013⟩,⟨699813115583031130808575859261213509090,727644834718016902692257621229180462615⟩,⟨683732566749483795942448619013054824834,684041808073205860074489527479365568766⟩,⟨564680022649501638992576774976241004032,564935418408275723858697343395497558092⟩⟩
def K : DyadicBox := ⟨5577836262326277153509340146815608194167,5590720874501606354111510534326937143241⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-21989578117978854682860279966867260,-19819328340257357239849761165263188⟩
def obs : Array DyadicBox := #[⟨-5558081859397054608983683759321636665,-4744258767635883344089602470286405257⟩,⟨-14055917978052022029460727603690274646,-12779504977625496907971897951814520548⟩,⟨-5420662726820514310654081279019898870,-5025126979589411341819552081405029307⟩,⟨-1999619598868337799764194059478995985,-1804477145577254409571727874113509754⟩,⟨-430832093584347705478521664346504079,-401091466452335892894815393624477174⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P199
