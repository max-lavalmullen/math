import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P196
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278970105565380160719926188937619039061,278970105565380160719926188937619039062⟩,⟨577468118520336932690247211100871410855,603970278549048047958640199049945219570⟩,⟨616802903405055535351756803741075695363,617081873510620915512476729930013314406⟩,⟨414555663722970428676026818842800554376,414743160631031473646029544676741214972⟩⟩
def K : DyadicBox := ⟨3830272212317021717329765651745928148282,3837814654078447469417827626524351452546⟩
def mask : ℕ := 1267650600227869112790731980799
def R : DyadicBox := ⟨-40696891902806561736325497819655089,-37328449486964120404993498882297808⟩
def obs : Array DyadicBox := #[⟨-4547116599585717613906277806383038487,-4043298745799177822683238402807262496⟩,⟨-9743277659542739220753434091697559399,-8903930645327351403401077545801763721⟩,⟨-5301784407821083740733489300007951098,-4984604097510495557135841332839901115⟩,⟨-2164965010151461220442343212393178219,-2025967923125498892696330466670406363⟩,⟨-294582734100695190458315059789233874,-268724913805059411788645723266155716⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P196



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P197
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨308790346388968094353175405717253326180,308790346388968094353175405717253326181⟩,⟨639196017025163955311073089834714385191,668531099932115924274624753377853451183⟩,⟨682735455866008456614870822040847104183,683044246212397424709223997446564357513⟩,⟨562213146375839296503944773205383219232,562467426405860028885900424391817132953⟩⟩
def K : DyadicBox := ⟨5545115542364304950879243611261904332204,5557894984874663040833439341752707034438⟩
def mask : ℕ := 1267650600228229313534430806015
def R : DyadicBox := ⟨-52208856410942298967390744166348263,-47189649061592960120303302267779068⟩
def obs : Array DyadicBox := #[⟨-6512861056003548187923834776680220876,-5677687436139342119944600662365472631⟩,⟨-13391678614038051334925265055868220710,-12242104550622261393789256618731909777⟩,⟨-5508521286481857519508471649894060314,-5046613857707552314965177525130651840⟩,⟨-2430307270636470963363542515889140848,-2190481013345533502777893998136641749⟩,⟨-446148833881705407310056722044551893,-412958452045582945633608697462044254⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P197



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P198
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278519128232284123032193128344128437230,278519128232284123032193128344128437231⟩,⟨576534595440828134676639775672345865065,602993912622895126364698122865038066606⟩,⟨615805792521580196024179006768867974715,616084311649812480147211199897212103156⟩,⟨412548425612095359712805038544770684979,412735014678405669690060943130272616549⟩⟩
def K : DyadicBox := ⟨3809998302098935893518249274123948765459,3817482490537744276223880943706905065303⟩
def mask : ℕ := 1267650600227869112788584497151
def R : DyadicBox := ⟨-17618707636404282600595478423844300,-16104360974296335277199159450350655⟩
def obs : Array DyadicBox := #[⟨-4519652041312739759827406157579889281,-4019607289769856674434946983321440481⟩,⟨-9737922387375229823748376284329653507,-8826588962542054597484504979284041187⟩,⟨-5297736256574225861656359229088319325,-4980660193411666483426365488364092669⟩,⟨-2158111558693773733907843048096567169,-2020791030874912845957345142509070330⟩,⟨-292448705154625550775641802609485111,-266795457116253193729487051543267378⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P198



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P199
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨309241323722064132040908466310743928012,309241323722064132040908466310743928013⟩,⟨640129540104672753324680525263239930984,669507465858268845868566829562760604149⟩,⟨683732566749483795942448619013054824834,684041808073205860074489527479365568766⟩,⟨564680022649501638992576774976241004032,564935418408275723858697343395497558092⟩⟩
def K : DyadicBox := ⟨5577836262326277153509340146815608194167,5590720874501606354111510534326937143241⟩
def mask : ℕ := 1267650600228229313534430806015
def R : DyadicBox := ⟨-22734877825172934581565816533888604,-20540671740742701246280018556083580⟩
def obs : Array DyadicBox := #[⟨-6543954031764627727783634304726711357,-5702342996569405959574908783120858431⟩,⟨-13461821226795900335697870412473302970,-12300746961445644584646051591586126136⟩,⟨-5510296632790861535223860353545784749,-5047385697877200825712395324433872435⟩,⟨-2431222013435287382372302578608611422,-2189846730310029658403344589489074536⟩,⟨-448704132595804036058347070898474112,-415099161338444537065916263497123755⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P199
