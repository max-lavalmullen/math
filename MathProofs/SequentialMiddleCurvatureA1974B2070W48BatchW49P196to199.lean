import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P196
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278970105565380160719926188937619039061,278970105565380160719926188937619039062⟩,⟨550686988386060437261134296962859983106,577468118520336932690247211100871410859⟩,⟨616802903405055535351756803741075695363,617081873510620915512476729930013314406⟩,⟨414555663722970428676026818842800554376,414743160631031473646029544676741214972⟩⟩
def K : DyadicBox := ⟨3830272212317021717329765651745928148282,3837814654078447469417827626524351452546⟩
def mask : ℕ := 1267650600228229401120356040703
def R : DyadicBox := ⟨-41225497127169996137570669484646153,-37739104962644993951128349901256113⟩
def obs : Array DyadicBox := #[⟨-4639985662241362123658550335665742976,-4060199943987807493773911273637274783⟩,⟨-9571108865516900768056308140337572194,-8762715071300323249759768954253628243⟩,⟨-5562913328775035021565975566400603716,-5229681661949040816690556631362123140⟩,⟨-2286215551137187150400082260122784115,-2129446964690607895187839245203715835⟩,⟨-277929245000292567557987930422434901,-266997518939843184802106921493712986⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P196



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P197
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨308790346388968094353175405717253326180,308790346388968094353175405717253326181⟩,⟨609552143771823018253168250885858065879,639196017025163955311073089834714385195⟩,⟨682735455866008456614870822040847104183,683044246212397424709223997446564357513⟩,⟨562213146375839296503944773205383219232,562467426405860028885900424391817132953⟩⟩
def K : DyadicBox := ⟨5545115542364304950879243611261904332204,5557894984874663040833439341752707034438⟩
def mask : ℕ := 1267650600228227923388002598911
def R : DyadicBox := ⟨-52957682846956263953829635837197900,-47421019470953442737460780063029654⟩
def obs : Array DyadicBox := #[⟨-6887397133921920207719374224984318980,-5930398108613535153539889941400637041⟩,⟨-12949664026808330427751330613257954001,-11800589871087435963102639298471992811⟩,⟨-5741669695119829286312689237666001950,-5154798978701762883267467409418295468⟩,⟨-2659425483886204763205628675214707238,-2407392324120685035538233606774319518⟩,⟨-457114451489260300861286184807101063,-402034740482076202276599035099817249⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P197



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P198
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨278519128232284123032193128344128437230,278519128232284123032193128344128437231⟩,⟨549796759130528858865549235351309535091,576534595440828134676639775672345865069⟩,⟨615805792521580196024179006768867974715,616084311649812480147211199897212103156⟩,⟨412548425612095359712805038544770684979,412735014678405669690060943130272616549⟩⟩
def K : DyadicBox := ⟨3809998302098935893518249274123948765459,3817482490537744276223880943706905065303⟩
def mask : ℕ := 1267650600228229401120356040703
def R : DyadicBox := ⟨-17811821463414770728739947861485293,-16315127629901086075155954801947897⟩
def obs : Array DyadicBox := #[⟨-4610046126431899544255564099182420104,-4034537731306103349176121326792975791⟩,⟨-9528237275690425507674524332256273443,-8726582371128715841240851210680383792⟩,⟨-5558623942003145096404282826869908058,-5225904642130401067843238327551470435⟩,⟨-2274275291596311911682993363146690155,-2125687349548664123398392292873566011⟩,⟨-275888635420432338890966511334153389,-264979649861516625796048136147728741⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P198



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P199
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨309241323722064132040908466310743928012,309241323722064132040908466310743928013⟩,⟨610442373027354596648753312497408513895,640129540104672753324680525263239930987⟩,⟨683732566749483795942448619013054824834,684041808073205860074489527479365568766⟩,⟨564680022649501638992576774976241004032,564935418408275723858697343395497558092⟩⟩
def K : DyadicBox := ⟨5577836262326277153509340146815608194167,5590720874501606354111510534326937143241⟩
def mask : ℕ := 1267650600228227923388002598911
def R : DyadicBox := ⟨-23060265473282993049931656759077509,-20640545029712239596070568617895100⟩
def obs : Array DyadicBox := #[⟨-6924854967617644145886085060122544668,-5960448645606388718529112159283146320⟩,⟨-13014809169020548080814057390729911483,-11854144923458385698979370224485276625⟩,⟨-5740494956079083834145162538436486640,-5153016786748419279934716409324129518⟩,⟨-2662228456122198214142739356014024422,-2408211665363954257837736336209539925⟩,⟨-460021602258830684139623146850690054,-404341860119416568860702384434664144⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P199
