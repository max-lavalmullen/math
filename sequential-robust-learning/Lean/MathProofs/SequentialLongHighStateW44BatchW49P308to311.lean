import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P308
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨206646310451653978723209414849645731277,206646310451653978723209414849645731278⟩,⟨1136554707484096882977651781673051522023,1136554707484096882977651781673051522029⟩,⟨456894992408606946957016016232566711853,457101638719058600935739225647416357588⟩,⟨413292620903307957446418829699291462554,413292620903307957446418829699291462556⟩⟩
def K : DyadicBox := ⟨912913303373701308896521034733317036051,913658155415327627487218614677472701533⟩
def obs : Array DyadicBox := #[⟨212629559942079373226605300954682477,213685725342807004315922966771807082⟩,⟨488037850607354261894893163378666756,489890207481120658643749191446060980⟩,⟨804381375445424963679333424275304632,806510606145226244668943569501191968⟩,⟨749589922531068211635856252463688856,750766200114380189375039960283513455⟩,⟨381974225346763833211370256422415052,382241522504275371900723565243860157⟩,⟨111824879414328986118337571030662464,111840611196059099535366698199769097⟩,⟨20576072387065617835976522974626755,20582156732445689260654389884175174⟩,⟨2519045748100581534685361912777106,2520341061521095782034471522206898⟩,⟨203555882282708140715748340494413,203665119877186463355916674064277⟩,⟨10584097168512788105654982866374,10588500425738484855216261459513⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P308


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P309
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨215303824530309715971375098365746850927,215303824530309715971375098365746850928⟩,⟨1184171034916703437842563041011607680098,1184171034916703437842563041011607680104⟩,⟨476036756036514782012710342486666287399,476252059861045091728681717585032034253⟩,⟨430607649060619431942750196731493701854,430607649060619431942750196731493701856⟩⟩
def K : DyadicBox := ⟨986095385858710180599702034219772507780,986968805055986286699915939606373215742⟩
def obs : Array DyadicBox := #[⟨128261402394032837072998325048749354,128966117558667481594178759969308552⟩,⟨328251987726209288464125613863927665,329665749564146543705094200688125890⟩,⟨603132724071441069530520485286780415,605008536148482218809635318799961083⟩,⟨622892180259419798376719844512601396,624093042225764393975413743150268187⟩,⟨343032747270572173779771959879188750,343352207238478969444663245867779901⟩,⟨104567610052742899478358029073061128,104592576003780518014633882868416464⟩,⟨19516446764479197498817575065642652,19520896602147773970996736756845452⟩,⟨2421183037959498236021649371738090,2422410577728398140476433274321484⟩,⟨200515053208229926011958807153527,200630707274786342644386335384383⟩,⟨10701608010359875193461261556884,10706577378306212374293914642774⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P309


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P310
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨205895795738204316235358789594601060448,205895795738204316235358789594601060449⟩,⟨1132426876560123739294473342770305832464,1132426876560123739294473342770305832470⟩,⟨455235604377169743196378283793662944650,455441500172907947512613642583257545714⟩,⟨411791591476408632470717579189202120896,411791591476408632470717579189202120898⟩⟩
def K : DyadicBox := ⟨906966176846252114699343532038069169581,907700808995070068023311002323332158397⟩
def obs : Array DyadicBox := #[⟨221809189196966956552407086994520142,222900998015161108220950311797187649⟩,⟨504270960652198157717133122067134205,506163280401074186537483351639174611⟩,⟨823408581134829114084174599389816170,825556786775453747962661621483933819⟩,⟨760812765697244400385960069861539752,761984735630809585689392912886401233⟩,⟨385307382616459467557558470419753442,385569970190833881969816224310396735⟩,⟨112450093320784378779258289586268730,112465199271344294676940110782519811⟩,⟨20665701556811680758326768474432297,20671915437481205657075721664597473⟩,⟨2526562046094468271682104601366350,2527861047972738897317805596831050⟩,⟨203715370789317135573447468935233,203823966929117265438684562502153⟩,⟨10569912598101104108933076531696,10574269080412091962932197047599⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P310


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P311
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨216054339243759378459225723620791521756,216054339243759378459225723620791521757⟩,⟨1188298865840676581525741479914353369658,1188298865840676581525741479914353369664⟩,⟨477696144067951985773348074925570054602,477912198407195745151807300649190846127⟩,⟨432108678487518756918451447241583043512,432108678487518756918451447241583043514⟩⟩
def K : DyadicBox := ⟨992857298517572161190194184630633282956,993742851356067846496165701235956954767⟩
def obs : Array DyadicBox := #[⟨122573302747022108630651633287491997,123252464090782659061829611993455777⟩,⟨316628757180218314440843244126532228,318006911115007578227991710450703540⟩,⟨587311297679523839889672458552700200,589162631704866418149311175671080938⟩,⟨612205976452909297136396009615373619,613406692577133171931892171559393021⟩,⟨339617330923528860892560935883604929,339941068201876876440084639590096081⟩,⟨103935706336690029889877090240664700,103961639945719023692241136044340408⟩,⟨19423359307420569082725164324891131,19427656554991000701279201906500694⟩,⟨2411849120385177716706623585083347,2413068572257245420352348958838657⟩,⟨200147464225314699054776756759234,200263570486593813857659549410353⟩,⟨10707545724181803697277408016351,10712566124962969725094595251807⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P311
