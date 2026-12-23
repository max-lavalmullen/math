import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P284
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨194820460966127325210420846476698868866,194820460966127325210420846476698868867⟩,⟨1071512535313700288657314655621843778763,1071512535313700288657314655621843778769⟩,⟨430748039196107516040240491559981199062,430942859657073643365450912406457897934⟩,⟨389640921932254650420841692953397737732,389640921932254650420841692953397737734⟩⟩
def K : DyadicBox := ⟨825857140934049592436742890306628060458,826456020554460157079182818192436938881⟩
def obs : Array DyadicBox := #[⟨401953212408526310950362379728929985,403672463638727398574355710348044760⟩,⟨792921405867445168367712384269580697,795417756127676551518143845978809495⟩,⟨1130920818853338351006234618448066243,1133279269310774615120057006048022542⟩,⟨928856764771554459791845454617591397,929930120468237365806458322404154492⟩,⟨433583149345945262535940167386136390,433774612446741852213889051232793075⟩,⟨121515041199801198402041289268408223,121526388838154376274257831569911892⟩,⟨21906282518844606819318142913611571,21914140893255736491282501438552117⟩,⟨2615948857018975367536318387775249,2617264764526028805975759507623026⟩,⟨204187611769063090204009308518697,204285802666183388819559949280798⟩,⟨10295628676098434551106988172429,10299345305822273814271371148512⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P284


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P285
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨199907084662161292407093698144152256422,199907084662161292407093698144152256423⟩,⟨1099488965641887108239015339792837410321,1099488965641887108239015339792837410327⟩,⟨441994564188038617512084166596720638948,442194471272700778804491260294864791208⟩,⟨399814169324322584814187396288304512844,399814169324322584814187396288304512846⟩⟩
def K : DyadicBox := ⟨861612118753463317615521825228268862439,862269991614755231085863182092295206650⟩
def obs : Array DyadicBox := #[⟨308000999188223129575374018000362763,309408367537264770129877158111374832⟩,⟨648608674863617588041089899082200580,650826124330975255757716127485190775⟩,⟨983719154987985569003140797417685253,985998111196594122024504388430374837⟩,⟨851258513694132431324709221229042174,852384837064094652358086256307048709⟩,⟨411634472848458544753553081217629124,411858851961562330984495312272496967⟩,⟨117398467546707125224973481329990437,117410274191732284522127531043128496⟩,⟨21358824070258419296317847973846787,21365991991294945003599607544742296⟩,⟨2580130049121755325614700677421531,2581446587060989006896722816101993⟩,⟨204401841952953583732309928189226,204504985520783869689630347566004⟩,⟨10436027675936048914265363123983,10440026104389423325046238103061⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P285


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P286
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨193886992162031686161225784644865358094,193886992162031686161225784644865358095⟩,⟨1066378456891174273886741815546759469517,1066378456891174273886741815546759469523⟩,⟨428684139670252058102470209849797306745,428878026662414089788631435634442172107⟩,⟨387773984324063372322451569289730716188,387773984324063372322451569289730716190⟩⟩
def K : DyadicBox := ⟨819555784271067576113335933836434018289,820144410803935047499319139753830661762⟩
def obs : Array DyadicBox := #[⟨421546581979484573026545211736332670,423327382780930134644841662201057949⟩,⟨821659916487802475594786226006348931,824207089016785347655472205347749590⟩,⟨1158943366858806512938903123138609734,1161313057956009174871906961309228143⟩,⟨943129465781947285235567594513897158,944191852398882444140289188254334924⟩,⟨437565131888010072989818317742883258,437750546956675662883049323693325223⟩,⟨122258154126913152198147236766090322,122269727013149799671281294099495187⟩,⟨22001576565858053973848180008006785,22009548971811219999717124134352005⟩,⟨2621495795703350869924562381731519,2622810169239482478977771763170039⟩,⟨204071436477024641505838836601179,204168699694679444042687544163924⟩,⟨10267417681129015087107818074851,10271084884205857831484519106180⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P286


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P287
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨200840553466256931456288759975985767194,200840553466256931456288759975985767195⟩,⟨1104623044064413123009588179867921719567,1104623044064413123009588179867921719573⟩,⟨444058463713894075449854448306904531265,444259304267360332381310737066880517036⟩,⟨401681106932513862912577519951971534388,401681106932513862912577519951971534390⟩⟩
def K : DyadicBox := ⟨868442847330060023978037447867092504342,869112145155907520751207735321923272402⟩
def obs : Array DyadicBox := #[⟨292945178401328721260029272423058820,294299684911975054993789709224954499⟩,⟨624333029879310868062925156336485307,626499309280245212848263335969465439⟩,⟨957770184479883897579786676886172798,960031302266169801285253873533947102⟩,⟨837075997353506192538711387726468370,838210693148362672623085629335200650⟩,⟨407563685739801571011287821995692964,407794076234744227107273638562138406⟩,⟨116632955712600694423734663795830382,116645155955915116669698726358380094⟩,⟨21253794873379969453167805166462654,21260823783974422217288227258668085⟩,⟨2572562438037117395393765202435652,2573877593527026492182808930262993⟩,⟨204362632174085318323805606147759,204466658483782149348796305321881⟩,⟨10459224287846839872554666920392,10463276693973293924565280879905⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P287
