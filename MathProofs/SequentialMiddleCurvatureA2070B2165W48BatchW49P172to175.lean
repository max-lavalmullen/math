import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P172
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨249966524016398128708497627995193738901,249966524016398128708497627995193738902⟩,⟨517430704713944126426590089950051039524,541177524495501948653897364609594444724⟩,⟨552675984600256262574488255497373356709,552925951124272660703196753125368550452⟩,⟨298232799824462638214953556215207443621,298367685758349776450238474151080445641⟩⟩
def K : DyadicBox := ⟨2770702251569433777117178447220350384540,2775344937034256955735812800431906864622⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-63041893210759582224921272637390197,-59996099661140757925419368168056665⟩
def obs : Array DyadicBox := #[⟨-2987105255057637610012031612435286155,-2673222424662783391057162167757260888⟩,⟨-7069555654650759975920423267258816749,-6885278624329153231841375419256544557⟩,⟨-4777224769229287026769608512797967264,-4547349160208575496472239821288498677⟩,⟨-1646371001408333499023911594034577342,-1576854483336776336739871651764520204⟩,⟨-174113127810339178555803495183276208,-167029189393560382294428152161373854⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P172



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P173
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨275924406679597678462172219853902587893,275924406679597678462172219853902587894⟩,⟨571163521826767194416696495097578356937,597376340461328973870602855983699102792⟩,⟨610068863168590467079862778096978621831,610344787575270064758324950316832524422⟩,⟨401125438330674080284615941217206315172,401306860962212150877236753492745531064⟩⟩
def K : DyadicBox := ⟨3696035316665184700504516534701384218342,3703193890397810419124953512815121772053⟩
def mask : ℕ := 1267650600228229401308529950719
def R : DyadicBox := ⟨-81328222550436559183108627623870586,-74619707745806602395327675120707297⟩
def obs : Array DyadicBox := #[⟨-4363398059017317237281486297900592176,-3884467845267087355376389465299377327⟩,⟨-9466592582415231740100547840694871061,-8612240200029838387642857087549356763⟩,⟨-5251894611243938727437544372787670292,-4975282436797567349951656751366334102⟩,⟨-2123003082788494663352902104222827056,-1985131000445583573818109048005490469⟩,⟨-280353068481931895372183618901243160,-255868475114129956817439196901372722⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P173



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P174
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248835588510173803832701368863936117618,248835588510173803832701368863936117619⟩,⟨515089668216059773933691833548347763468,538729049124526285297798463590421694646⟩,⟨550175486195994280274102726558162756053,550424321784504454077935427927026692174⟩,⟨294203159650701061684819710004282753295,294336223042673337153695702636577770381⟩⟩
def K : DyadicBox := ⟨2737904703184869420204945167180573943329,2742462884667919181410594270409935694984⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-46919249788187450503159758514413196,-44652753151301787878114068363393993⟩
def obs : Array DyadicBox := #[⟨-2935417283961667553159348054580406836,-2627185338365532057140956719049182287⟩,⟨-6993689362657548154052327045211989417,-6806555700613275946804925955873524128⟩,⟨-4746804154194722081390571309153498614,-4520377742505164034944446244886458891⟩,⟨-1623753803512923548764606242035954298,-1556895861119504245582641555326877672⟩,⟨-170572491439793970198149114144852736,-163605789325069899296369295351179850⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P174



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P175
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277055342185822003337968478985160209176,277055342185822003337968478985160209177⟩,⟨573504558324651546909594751499281632993,599824815832304637226701757002871852869⟩,⟨612569361572852449380248307036189222487,612846416915038271383586275515174382700⟩,⟨406077978588900451213438213808584910125,406261641175326910033525702824328277349⟩⟩
def K : DyadicBox := ⟨3745151153799390464934829709405321040211,3752449675855841357816835668228440264726⟩
def mask : ℕ := 1267650600227941170382622425087
def R : DyadicBox := ⟨-61842727405341833000750524248966114,-56659367177980154046194468400226346⟩
def obs : Array DyadicBox := #[⟨-4431128968651414935663897389944757329,-3943118751669414066362960139249253763⟩,⟨-9587259430479635164297097313101174602,-8701524413365829367266411376860825475⟩,⟨-5269463410094259234187470518948381719,-4980602199196481270901801142998526013⟩,⟨-2135442196798226376770731374076598515,-2003506671650698072586193163978470203⟩,⟨-285586413272585232552894425063048354,-260594348176264656056660389970147845⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P175
