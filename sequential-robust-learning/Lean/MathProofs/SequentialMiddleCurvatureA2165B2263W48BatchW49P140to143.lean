import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P140
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨230827039912297511844500814110730591606,230827039912297511844500814110730591607⟩,⟨499740541410124113143344262549731730826,522361591321529269304105342332583328807⟩,⟨510358585246089798688191299998825338040,510589412286002096200035800812936068635⟩,⟨234838825384036925016604857268634525849,234945039235409171477489798407154939483⟩⟩
def K : DyadicBox := ⟨2281543981438805804601309724967907584686,2284965396788672107773999573800154896958⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-93321029713601508183011510999849871,-88816048260421301376065670173062538⟩
def obs : Array DyadicBox := #[⟨-2215495373484820782824290127714506004,-1978866559802984110771613890452095553⟩,⟨-5805039399573995123423384717238929840,-5607013039811097183339261504808298501⟩,⟨-4032737550990738301471476554298845241,-3869999236641465061338048611779352732⟩,⟨-1260893139534165839050717602781595117,-1214358235678849656309558652957515749⟩,⟨-126208542278610550256307462375715393,-121316021792304597153772378235669687⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P140



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P141
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨233194369525345847423737286932589696743,233194369525345847423737286932589696744⟩,⟨504865810022373759672391226209056693448,527718858235857652719917480328450483732⟩,⟨515592751020539668653883141407955819498,515825945390065014501306878694888409198⟩,⟨242138603381232889323349797574390889895,242248118805647739114993103679128289672⟩⟩
def K : DyadicBox := ⟨2335066822475944898175051518125650830700,2338617564564572876283546551724504763623⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-95794338158338446432755772812527342,-91179901916278408259709261928854275⟩
def obs : Array DyadicBox := #[⟨-2300804223787966656827900738739867186,-2054595586501037731230097387235231676⟩,⟨-5950953835355390860858419898906630374,-5753825882657718621604897464226824609⟩,⟨-4111048657264560382358484657082318454,-3941173966458519377448887213607860762⟩,⟨-1301749365262982384272440810545717606,-1255482474245386083806941785401777480⟩,⟨-132031208926297480122045145740349297,-126924462310158159073178210727003453⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P141



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P142
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨228487454328931700540911342491460157882,228487454328931700540911342491460157883⟩,⟨494675338622137131671073056494011241814,517067109146372438324082368058174337290⟩,⟨505185761521267989895954978248618409076,505414248975596921596495889591109869238⟩,⟨227770213945367717512404570352986733879,227873230776641063381926236825330916037⟩⟩
def K : DyadicBox := ⟨2230372251776710774989350495279868103235,2233671085909499185250121882000209625874⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-88748726577829877468519597809200314,-84483694349774674044523842255738853⟩
def obs : Array DyadicBox := #[⟨-2133694792647906524456921667171087867,-1906205324228297459099187513840310440⟩,⟨-5662665936226698963967225839682637734,-5464351194770573646324747802283838125⟩,⟨-3952980951002030251677157577582875161,-3797347129392099679942803903644484763⟩,⟨-1218632962625865591595138605289604846,-1175746496209512990241782175057967890⟩,⟨-120668488409388574896258015064290491,-115986949521716437510212930024817918⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P142



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P143
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨235533955108711658727326758551860130466,235533955108711658727326758551860130467⟩,⟨509931012810360741144662432264777182458,533013340411014483699940454602859475247⟩,⟨520765574745361477446119463158162748460,521001108700470189104846789916714608594⟩,⟨249499929454851579636617696048696480539,249612774289521345163364244079473819525⟩⟩
def K : DyadicBox := ⟨2389751347620651684165230352568438261949,2393435372496184293533623286236218709029⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-95968221099208509369327168869294257,-91329567569404068466389230769006119⟩
def obs : Array DyadicBox := #[⟨-2387643545433969648357134756528076536,-2131620814942756340747774889647842266⟩,⟨-6097165407176200006122465538414060267,-5901542744427076573457600209892947512⟩,⟨-4185939275582140349331400020038042435,-4009105383672568815245922121902076136⟩,⟨-1344619827410650775796216563209274790,-1294309472175119150665425237540917523⟩,⟨-138004576447525027077813726066799398,-132686590721720679179350287200842922⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P143
