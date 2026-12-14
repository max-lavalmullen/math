import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P184
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨288099971777135528449422556796239151307,288099971777135528449422556796239151308⟩,⟨596366941578670543890304692568215043204,623736438897498419092999835463857762583⟩,⟨636989037599246653401673273076484763539,637277137571023788930122695633281002694⟩,⟨456603777188993213368086746630161529984,456810291787450469457353181160523430279⟩⟩
def K : DyadicBox := ⟨4272602756548472117174882906534471971790,4281439549107676661706600844704381166164⟩
def mask : ℕ := 1267650600227845469622832726015
def R : DyadicBox := ⟨-154220782620620074368785016208284925,-140452559832755268336099697174016392⟩
def obs : Array DyadicBox := #[⟨-5121069734091106625262821006364050530,-4533783447337983113670837371958538515⟩,⟨-10675488050684671074554318071953968219,-9821160596586068948266263561920358179⟩,⟨-5455351717096905994863267067397787324,-4964098700377179315466462585125216683⟩,⟨-2282610074764223137719925934912061611,-2119531059684817752883361523334030448⟩,⟨-342680396879396337767980640430127800,-306963995344029440581523730200610536⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P184



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P185
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨299660480177212726623679037858633213934,299660480177212726623679037858633213935⟩,⟨620297193966830344111015608367370752842,648764939583665553140265116963940908170⟩,⟨662549321671817338564954352705438036007,662848982151994551291578031743296669225⟩,⟨513804928643084018832826973067178021925,514037314409091745661787998382902661476⟩⟩
def K : DyadicBox := ⟨4931558843243597111425622102824593984568,4942399868863318764335054050162332835999⟩
def mask : ℕ := 1267650600228229049647345172479
def R : DyadicBox := ⟨-169967409112336749032143943066032412,-153662041840391704818552119035923403⟩
def obs : Array DyadicBox := #[⟨-5887831254423078509068520639449579714,-5173078578643926480207964143358725111⟩,⟨-12158285324843963767344968172933698076,-11041205516397568596511085226123288744⟩,⟨-5472926952937610437934563284601214436,-5033031798170035146923236666919269738⟩,⟨-2389911506110176832427979055045450242,-2183110814581803905765137356166097282⟩,⟨-406213043403236947039730968739551772,-360266342880473201861144523758818273⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P185



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P186
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨285978451767827257883070143542072081371,285978451767827257883070143542072081372⟩,⟨591975395159402423817955197132089208437,619143348077346013316846860768586056172⟩,⟨632298356858666067179468087371521371911,632584335310433894437351157515063443996⟩,⟨446590812742601512026062384955677097553,446792798637102914790434190647651623614⟩⟩
def K : DyadicBox := ⟨4164157946676635075388303773715164257816,4172673387473024614954616833530207831820⟩
def mask : ℕ := 1267650600227846594835544801279
def R : DyadicBox := ⟨-140257935921769890688194266724063274,-128088704124042022064634669031323608⟩
def obs : Array DyadicBox := #[⟨-4984829321891691670402966900542612434,-4418195807378672994306070298781081264⟩,⟨-10451684341944070282654402828833259806,-9595156321366537864216379058530932695⟩,⟨-5406686756939905187464897939724465475,-4986135861175238554268094533080689621⟩,⟨-2256798831484019180751457945106931157,-2101647199162032518131498159762933660⟩,⟨-331593834412025247426615770959238588,-297457156577414371008783822254732113⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P186



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P187
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨301782000186520997190031451112800283870,301782000186520997190031451112800283871⟩,⟨624688740386098464183365103803496587610,653358030403817958916418091659212614582⟩,⟨667240002412397924787159538410401427636,667541784412584445784349569861514227923⟩,⟨524795195766010300552448059385240325193,525032552254371227870653598986952328968⟩⟩
def K : DyadicBox := ⟨5066193213414823891415568890866590826648,5077453939485285653923883545968475530834⟩
def mask : ℕ := 1267650600228229049647345172479
def R : DyadicBox := ⟨-160305825901213874476746103504581049,-144741486977024817019939536555913645⟩
def obs : Array DyadicBox := #[⟨-6032025967730697266815295491936082583,-5290932078101823703759942565272877602⟩,⟨-12457316924937025606873396896854809276,-11285790678257145325289723577881004842⟩,⟨-5480456892212352646580052368378834733,-5037252886112890036544102273710778860⟩,⟨-2402959155903332005882211961407424437,-2188260366776443289627814077657740594⟩,⟨-408049269848948932885898080863111169,-378382387254343277562079593772333014⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P187
