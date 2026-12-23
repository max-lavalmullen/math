import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P184
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨288099971777135528449422556796239151307,288099971777135528449422556796239151308⟩,⟨623736438897498419092999835463857762579,651970236131657700881043246029889199411⟩,⟨636989037599246653401673273076484763539,637277137571023788930122695633281002694⟩,⟨456603777188993213368086746630161529984,456810291787450469457353181160523430279⟩⟩
def K : DyadicBox := ⟨4272602756548472117174882906534471971790,4281439549107676661706600844704381166164⟩
def mask : ℕ := 1267650600228227923752739930111
def R : DyadicBox := ⟨-151820616212470927050319241218858057,-138442242785619146103725404153799928⟩
def obs : Array DyadicBox := #[⟨-4935250586865306706139010489227321096,-4315684993894613398098726135886500160⟩,⟨-10827580873816003916439404902531367909,-10043720547892038977573326674780690094⟩,⟨-5257966270939128766423449210634467939,-4794238371638819886077148016849945463⟩,⟨-2136861976217087564854975598459939377,-1969978699262051399858772845798098582⟩,⟨-347935010386607747844972424937041027,-310668276018849799657843840125268847⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P184



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P185
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨299660480177212726623679037858633213934,299660480177212726623679037858633213935⟩,⟨648764939583665553140265116963940908166,678131666641032400349385662674086963135⟩,⟨662549321671817338564954352705438036007,662848982151994551291578031743296669225⟩,⟨513804928643084018832826973067178021925,514037314409091745661787998382902661476⟩⟩
def K : DyadicBox := ⟨4931558843243597111425622102824593984568,4942399868863318764335054050162332835999⟩
def mask : ℕ := 1267650600228229313535437438975
def R : DyadicBox := ⟨-167312022273668240056749831618652734,-151510457147206851074000790324490581⟩
def obs : Array DyadicBox := #[⟨-5586218499274440708622481224250280562,-4832118385115951930408196781523271099⟩,⟨-12381645975926357956127858407971859034,-11354648776221206589597283496512148862⟩,⟨-5329104561203542009430069587832035135,-4909923185614482924043537269491655605⟩,⟨-2202850756599399981910546755915670956,-1998514298891245556964640192442097948⟩,⟨-404228584375243177486032928454252529,-362369760857299735367447738899937276⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P185



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P186
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨285978451767827257883070143542072081371,285978451767827257883070143542072081372⟩,⟨619143348077346013316846860768586056168,647169236350593084589387734835709120145⟩,⟨632298356858666067179468087371521371911,632584335310433894437351157515063443996⟩,⟨446590812742601512026062384955677097553,446792798637102914790434190647651623614⟩⟩
def K : DyadicBox := ⟨4164157946676635075388303773715164257816,4172673387473024614954616833530207831820⟩
def mask : ℕ := 1267650600228223490521856737279
def R : DyadicBox := ⟨-138076895991609315851509517377102830,-126245225300542966079728346237586430⟩
def obs : Array DyadicBox := #[⟨-4816519359163504433415720223680557866,-4218987998490427915102155973937076087⟩,⟨-10567886956270474254844280951856440624,-9823127212287540984573302478065325830⟩,⟨-5227166898443290251825239439298957946,-4787967467309449745350765766661291970⟩,⟨-2118511892144363396943469472438004251,-1958722214489003554827478943838543835⟩,⟨-337141858951198110991541041131041559,-301814536098449200836094218031731021⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P186



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P187
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨301782000186520997190031451112800283870,301782000186520997190031451112800283871⟩,⟨653358030403817958916418091659212614578,682932666422097016641041173868267042401⟩,⟨667240002412397924787159538410401427636,667541784412584445784349569861514227923⟩,⟨524795195766010300552448059385240325193,525032552254371227870653598986952328968⟩⟩
def K : DyadicBox := ⟨5066193213414823891415568890866590826648,5077453939485285653923883545968475530834⟩
def mask : ℕ := 1267650600228229379506135105535
def R : DyadicBox := ⟨-157859414861848336589059675771048158,-142671202189425714193793380065208305⟩
def obs : Array DyadicBox := #[⟨-5705198713553784579829334092987800107,-4923644331761711547046318954812638389⟩,⟨-12693689831145843882272281111882604337,-11616312031949250895064493767839704568⟩,⟨-5349276101333295912738162715309794161,-4926032157420581779342716771311093637⟩,⟨-2208407797509455754500444225078227511,-1997642817630396674808976783038447753⟩,⟨-415536554311545895043523498388385648,-371123770948821008131387784032758157⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P187
