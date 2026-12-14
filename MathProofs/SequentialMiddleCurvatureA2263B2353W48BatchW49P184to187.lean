import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P184
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨288099971777135528449422556796239151307,288099971777135528449422556796239151308⟩,⟨651970236131657700881043246029889199406,677899233591599898441491276141550723028⟩,⟨636989037599246653401673273076484763539,637277137571023788930122695633281002694⟩,⟨456603777188993213368086746630161529984,456810291787450469457353181160523430279⟩⟩
def K : DyadicBox := ⟨4272602756548472117174882906534471971790,4281439549107676661706600844704381166164⟩
def mask : ℕ := 1267650600228229313535752011775
def R : DyadicBox := ⟨-148524714107027827162107682183549298,-136423714626655767069846282283663875⟩
def obs : Array DyadicBox := #[⟨-4644364553586934565933599368728348688,-4066291918526719607268557586554038755⟩,⟨-10953320170730437421761398289419283224,-10166233624392274896141191440904280031⟩,⟨-5071515051200941855338497290020414639,-4733847712731898552298780370925214748⟩,⟨-1986511732267080400866777538572766869,-1836384475822231940719151821934084458⟩,⟨-339595865714319707055209552005750580,-319014962961692760413924317824700432⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P184



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P185
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨299660480177212726623679037858633213934,299660480177212726623679037858633213935⟩,⟨678131666641032400349385662674086963131,705101109856981545745516776081363952390⟩,⟨662549321671817338564954352705438036007,662848982151994551291578031743296669225⟩,⟨513804928643084018832826973067178021925,514037314409091745661787998382902661476⟩⟩
def K : DyadicBox := ⟨4931558843243597111425622102824593984568,4942399868863318764335054050162332835999⟩
def mask : ℕ := 1267650600228229395999124094975
def R : DyadicBox := ⟨-163801880879864069283716825360820797,-148992811403191086347070258679031998⟩
def obs : Array DyadicBox := #[⟨-5162084617862215641968553459192327560,-4462731369391913492696240546017714878⟩,⟨-12550172095463541448308601927373655989,-11520608631182570050512081338778323635⟩,⟨-5241209859230868386067015166157256755,-4878896282511650061941636576562736390⟩,⟨-2017027189239703551352702061004272708,-1839539735979791667829156786964843453⟩,⟨-390097718457731875787514486919225008,-366004419072860386007923087037236583⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P185



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P186
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨285978451767827257883070143542072081371,285978451767827257883070143542072081372⟩,⟨647169236350593084589387734835709120141,672907297009697537798864047754495607469⟩,⟨632298356858666067179468087371521371911,632584335310433894437351157515063443996⟩,⟨446590812742601512026062384955677097553,446792798637102914790434190647651623614⟩⟩
def K : DyadicBox := ⟨4164157946676635075388303773715164257816,4172673387473024614954616833530207831820⟩
def mask : ℕ := 1267650600228229049652961345535
def R : DyadicBox := ⟨-135143976255211480788925842951849208,-124369552060817597758397265131760433⟩
def obs : Array DyadicBox := #[⟨-4546544238360646942295134395414913632,-3988674501326592485253082296330603875⟩,⟨-10685227072340653087004324946895149856,-9936606047793063627216117196189034924⟩,⟨-5040718642802291598011907775604808490,-4711235099061342086907118191329234087⟩,⟨-1974859165309629480144232089643172516,-1830198397129749621246978600051893085⟩,⟨-329902135569704580277933286142076650,-310554043720015443009006467623201621⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P186



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P187
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨301782000186520997190031451112800283870,301782000186520997190031451112800283871⟩,⟨682932666422097016641041173868267042396,710093046438883906388144004468419067949⟩,⟨667240002412397924787159538410401427636,667541784412584445784349569861514227923⟩,⟨524795195766010300552448059385240325193,525032552254371227870653598986952328968⟩⟩
def K : DyadicBox := ⟨5066193213414823891415568890866590826648,5077453939485285653923883545968475530834⟩
def mask : ℕ := 1267650600228229395999124094975
def R : DyadicBox := ⟨-154533667962265607406444069837817054,-140271163801275763746289681178007952⟩
def obs : Array DyadicBox := #[⟨-5252980723491389496349859167895394573,-4529335899235146294046121117078149958⟩,⟨-12869056542621566634838315343530001815,-11788581435438180119876126053532980868⟩,⟨-5278313549335057026436797664927928838,-4907402776421996481228751947085830660⟩,⟨-2016477592869372568814951763275609694,-1834603985805546375518512740509845419⟩,⟨-399678886515990088018243277437634335,-373878848970210660979546705206200175⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P187
