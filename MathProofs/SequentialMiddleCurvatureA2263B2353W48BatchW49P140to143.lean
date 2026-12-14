import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P140
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨230827039912297511844500814110730591606,230827039912297511844500814110730591607⟩,⟨522361591321529269304105342332583328803,543136024913636045370110415602549082052⟩,⟨510358585246089798688191299998825338040,510589412286002096200035800812936068635⟩,⟨234838825384036925016604857268634525849,234945039235409171477489798407154939483⟩⟩
def K : DyadicBox := ⟨2281543981438805804601309724967907584686,2284965396788672107773999573800154896958⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-91788832646999180634161176959231956,-87666209708564310553259645832298501⟩
def obs : Array DyadicBox := #[⟨-2196472528864605894741554817412631379,-1978007305252511372765897413539327700⟩,⟨-5745901248441250167407883547918092903,-5571730135199130105481155873601364167⟩,⟨-3901187503056789421759122055778311972,-3757738475371747596311788114245631541⟩,⟨-1246213952799301901615249012106363601,-1192754532086596685271939360245090176⟩,⟨-129927165357210372527232252494712255,-125719456152546026071560528902790099⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P140



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P141
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨233194369525345847423737286932589696743,233194369525345847423737286932589696744⟩,⟨527718858235857652719917480328450483728,548706351493138778988053836152383556439⟩,⟨515592751020539668653883141407955819498,515825945390065014501306878694888409198⟩,⟨242138603381232889323349797574390889895,242248118805647739114993103679128289672⟩⟩
def K : DyadicBox := ⟨2335066822475944898175051518125650830700,2338617564564572876283546551724504763623⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-94156995766826100817692173489072882,-90013356665640343140452623983852817⟩
def obs : Array DyadicBox := #[⟨-2278963661304905059046112071466556831,-2051475866113097513108424400024961420⟩,⟨-5894202487105284347250763258292280843,-5720743265305861951194587954640852238⟩,⟨-3973001419324520810405581836018179430,-3824058355793557040461721884868564868⟩,⟨-1278725388236274682603330958357608303,-1236202978087148818829489217504962244⟩,⟨-135879382893296505257397741756593753,-131512568447982650386591412220333878⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P141



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P142
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨228487454328931700540911342491460157882,228487454328931700540911342491460157883⟩,⟨517067109146372438324082368058174337286,537630980035976291372764388882405751499⟩,⟨505185761521267989895954978248618409076,505414248975596921596495889591109869238⟩,⟨227770213945367717512404570352986733879,227873230776641063381926236825330916037⟩⟩
def K : DyadicBox := ⟨2230372251776710774989350495279868103235,2233671085909499185250121882000209625874⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-87276394082560262546408842565768327,-83444565692835388345152907361538422⟩
def obs : Array DyadicBox := #[⟨-2117086401854668269096338827424942456,-1907214801444337754640715507950152626⟩,⟨-5601667582050390613922591219493741045,-5427250484956117703959151823676105116⟩,⟨-3827911096743644905679418608862019344,-3690024907898701628273648094390445452⟩,⟨-1200584386039808311959500871422977085,-1161689404108798807871577326542408291⟩,⟨-124254384103915084131008680657609424,-120207024611939383978808305700482174⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P142



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P143
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨235533955108711658727326758551860130466,235533955108711658727326758551860130467⟩,⟨533013340411014483699940454602859475243,554211396370798532985399862872526886989⟩,⟨520765574745361477446119463158162748460,521001108700470189104846789916714608594⟩,⟨249499929454851579636617696048696480539,249612774289521345163364244079473819525⟩⟩
def K : DyadicBox := ⟨2389751347620651684165230352568438261949,2393435372496184293533623286236218709029⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-94304465237336286291312970945745108,-90141229850786552478035925753057993⟩
def obs : Array DyadicBox := #[⟨-2362611840947356307050564248725088394,-2125866553840066767395171141547550072⟩,⟨-6043291755063824694617299679868180233,-5870998508352337979843890720622435089⟩,⟨-4041571763312121793745640896460556149,-3887372050260132803334605263788198747⟩,⟨-1318552355697051744090037453707574202,-1272317042551603808141532079715160799⟩,⟨-141974559925219808226958412939822053,-137455059469219052028072569488475211⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P143
