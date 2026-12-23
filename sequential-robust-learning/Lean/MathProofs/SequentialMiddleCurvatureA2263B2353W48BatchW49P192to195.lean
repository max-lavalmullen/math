import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P192
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨280901284645574352659713501398081758125,280901284645574352659713501398081758126⟩,⟨635679607152934760068931653663859018636,660960722771036451808305868789686376871⟩,⟨621072740351364893730626551591158767214,621353641636010468083286265092556848975⟩,⟨423224722295235090252569030235984029162,423416140080081420008449884614200213720⟩⟩
def K : DyadicBox := ⟨3918697099983670049557678531838282589753,3926494746085583750948030148178688924366⟩
def mask : ℕ := 1267650600228227923753054502911
def R : DyadicBox := ⟨-81905038405562619462895107837027671,-75434930781582586544209724345539507⟩
def obs : Array DyadicBox := #[⟨-4310784186652903368803911468516745257,-3798711506888389828257500442182823975⟩,⟨-10073413366300257640972587237596210013,-9409849109035370266264097069470119054⟩,⟨-5005878255786972458586854802171684630,-4621747228178928153631247261258108788⟩,⟨-1939705418845861843828048584540373192,-1808404296320080764659468697465242224⟩,⟨-307843045485124975542772914250266615,-289642953372746917710435037659559678⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P192



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P193
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨306859167308773902413388093256790607116,306859167308773902413388093256790607117⟩,⟨694422295619755341161497255040117143902,722039620677544992378702183433228298547⟩,⟨678465618919699098236001074190764032333,678772478087007872138414462284020822944⟩,⟨551730711567479978960993598877476159525,551980250559595528476579756090898808182⟩⟩
def K : DyadicBox := ⟨5407680681938420458367827605722598734408,5420020312834471213215951836294690519318⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-101926979416306531052101608302216654,-92097259005860829095159249838112020⟩
def obs : Array DyadicBox := #[⟨-5463351730377242608454835558750190258,-4679111282206303436549944587510363387⟩,⟨-13665706949651160387189201106443572275,-12454791095697401799415793003535470243⟩,⟨-5369831231875767165255461504429421802,-4987019737326089091120233009357317961⟩,⟨-2007491831832569892659641999903522490,-1816191115909316741851117379807758725⟩,⟨-420626982863282413254248720386620207,-393085810843054337413617955627591725⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P193



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P194
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨279770349139350027783917242266824136842,279770349139350027783917242266824136843⟩,⟨633120300102349112875004719249823021672,658299631524890615375557271053837193992⟩,⟨618572241947102911430241022651948166557,618852012296242261458024939894214990697⟩,⟨418133445454048983032346406205827248929,418322560535665468325441090243007632139⟩⟩
def K : DyadicBox := ⟨3866595211263481622520912094197017952607,3874242263593150802175121975930409518825⟩
def mask : ℕ := 1267650600228227994121798680575
def R : DyadicBox := ⟨-60928037452393858134028231119787170,-56355344346639473995740030841263721⟩
def obs : Array DyadicBox := #[⟨-4258103311738177660241352654487770682,-3755748947747330755496108593924086785⟩,⟨-9942690697600871520568004423709853234,-9296780821677590349395219353015165970⟩,⟨-4953662838527393515969950442643520219,-4642710872775248864761936837084142552⟩,⟨-1930524955898310027504831040987217982,-1802229542964029782043113382001588102⟩,⟨-302811631784205918001166798878400382,-285153944440028356768941802337082400⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P194



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P195
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨307990102814998227289184352388048228400,307990102814998227289184352388048228401⟩,⟨696981602670340988355424189454153140868,724700711923690828811450781169077481428⟩,⟨680966117323961080536386603129974632992,681274107426776078763675787482362681224⟩,⟨557853464973656150509162111215199068465,558105773189383720002834278610592645623⟩⟩
def K : DyadicBox := ⟨5487641528930304333088604455725122681833,5500236665611180596994360585875543122696⟩
def mask : ℕ := 1267650600228229398198147350527
def R : DyadicBox := ⟨-77432536798677781892262885426810401,-69882237095234636459329445812747072⟩
def obs : Array DyadicBox := #[⟨-5508666934249976332752890120186324663,-4710471003070778741271194509991069483⟩,⟨-13849647175431936166847625701000882114,-12607983935531590114242590994294515010⟩,⟨-5393571873725383285803904959366717539,-5004770829491226010564130148522624291⟩,⟨-2004040766541953602112486644456790216,-1810866877611647138473019117153056252⟩,⟨-425501890923465222773728872419807032,-396926476234512938008112236615904395⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P195
