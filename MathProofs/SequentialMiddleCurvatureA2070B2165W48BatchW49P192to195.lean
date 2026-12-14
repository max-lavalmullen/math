import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P192
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨280901284645574352659713501398081758125,280901284645574352659713501398081758126⟩,⟨581465659216338910005606947894029239317,608151281257668473508279730526847006344⟩,⟨621072740351364893730626551591158767214,621353641636010468083286265092556848975⟩,⟨423224722295235090252569030235984029162,423416140080081420008449884614200213720⟩⟩
def K : DyadicBox := ⟨3918697099983670049557678531838282589753,3926494746085583750948030148178688924366⟩
def mask : ℕ := 1267650600227851098392222498815
def R : DyadicBox := ⟨-84986744917245906871888575467826103,-77685016212647693398343761471900589⟩
def obs : Array DyadicBox := #[⟨-4665720838362696388401486053602460034,-4145389050136452121864426858829969056⟩,⟨-9947535726204494013391726731911928687,-9073728566321490046969121469091107097⟩,⟨-5340580552880128923068384370347879362,-4979723609081960142776130091799588097⟩,⟨-2188261877280471566736385590271566162,-2051663952817783166067897792584406129⟩,⟨-309648669501534029396467172412198547,-272276144733041724259462303378344147⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P192



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P193
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨306859167308773902413388093256790607116,306859167308773902413388093256790607117⟩,⟨635198476329161977995713353041556556729,664350097223495498724985221900951664409⟩,⟨678465618919699098236001074190764032333,678772478087007872138414462284020822944⟩,⟨551730711567479978960993598877476159525,551980250559595528476579756090898808182⟩⟩
def K : DyadicBox := ⟨5407680681938420458367827605722598734408,5420020312834471213215951836294690519318⟩
def mask : ℕ := 1267650600228229313534430806015
def R : DyadicBox := ⟨-105373138764863306695260307532162437,-95412196894288916217201554321216936⟩
def obs : Array DyadicBox := #[⟨-6379859459438056642709656458463659095,-5571719342839839133701655349187279393⟩,⟨-13096057205972379935117135132066122702,-11994788425388480624357378797112232149⟩,⟨-5501059184428790503639046181306381984,-5043528989547395484593863144239045588⟩,⟨-2425225006040431925410449488095906266,-2192137340137106540382410765546061170⟩,⟨-435212195298994207572134366144727075,-403763261451089751092519961832892123⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P193



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P194
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨279770349139350027783917242266824136842,279770349139350027783917242266824136843⟩,⟨579124622718454557512708691492325963262,605702805886692810152180829507674256266⟩,⟨618572241947102911430241022651948166557,618852012296242261458024939894214990697⟩,⟨418133445454048983032346406205827248929,418322560535665468325441090243007632139⟩⟩
def K : DyadicBox := ⟨3866595211263481622520912094197017952607,3874242263593150802175121975930409518825⟩
def mask : ℕ := 1267650600227869112790731980799
def R : DyadicBox := ⟨-63268485573079879126922428455440457,-57989225216007463648379719440671142⟩
def obs : Array DyadicBox := #[⟨-4596069766195425806060588099808903183,-4085479569911129788949330318376909427⟩,⟨-9827259535195183690247431703483766176,-8973796364524635012634106310650081357⟩,⟨-5308703311822466863525624031407841859,-4991417770663128462873999155660152918⟩,⟨-2173313340306917831533039804904177630,-2037967364223165165674749384333854323⟩,⟨-304023607650332877577563373696291021,-267510280798538436514707498322167129⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P194



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P195
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨307990102814998227289184352388048228400,307990102814998227289184352388048228401⟩,⟨637539512827046330488611609443259832787,666798572594471162081084122920124414489⟩,⟨680966117323961080536386603129974632992,681274107426776078763675787482362681224⟩,⟨557853464973656150509162111215199068465,558105773189383720002834278610592645623⟩⟩
def K : DyadicBox := ⟨5487641528930304333088604455725122681833,5500236665611180596994360585875543122696⟩
def mask : ℕ := 1267650600228229313534430806015
def R : DyadicBox := ⟨-80053332065904403128296359729473285,-72410574735344851849237949225137342⟩
def obs : Array DyadicBox := #[⟨-6457716112335271224707166081538611055,-5633849099735009259279500937177639718⟩,⟨-13268248986046174727038692053873668560,-12138876357659755975853477666406070362⟩,⟨-5505405556562337596955904724087142247,-5045295999231565325305326423037109054⟩,⟨-2428430150363483974243723005667109636,-2191376116507634368866664977979940924⟩,⟨-441615252788664888182905518508000402,-409153224583999167923072804490249855⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P195
