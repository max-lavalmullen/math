import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P192
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨280901284645574352659713501398081758125,280901284645574352659713501398081758126⟩,⟨608151281257668473508279730526847006340,635679607152934760068931653663859018640⟩,⟨621072740351364893730626551591158767214,621353641636010468083286265092556848975⟩,⟨423224722295235090252569030235984029162,423416140080081420008449884614200213720⟩⟩
def K : DyadicBox := ⟨3918697099983670049557678531838282589753,3926494746085583750948030148178688924366⟩
def mask : ℕ := 1267650600227845469628134326271
def R : DyadicBox := ⟨-83563464565503864624591692776666955,-76648315283954109670786017136279848⟩
def obs : Array DyadicBox := #[⟨-4534976466644686769211422838812802355,-3987041097309820664256251819447194922⟩,⟨-9976264298402913105365517586981627041,-9318532049032360817681216844945393883⟩,⟨-5184356331276470104134188195427679556,-4738485312440074358017778182319619694⟩,⟨-2067398066077607457933200174462183620,-1924543889336442184837105059456418721⟩,⟨-312751146041124065626325906794133322,-280303940965669474167740004944009243⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P192



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P193
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨306859167308773902413388093256790607116,306859167308773902413388093256790607117⟩,⟨664350097223495498724985221900951664405,694422295619755341161497255040117143906⟩,⟨678465618919699098236001074190764032333,678772478087007872138414462284020822944⟩,⟨551730711567479978960993598877476159525,551980250559595528476579756090898808182⟩⟩
def K : DyadicBox := ⟨5407680681938420458367827605722598734408,5420020312834471213215951836294690519318⟩
def mask : ℕ := 1267650600228229397098572808191
def R : DyadicBox := ⟨-104069702283440388749657822766589163,-93797295803356293385456945923010836⟩
def obs : Array DyadicBox := #[⟨-5987409741968528399383532645254874592,-5136559339750860023345757276530895135⟩,⟨-13496779271854373324539913379642106768,-12251545026181672587174780171293638827⟩,⟨-5356499340002107957293587257593953551,-5009131019960374353922299529607786238⟩,⟨-2213201237350711849744081455094576724,-1987950656465023276750951156157025664⟩,⟨-439182386512543022139877425320758221,-394127708446637678321220825334248752⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P193



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P194
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨279770349139350027783917242266824136842,279770349139350027783917242266824136843⟩,⟨605702805886692810152180829507674256262,633120300102349112875004719249823021676⟩,⟨618572241947102911430241022651948166557,618852012296242261458024939894214990697⟩,⟨418133445454048983032346406205827248929,418322560535665468325441090243007632139⟩⟩
def K : DyadicBox := ⟨3866595211263481622520912094197017952607,3874242263593150802175121975930409518825⟩
def mask : ℕ := 1267650600227845469078378512383
def R : DyadicBox := ⟨-62285212781018984052845797681529539,-57142636349393189854488088860148181⟩
def obs : Array DyadicBox := #[⟨-4472894286345708238309879619036343975,-3935424294759622290879761785351482617⟩,⟨-9856850103275936314100599110830088302,-9204173987449331948000532216775197061⟩,⟨-5172480353299440445483097790188510756,-4728108354665736598460261108639887009⟩,⟨-2054699385993002025566660229891119329,-1915584799820662828055912648877704892⟩,⟨-307283561847633287849938608278599040,-275698704886739909155003069407600777⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P194



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P195
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨307990102814998227289184352388048228400,307990102814998227289184352388048228401⟩,⟨666798572594471162081084122920124414485,696981602670340988355424189454153140872⟩,⟨680966117323961080536386603129974632992,681274107426776078763675787482362681224⟩,⟨557853464973656150509162111215199068465,558105773189383720002834278610592645623⟩⟩
def K : DyadicBox := ⟨5487641528930304333088604455725122681833,5500236665611180596994360585875543122696⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-79196946968826765427596857302737112,-71061072369062545526643374588847922⟩
def obs : Array DyadicBox := #[⟨-6049614759593385215058302508423660189,-5182634176697039535805912426890553519⟩,⟨-13678959855831864328246531276826806233,-12401870222048310175053539617850339820⟩,⟨-5414442641899961023037494937158191092,-4977384367190489031000900010805141842⟩,⟨-2212631663723050488982325382612329181,-1984355383271204728285363994576452576⟩,⟨-445147121641949213487076425335839251,-398585861535260751291555838978012010⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P195
