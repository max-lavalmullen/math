import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P192
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨280901284645574352659713501398081758125,280901284645574352659713501398081758126⟩,⟨554499135890363772150274451759813390538,581465659216338910005606947894029239321⟩,⟨621072740351364893730626551591158767214,621353641636010468083286265092556848975⟩,⟨423224722295235090252569030235984029162,423416140080081420008449884614200213720⟩⟩
def K : DyadicBox := ⟨3918697099983670049557678531838282589753,3926494746085583750948030148178688924366⟩
def mask : ℕ := 1267650600228229401120356040703
def R : DyadicBox := ⟨-85992950032802762612926655940988340,-78608633722718411545087935077431453⟩
def obs : Array DyadicBox := #[⟨-4769689189497113969448882243569511301,-4171186687233672965250745349991486116⟩,⟨-9757576922556099508222726984070122559,-8919685074185214509928511125611115071⟩,⟨-5579688768811534957252416429118865451,-5244637105650380016022247062550648613⟩,⟨-2323831968449956420272275729737352338,-2155505494768835594478794755261531586⟩,⟨-286779483166202317587506893880805510,-275767685066244813934842014984817261⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P192



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P193
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨306859167308773902413388093256790607116,306859167308773902413388093256790607117⟩,⟨605739996267519683364028096088904658446,635198476329161977995713353041556556733⟩,⟨678465618919699098236001074190764032333,678772478087007872138414462284020822944⟩,⟨551730711567479978960993598877476159525,551980250559595528476579756090898808182⟩⟩
def K : DyadicBox := ⟨5407680681938420458367827605722598734408,5420020312834471213215951836294690519318⟩
def mask : ℕ := 1267650600228227993756746776575
def R : DyadicBox := ⟨-106720452359760020191287173548810643,-96061451134137778107086216397975694⟩
def obs : Array DyadicBox := #[⟨-6727942862680187527666314747749138158,-5802003522444069948227646949904857786⟩,⟨-12675258696242958542056100093128028305,-11574919801364780540715374146903107985⟩,⟨-5699193420504501177845647108837160968,-5205628960687306537185497494492651787⟩,⟨-2646214133374137573664258055386186372,-2402726491985406064108990218164118934⟩,⟨-444736441576768255912681309332206627,-392178181346928063349440016424987740⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P193



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P194
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨279770349139350027783917242266824136842,279770349139350027783917242266824136843⟩,⟨552266669201076954845452636234710846125,579124622718454557512708691492325963266⟩,⟨618572241947102911430241022651948166557,618852012296242261458024939894214990697⟩,⟨418133445454048983032346406205827248929,418322560535665468325441090243007632139⟩⟩
def K : DyadicBox := ⟨3866595211263481622520912094197017952607,3874242263593150802175121975930409518825⟩
def mask : ℕ := 1267650600228229401120356040703
def R : DyadicBox := ⟨-64080166743145081918474051222245620,-58629469476499049739285857838256015⟩
def obs : Array DyadicBox := #[⟨-4693438725884689461727239778487520579,-4105976564619110244766205324527366149⟩,⟨-9647805565617516315538294149487580920,-8827315120598369581410251317132864265⟩,⟨-5570176579108558779033486138576886886,-5236116468378451432331467358727643327⟩,⟨-2301301424084110015666541993690448322,-2140904189238816520585624494599994770⟩,⟨-281574697700256642238967677531089503,-270606308598306335139321044616934548⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P194



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P195
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨307990102814998227289184352388048228400,307990102814998227289184352388048228401⟩,⟨607972462956806500668849911614007202861,637539512827046330488611609443259832791⟩,⟨680966117323961080536386603129974632992,681274107426776078763675787482362681224⟩,⟨557853464973656150509162111215199068465,558105773189383720002834278610592645623⟩⟩
def K : DyadicBox := ⟨5487641528930304333088604455725122681833,5500236665611180596994360585875543122696⟩
def mask : ℕ := 1267650600228227923388002598911
def R : DyadicBox := ⟨-81205928494160662453138785975712114,-72770898979172192278715097696192436⟩
def obs : Array DyadicBox := #[⟨-6821133505608882712982536249781029612,-5877134082608321404793012313716859557⟩,⟨-12835062925046970786859009894158106756,-11706359662429089420285535808389493399⟩,⟨-5743661256761364287073177697185979674,-5157911298419654349450922907036525937⟩,⟨-2654187701265055049842994105113537946,-2405686238678745735889970067823829798⟩,⟨-451970839595701832937814213249326192,-397945462266732383055866223243566047⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P195
