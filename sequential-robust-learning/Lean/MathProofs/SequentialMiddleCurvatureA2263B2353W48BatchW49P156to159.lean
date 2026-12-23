import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P156
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217100584307027712817494442131843000615,217100584307027712817494442131843000616⟩,⟨491298622286803714105989922544360710391,510837674874436208259564422336226580450⟩,⟨480009391902838273039480211553504874359,480226492487145300752297705995636717363⟩,⟨195385724478355426178816864028719522646,195474094322081502807572547820681856223⟩⟩
def K : DyadicBox := ⟨2003837925018866387163466972038566441850,2006607243759762540946579773169178476090⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-20753809060379023749573859140538871,-19856771798827372568196302040400944⟩
def obs : Array DyadicBox := #[⟨-1761031499043838285123876432811519333,-1588908725035015547768003751991430279⟩,⟨-4927165713049827451791708849632343145,-4757730610333556711025038337339924549⟩,⟨-3442538177882344508358966930210880606,-3332441451791370552476591055069239630⟩,⟨-1015279060150981441589989982998973893,-984131592340299761073292280382037020⟩,⟨-99495906850317761111413865749794347,-96235790722544047454322721278531557⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P156



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P157
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246920825130615646450743658911477287733,246920825130615646450743658911477287734⟩,⟨558781827270583207918032900116673102139,581004701532338616098599829418706058039⟩,⟨545941944363791194302594229853276283177,546188865188921809949044973512187760468⟩,⟨287463700098024310793200687262569264360,287593715340040604013821764009408961005⟩⟩
def K : DyadicBox := ⟨2683588866467049916758179881886160714749,2688007887291233355077092781154749470716⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-28854112852636199357341101798771079,-27569056850120288179691420744683042⟩
def obs : Array DyadicBox := #[⟨-2798855145798304577864214446813814628,-2511601792884627952299894843881357264⟩,⟨-6811855126264116938067944134285190136,-6651723011628246489162134440909127638⟩,⟨-4338999855708596053231524568010900687,-4163055280292321320118911290509600018⟩,⟨-1510252469996770878057074609089656339,-1442411243272678114762724892436472708⟩,⟨-174720364849126113398030751965278106,-169580391453689677521280750241026666⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P157



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P158
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨216649606973931675129761381538352398783,216649606973931675129761381538352398784⟩,⟨490278060582007380818650006421291478445,509776525209661231580328530759743194339⟩,⟨479012281019362933711902414581297153709,479228930626336865387032175962835506111⟩,⟨194170643155988703202413916673584045193,194258463437832207817159467970134739025⟩⟩
def K : DyadicBox := ⟨1995580792494560859616852724713478060499,1998331234114172958530690746385358592081⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-8952930397589763553377291317627859,-8566466936389023745703272740821331⟩
def obs : Array DyadicBox := #[⟨-1747952501084310693703281285369747251,-1577199376724839344828345421867212770⟩,⟨-4901247068464531389912977640033451536,-4732206287439370903548077795095831536⟩,⟨-3426431975626283159086583040341267126,-3317428562198995711309698563040160527⟩,⟨-1008023508568977852240460761348545630,-977355256672328796829375120867614531⟩,⟨-98608425028168744267849559993214694,-95378827099173775606584873181379238⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P158



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P159
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨247371802463711684138476719504967889565,247371802463711684138476719504967889566⟩,⟨559802388975379541205372816239742334084,582065851197113592777835720995189444149⟩,⟨546939055247266533630172026825484003828,547186427049730245314310503544988971721⟩,⟨289041653654170460237032756833095201339,289172382579387181385941410273544362451⟩⟩
def K : DyadicBox := ⟨2696246298933532512771782193821335585060,2700697660530152406810888712975474426828⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-12573511218366347448373575861015321,-12013428087566260733727357408608849⟩
def obs : Array DyadicBox := #[⟨-2817080991494987860753301396267944517,-2527621293708746062220711395119472863⟩,⟨-6843990209580315303923935475866391011,-6684553020289524134617091800820400439⟩,⟨-4349500736687130876342993333534290186,-4172869307898329562999370313230127281⟩,⟨-1517695494239269082805405520875522586,-1448834924609105600358387521582216215⟩,⟨-176123091901258630781925630117490965,-170964805634554306672120167055828351⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P159
