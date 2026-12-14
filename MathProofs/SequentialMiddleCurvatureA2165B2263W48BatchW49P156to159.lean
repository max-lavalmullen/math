import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P156
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨217100584307027712817494442131843000615,217100584307027712817494442131843000616⟩,⟨470022765024714998249875467215440096331,491298622286803714105989922544360710395⟩,⟨480009391902838273039480211553504874359,480226492487145300752297705995636717363⟩,⟨195385724478355426178816864028719522646,195474094322081502807572547820681856223⟩⟩
def K : DyadicBox := ⟨2003837925018866387163466972038566441850,2006607243759762540946579773169178476090⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21072316189313107840936350701435601,-20077057826676371757159582334220202⟩
def obs : Array DyadicBox := #[⟨-1770066264726769038554798347935317040,-1582925014104338803144658301199318382⟩,⟨-4990927616123582263044892639900906364,-4798994646939803912181675289146274063⟩,⟨-3536418966713903415177051089338741770,-3414905504062797495458761726151626862⟩,⟨-1024098669054579515677854191692537534,-989097912689031759722017249863014588⟩,⟨-96582832375501919600326921153719156,-92887701982791316648145093088793081⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P156



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P157
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨246920825130615646450743658911477287733,246920825130615646450743658911477287734⟩,⟨534583586407782874565860021543348327941,558781827270583207918032900116673102143⟩,⟨545941944363791194302594229853276283177,546188865188921809949044973512187760468⟩,⟨287463700098024310793200687262569264360,287593715340040604013821764009408961005⟩⟩
def K : DyadicBox := ⟨2683588866467049916758179881886160714749,2688007887291233355077092781154749470716⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-29401604350395088757195522403310608,-27951454742698531362077631815823570⟩
def obs : Array DyadicBox := #[⟨-2846442030623894671510304548044894133,-2537070471769270717683298005149197823⟩,⟨-6843831415517036142730081855038757565,-6664664498561086197002839840916232566⟩,⟨-4511216441995559701179517967786613450,-4303326477688122812782191148541905143⟩,⟨-1559546157343316546254329403613931193,-1476495829637890916193415223150060237⟩,⟨-170306739461413350121278828420876839,-164017825551133663881317373650232810⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P157



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P158
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨216649606973931675129761381538352398783,216649606973931675129761381538352398784⟩,⟨469046399098562076655933391030532943365,490278060582007380818650006421291478449⟩,⟨479012281019362933711902414581297153709,479228930626336865387032175962835506111⟩,⟨194170643155988703202413916673584045193,194258463437832207817159467970134739025⟩⟩
def K : DyadicBox := ⟨1995580792494560859616852724713478060499,1998331234114172958530690746385358592081⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-9089720714468515812672861930689053,-8661009404987803061472492191210837⟩
def obs : Array DyadicBox := #[⟨-1756800378043199340062655563683392070,-1571129915395427080930151705375211309⟩,⟨-4964929132385951856000670218487818723,-4773489355299869773116088648509798605⟩,⟨-3519120669409154556524050869302913159,-3398911767245112138223523605687127155⟩,⟨-1016543269590002804236549829460994267,-982057560769041147135418309477460046⟩,⟨-95721951201275071828714536010319451,-92063818734940469930525202407626168⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P158



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P159
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨247371802463711684138476719504967889565,247371802463711684138476719504967889566⟩,⟨535559952333935796159802097728255480908,559802388975379541205372816239742334088⟩,⟨546939055247266533630172026825484003828,547186427049730245314310503544988971721⟩,⟨289041653654170460237032756833095201339,289172382579387181385941410273544362451⟩⟩
def K : DyadicBox := ⟨2696246298933532512771782193821335585060,2700697660530152406810888712975474426828⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-12804520850540976459691656200118585,-12187236750597653902036922353849979⟩
def obs : Array DyadicBox := #[⟨-2865840706740261989130394034617918659,-2554143698573028175452722351980468472⟩,⟨-6874818173413104977460043404834272009,-6696620538320380627430840992713684759⟩,⟨-4522673279002542219117547422482359088,-4313697110831140343554297927718656793⟩,⟨-1557891618473957529742948117094855632,-1492094467261450161159112665181335735⟩,⟨-171699155036867096695542764647900440,-165375594203538624244544296741667702⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P159
