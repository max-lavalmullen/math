import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P164
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨257165211147959304498206683393351132084,257165211147959304498206683393351132085⟩,⟨532331987076275760311287834624236843413,556762682135331894238617469546605200965⟩,⟨568592281848138022245534976982699353037,568849447059285981550033183666092704173⟩,⟨324748015272975216683249255121523319748,324894893615477693036339824662509987924⟩⟩
def K : DyadicBox := ⟨2992661832185503603499441246290237161264,2997885458081089257643271567754550288626⟩
def mask : ℕ := 1267650600228229401496335155199
def R : DyadicBox := ⟨-118077513230102954030456530226629460,-107046010515628763777239074182824830⟩
def obs : Array DyadicBox := #[⟨-3332682090021389984003874763004491320,-2980237984651837605460814819130509289⟩,⟨-8012323549401276453741573050479665951,-6997406340301314913802344255645939260⟩,⟨-4952001034386233300168064450989556457,-4702154896122959297264846483266752280⟩,⟨-1786274668722566313818781643305434279,-1703315096783302489974737401272055130⟩,⟨-198044610185641288796164833393141912,-190261565833272815546880040543854277⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P164



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P165
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨268725719548036502672463164455745194711,268725719548036502672463164455745194712⟩,⟨556262239464435560531998750423392553051,581791182821499028285882751046688346553⟩,⟨594152565920708707408816056611652625505,594421291640256743911488519776108370704⟩,⟨370542097802117121331318586517519342986,370709688077016314963761516678766524967⟩⟩
def K : DyadicBox := ⟨3402454502315400899199141042783349123732,3408789193970354640593780020974227485109⟩
def mask : ℕ := 1267650600228229401492475346943
def R : DyadicBox := ⟨-130430895396266839366979974653416653,-119555070038347654458038439131565936⟩
def obs : Array DyadicBox := #[⟨-3946532905847234170032676434775799415,-3521216422680058815734690018022436652⟩,⟨-8839909858459262239225578496674481183,-7978654634598547392535100710845955653⟩,⟨-5162891399349963604450778032848844967,-4891162798803193819969054449807918120⟩,⟨-2003037206860840718251525631943436488,-1886067025959921949150100529790793246⟩,⟨-241564357085794893319929074527422891,-232987490261058613292067841235232304⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P165



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P166
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨255043691138651033931854270139184062148,255043691138651033931854270139184062149⟩,⟨527940440657007640238938339188111008645,552169591315179488462464494851333494554⟩,⟨563901601107557436023329791277735961409,564156644798696087057261645547875145474⟩,⟨316776975496429099176933165239739851841,316920248664903286919663573726958187377⟩⟩
def K : DyadicBox := ⟨2924796338465938827523467961362796140421,2929840700009495499089818222568262116096⟩
def mask : ℕ := 1267650600228229401496603590655
def R : DyadicBox := ⟨-106946493227282599346015892050815075,-97536781473964360965581120738005725⟩
def obs : Array DyadicBox := #[⟨-3227865954535180688219409339125716044,-2887274715677392943363246356098214043⟩,⟨-7787974583730091469224363139714966073,-6906926571994962685240128621472113610⟩,⟨-4903927851206751278601159083601030651,-4659564329092259692977027151666997229⟩,⟨-1756051279464805919735582765542771964,-1657648346804401209206953309061968694⟩,⟨-190739502059960837323686543063294183,-183151897975377381001092456080785482⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P166



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P167
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨270847239557344773238815577709912264647,270847239557344773238815577709912264648⟩,⟨560653785883703680604348245859518387818,586384273641651434062035725741960052964⟩,⟨598843246661289293631021242316616017134,599114093900846638404260057894325929402⟩,⟨379387566289246810754431745817240905850,379559157228319287828495260853793253624⟩⟩
def K : DyadicBox := ⟨3485672241213759956706691262448591652041,3492238216897923670043922489903226311449⟩
def mask : ℕ := 1267650600228229401488247488511
def R : DyadicBox := ⟨-123095764899938773744894275935016674,-112930180052403224999943859760300805⟩
def obs : Array DyadicBox := #[⟨-4066751019067138574067975956668772868,-3626354942953932390207281410220153480⟩,⟨-9010412992963985321639879304345508167,-8167245926641500368627609848992439048⟩,⟨-5192370137891099322113923518804904420,-4918408164957165781601503988851148202⟩,⟨-2044714413368105859473630738862929054,-1912620743347411045605747828098862161⟩,⟨-250219713476072955571281519393026286,-241568478920109205087332363470229828⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P167
