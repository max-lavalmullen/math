import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨233735162111433699656651544928358819871,233735162111433699656651544928358819872⟩,⟨420723291800580659381972780871045875767,441759456390609692351071419914598169559⟩,⟨516788443428379909940856565836601350734,517022178590491343640513217381529709558⟩,⟨243827117607403636292108957199991415053,243937396719844795783873818781719136190⟩⟩
def K : DyadicBox := ⟨2347546631966015362360031204667476364440,2351127689816922536823179835529550878381⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-95559700805029198913141571778109326,-90538871623522697839981178231034991⟩
def obs : Array DyadicBox := #[⟨-2190491308994221166681212566147670685,-1960717083473979005531319035492332582⟩,⟨-6183900080914131118681865406617119889,-5921081217419338829925753538946806617⟩,⟨-4694436005124571739687439806199471712,-4510306677123960186577912772970613426⟩,⟨-1370182699243753722365372032168819216,-1287918691228864473968724353252602774⟩,⟨-113901837812910494254576619229076800,-108259614061781802953198360452605745⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P128



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨257783812329921858679333999139750818898,257783812329921858679333999139750818899⟩,⟨464010862193859345622801198451551474015,487211405303552312903941258374129047720⟩,⟨569960009061457229540007472097989060583,570217792873787151398686806097128811405⟩,⟨327097164188855555932105549559474111143,327245105013907050982278369798985406545⟩⟩
def K : DyadicBox := ⟨3012853035331845812528292799037542638339,3018130266519664863358927322795918973719⟩
def mask : ℕ := 1267650600228229401130200031231
def R : DyadicBox := ⟨-125090429003627792717898740823001691,-112528643731834665661000131790343493⟩
def obs : Array DyadicBox := #[⟨-3296360699471292401077789584155934455,-2777812536044796760849598535632226003⟩,⟨-7971246759294051899312634309228698322,-6980643217799986273124677542451141368⟩,⟨-5682405434947546308105227331270288387,-5375899608837195349843006625123281026⟩,⟨-1922561520612960987140635232875580840,-1834580375458186174430059017999981898⟩,⟨-177610773584377157122500262010577305,-168198726189268539520690947790777809⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P129



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨231650399018517970523733141442123623124,231650399018517970523733141442123623125⟩,⟨416970718233332346942719654595822521622,437819254144998964289855637325613647707⟩,⟨512179032229943232827973975728535330727,512410682628961750798497708869977454353⟩,⟨237360807314855825647406603082785343528,237468161818390360168278338317105915831⟩⟩
def K : DyadicBox := ⟨2299956953302775085477003880013973501338,2303422732583747897202040568996517043689⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-80395343031187407273396613061429771,-76353386281982935746694074831302211⟩
def obs : Array DyadicBox := #[⟨-2119902264950021843563492084226727465,-1897207474233754004360368652331321421⟩,⟨-6062163584022536592721323976796987634,-5801843198433292558909678275061874512⟩,⟨-4595677797647323537384146724977883822,-4421004502517214228261621611753933998⟩,⟨-1309877206752036404142772126047226184,-1259164088346446646727165122330202821⟩,⟨-109519080889283797061581483046360032,-104145178107413492386874846559635816⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P130



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨259868575422837587812252402625986015645,259868575422837587812252402625986015646⟩,⟨467763435761107658062054324726774828160,491151607549163040965157040963113569572⟩,⟨574569420259893906652890062206055080590,574829288835316744240702314608681066610⟩,⟨335097470534732326308426681200758369543,335249029770614159110918054643182954973⟩⟩
def K : DyadicBox := ⟨3082275111122293711676063062260620207632,3087737581402455473219123850365152807809⟩
def mask : ℕ := 1267650600228229401130198982655
def R : DyadicBox := ⟨-110466327269519088578101356379357501,-98448691908931451260211249744365205⟩
def obs : Array DyadicBox := #[⟨-3406718045329824932801973265867640545,-2870896075335267307196121677112524623⟩,⟨-8172165304561869687961167642830391845,-7039448623319840097912633847167501357⟩,⟨-5750446907358832678666248187273146953,-5432942307789666158649038398662300374⟩,⟨-1993661724852506450589051472456641933,-1867281801563675779228280728492218417⟩,⟨-184430303051850839493831841218005502,-174640368023908791102023168340393196⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P131
