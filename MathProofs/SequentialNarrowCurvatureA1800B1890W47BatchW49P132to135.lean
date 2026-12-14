import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨229896336704278054318524965898177189445,229896336704278054318524965898177189446⟩,⟨413813406067700497773344938616718941000,434504076371085522662012185547554888054⟩,⟨508300800453158778098258699600869765862,508530696789863056152577224566767943055⟩,⟨232009626914185287343503893724861350195,232114561164259545727648400234913300158⟩⟩
def K : DyadicBox := ⟨2260985791202508177506476705906935831334,2264357833257012461052467683388184467436⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64363639984033420394062204003643731,-61148129776247913369988661740344819⟩
def obs : Array DyadicBox := #[⟨-2062278394539799895927634815569555263,-1845427005261494250374813821451111316⟩,⟨-5959585312444986515099493895686996674,-5701757224912743748808020938646736082⟩,⟨-4511556210620843189486502637293570042,-4344629059401928972398802325463676476⟩,⟨-1272620233589164264835939433803568759,-1224360228448883109642029385289426618⟩,⟨-105953735423423200212461349524545729,-100798173388427572289991745750157207⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P132



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨261622637737077504017460578169932449324,261622637737077504017460578169932449325⟩,⟨470920747926739507231429040705878408782,494466785323076482593000492741172329225⟩,⟨578447652036678361382605338333720645455,578709274674415438886622798911890577908⟩,⟨341928902729160001931158018641255431903,342083551712755280086712590336706022339⟩⟩
def K : DyadicBox := ⟨3142369187257739904041833105626996437884,3147993153341732217586528032996264062452⟩
def mask : ℕ := 1267650600228229401131608266751
def R : DyadicBox := ⟨-91111303872251224163202569465138172,-82266187434417268301261781481915418⟩
def obs : Array DyadicBox := #[⟨-3555408609200815548420613725459358326,-2900511167519661380771015935577992054⟩,⟨-8125576631475295031094920309771068147,-7296532263463673292038479427909551110⟩,⟨-5805040794809745138849191677271967373,-5478350835660312097131020107218384868⟩,⟨-2017042264303068529622020730456708188,-1925942870553828369743413026282776983⟩,⟨-190347156313468409212069864482455915,-180234833357830743532753604956906679⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P133



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨228514082196670546136996204737751207877,228514082196670546136996204737751207878⟩,⟨411325347954006983046593168527952174178,431891615351707332198922826954349782890⟩,⟨505244635736838577508898608675167920615,505473149819035248055035604879905671827⟩,⟨227849856068319128001846613228416030013,227952908920453148412521351633313549708⟩⟩
def K : DyadicBox := ⟨2230945253311539884474846300606942009341,2234245454212423130874886135736657421596⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-47659414561812950211182329291356062,-45290787925117511127517019935928178⟩
def obs : Array DyadicBox := #[⟨-2017971515147652198672124282323850831,-1805654141683392342260263330929646842⟩,⟨-5878645404800897112125668006935938495,-5623018463196136727596697514399035341⟩,⟨-4444676328942640262350719982471718191,-4283713179605682498869194827749510870⟩,⟨-1243716901087674600212059861457420090,-1197320824561542484388475665126611002⟩,⟨-103220646935114612222951315745631873,-98232405584535435743250872636409722⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P134



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨263004892244685012198989339330358430892,263004892244685012198989339330358430893⟩,⟨473408806040433021958180810794645175604,497079246342454673056089851334377434388⟩,⟨581503816752998561971965429259422490702,581766821645243246984164418598752849136⟩,⟨347377218734510897614339211157469485388,347534331904449618056498568557359792717⟩⟩
def K : DyadicBox := ⟨3190841433572358068068196683323895114012,3196596423769682057010131289186022032840⟩
def mask : ℕ := 1267650600228229401135903234047
def R : DyadicBox := ⟨-69301851346427497824135926817215429,-62798915366132277226645831903413350⟩
def obs : Array DyadicBox := #[⟨-3633972045031669477081313450210295863,-2964261005400186242461570966345597270⟩,⟨-8175930854587738357285883001275321322,-7417403912703900202993532881321306576⟩,⟨-5846307245689445158982522816716990056,-5512439647216284309202975239415033407⟩,⟨-2052804198999253792783799647861040211,-1957574445111422553787037598179272411⟩,⟨-195127253003997177688400416173496277,-184758390883762548227393332665526042⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P135
