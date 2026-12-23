import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P136
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186165823677851488866278568728954981391,186165823677851488866278568728954981392⟩,⟨421293258982977919304388401033625122887,438048183113984553302353472219231071216⟩,⟨411612636151729641883341915459719463855,411798801975407493372208194028448418840⟩,⟨123199720098848506341978306392446776206,123255441365288510189260974102257923555⟩⟩
def K : DyadicBox := ⟨1539919310278681757607828726684905195413,1541680129232452375806804550956560674207⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13261345635560398456358030917478644,-12747812527568176428445968759717648⟩
def obs : Array DyadicBox := #[⟨-1025208397430014210403138612585932291,-930134487477461663045578676240707055⟩,⟨-3249604791287229090752429051356020826,-3130523165311224093985695318989804113⟩,⟨-2275789482781315535826352342004104169,-2228589918053413335573771631931127368⟩,⟨-582654952905132087816605116609396782,-567269745020952435161707685436344407⟩,⟨-52440155617551641797600770620931037,-50921091732808754333451989712246344⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P136



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P137
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215986064501439422499527785508589268510,215986064501439422499527785508589268511⟩,⟨488776463966757413116431378605937514637,508215209771886961141388879301710548807⟩,⟨477545188612682563146455933759490872675,477761174677184002568955461544999461947⟩,⟨192392016351905633162553957985053549573,192479032189242542087548328838959046437⟩⟩
def K : DyadicBox := ⟨1983524500498721465803078156977906307002,1986247435193626323292850320396686034500⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-20465688980586617920639929915358080,-19583997233027814104910180050405942⟩
def obs : Array DyadicBox := #[⟨-1728847649223767868146622737991555380,-1560093904983455318058173119982889101⟩,⟨-4863207072175707658825331100839804766,-4694771503154393994099022201243657275⟩,⟨-3402635916608905845248884338180435612,-3295236697077097537942769669719827843⟩,⟨-997386079299775209908131967139882182,-967412309106714580170320690407829317⟩,⟨-97314956494785458089371710582347065,-94130083047882596518864596431843673⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P137



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P138
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨185714846344755451178545508135464379560,185714846344755451178545508135464379561⟩,⟨420272697278181586017048484910555890943,436987033449209576623117580642747685108⟩,⟨410615525268254302555764118487511743207,410801240114599058006942663995647207590⟩,⟨122306551898411344342883947634792631211,122361869199134280274291855345165671758⟩⟩
def K : DyadicBox := ⟨1534477337476051451998841235377077675880,1536227013162426516015081838540453030700⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-5709591553236385320086183848024843,-5489010236756071556511083042471426⟩
def obs : Array DyadicBox := #[⟨-1016615376304457512168856035601699637,-922449434022869877258106123919399817⟩,⟨-3226579752107129114685407492834697407,-3108435680182535638484779327126010577⟩,⟨-2258838685881823098841247052192014696,-2212316291807871399909791835641199347⟩,⟨-577347752849034853660591483846978925,-562172644024186315775833583520212218⟩,⟨-51932345635212414423465521006289556,-50432482492787977473483627868120461⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P138



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P139
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨216437041834535460187260846102079870342,216437041834535460187260846102079870343⟩,⟨489797025671553746403771294729006746583,509276359436661937820624770878193934918⟩,⟨478542299496157902474033730731698593326,478758736537992437934220991577800673199⟩,⟨193599673821618298100086889329379426158,193687235863147750066663138487827811250⟩⟩
def K : DyadicBox := ⟨1991706585307057291689780965356886855034,1994448180542443606352240319391593777099⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-8929090985262908638018593404077022,-8543897231846355377516277739141911⟩
def obs : Array DyadicBox := #[⟨-1741814309424046250891789499331542291,-1571703728702272754688148366868996941⟩,⟨-4889048738237858435903552039412934966,-4720198587981492351385296127005809319⟩,⟨-3418821540518258345789783884642166809,-3310332626099303431263477584267333728⟩,⟨-1004610851742788838906090879666339279,-974166447995293392929146143665239625⟩,⟨-98192470629807238662498809928974356,-94977223734217676863078744151775892⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P139
