import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨188097002758045680806065881189417700455,188097002758045680806065881189417700456⟩,⟨371303483444382173911174049467910540698,389360795709154559268556374062094639944⟩,⟨415882473098039000262211663309802535705,416070570100797045943017729190991953409⟩,⟨127073642389512452647193342242993181285,127131115769154927750154533261646728638⟩⟩
def K : DyadicBox := ⟨1563593930636451312749958084180692578954,1565403429103918646034729440846084266203⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-28790835437388743575177970833352728,-27552840999838959788552932652252264⟩
def obs : Array DyadicBox := #[⟨-1061544148196026754058163187419316925,-953635374534567551011038825583574408⟩,⟨-3458636736963505512848552868597125931,-3315629677177694195202029718307461711⟩,⟨-2436133678976671131436960539403893721,-2385967092944815796052966178917054162⟩,⟨-599603937938008768987117073492904012,-575417861041745828530813386726776818⟩,⟨-50027259373961212602593574045133320,-48243122439859228352616597470247701⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P132



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨214054885421245230559740473048126549447,214054885421245230559740473048126549448⟩,⟨422544343821538085124927693797001808608,443093612821977627258662779209621957358⟩,⟨473275351666373204767586185909407800827,473489406551794449998145926382455927380⟩,⟨187277362952334816985585421179169954811,187362065513597745441933492378255965656⟩⟩
def K : DyadicBox := ⟨1949054814065861503206966430147334001796,1951699472751942092851894084725308402146⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-42517314729016990490418764516946777,-40487660014200975949074613787339642⟩
def obs : Array DyadicBox := #[⟨-1658348004065199917254774247272805271,-1481984793130349637891438053050900418⟩,⟨-4928317675758200295754812336447020679,-4719475184456098807687277000402214005⟩,⟨-3584109842469163606790540718058487294,-3470687370454096223656516114818067510⟩,⟨-976841442770851976476567974005246196,-942874204193426079236374510116017879⟩,⟨-84581921786771510185830983653058977,-80984360677343450478551563404511505⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P133



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186966067251821355930269622058160079172,186966067251821355930269622058160079173⟩,⟨369071016755095356606352233942807996285,387019759211270206775658117660391363889⟩,⟨413381974693777017961826134370591935049,413568940761028839317756403992650095131⟩,⟨124795300581370882278997882076269936797,124851743503388689100471874786390366446⟩⟩
def K : DyadicBox := ⟨1549656206593210037662847179909916669996,1551437006790759053856930771967044570401⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21259329788779175118133019791406668,-20337166345337539472807129686796887⟩
def obs : Array DyadicBox := #[⟨-1040034571113453476297990004568814824,-934667183794986786197543225496090560⟩,⟨-3396954058345152611332828208282763022,-3257078291480690551064153856564948421⟩,⟨-2388484542292880595291442426684514861,-2340231053051755779240019815545444600⟩,⟨-588404488808095686728170569959460520,-559916951770991496776983422083564663⟩,⟨-48863190988343669504170559895485314,-47136940803268270286747375036607601⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P134



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215185820927469555435536732179384170730,215185820927469555435536732179384170731⟩,⟨424776810510824902429749509322104353020,445434649319861979751561035611325233414⟩,⟨475775850070635187067971714848618401483,475991035891562656623407251580797785658⟩,⟨190261451883890641893954383872122655783,190347504100934463984363228007750029220⟩⟩
def K : DyadicBox := ⟨1969129948161495867448707984103389488235,1971820128165478628951648594533393927962⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-32478385886171822226735308407458525,-30920890107091613474289934714171788⟩
def obs : Array DyadicBox := #[⟨-1689753131249618728008310957912227352,-1509928665320576886788046559624983961⟩,⟨-4993899376644085758632403533588521850,-4782866424383910099028812818290467814⟩,⟨-3634454712674307122819523172188700930,-3517400924693969896649235246514237872⟩,⟨-996411300743064139620434443209233575,-961289012696705627205637577157499479⟩,⟨-86488921218968404183461487904122215,-82788934552048817801576069087334288⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P135
