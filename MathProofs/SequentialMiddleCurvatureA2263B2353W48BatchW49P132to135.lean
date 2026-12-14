import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨188097002758045680806065881189417700455,188097002758045680806065881189417700456⟩,⟨425663517241457375664127089131652256129,442592247489681486936673018438699849173⟩,⟨415882473098039000262211663309802535705,416070570100797045943017729190991953409⟩,⟨127073642389512452647193342242993181285,127131115769154927750154533261646728638⟩⟩
def K : DyadicBox := ⟨1563593930636451312749958084180692578954,1565403429103918646034729440846084266203⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-28088519895766700343561603735654963,-26990029470893127169523319982019585⟩
def obs : Array DyadicBox := #[⟨-1062606064583644376321604478750385076,-963582499935451275701398232860879871⟩,⟨-3348711749189951955703719041280569826,-3225636566235578962284000012824259578⟩,⟨-2348683893230366689228644940080035783,-2298499752542120596756049640568143871⟩,⟨-605742755278271181393419125007969215,-589430435653860997178827029785921452⟩,⟨-54663997595928071609360043561022511,-53060659198444351961454459454480220⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P132



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨214054885421245230559740473048126549447,214054885421245230559740473048126549448⟩,⟨484406205708277956756692690507910381397,503671145396190027507069333082241770852⟩,⟨473275351666373204767586185909407800827,473489406551794449998145926382455927380⟩,⟨187277362952334816985585421179169954811,187362065513597745441933492378255965656⟩⟩
def K : DyadicBox := ⟨1949054814065861503206966430147334001796,1951699472751942092851894084725308402146⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-40958428872892570195204254748652518,-39204346597203590849148334080126991⟩
def obs : Array DyadicBox := #[⟨-1674179153101052779446591530742277727,-1511139315096804231859210403156128982⟩,⟨-4753120328968219479598539363589642979,-4586612726939232927524616651214324321⟩,⟨-3332746372877414349798050223462202356,-3229980968875843759960281592119738465⟩,⟨-966694566096553272010737539041015324,-938671025408077773076267273613339487⟩,⟨-93632928623215613208112503114112861,-90576902277997595758807518757276923⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P133



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186966067251821355930269622058160079172,186966067251821355930269622058160079173⟩,⟨423104210190871728470200154717616259165,439931156243535650503924420702850666295⟩,⟨413381974693777017961826134370591935049,413568940761028839317756403992650095131⟩,⟨124795300581370882278997882076269936797,124851743503388689100471874786390366446⟩⟩
def K : DyadicBox := ⟨1549656206593210037662847179909916669996,1551437006790759053856930771967044570401⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-20746157631176187776295852377538225,-19939464215826151771150270553777974⟩
def obs : Array DyadicBox := #[⟨-1040586349641397089700073452600912566,-943887933408063643998724199614841841⟩,⟨-3290573580530534373805865772367726293,-3169832584483102080451761418612885267⟩,⟨-2305937252511372054076545181724305972,-2257517641607209021559977700861878778⟩,⟨-592151049050326852841030861977517533,-576387091616003047713075050567258772⟩,⟨-53351906891062705051759898589009099,-51798326197225012417419554268991563⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P134



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215185820927469555435536732179384170730,215185820927469555435536732179384170731⟩,⟨486965512758863603950619624921946378361,506332236642335863939817930818090953731⟩,⟨475775850070635187067971714848618401483,475991035891562656623407251580797785658⟩,⟨190261451883890641893954383872122655783,190347504100934463984363228007750029220⟩⟩
def K : DyadicBox := ⟨1969129948161495867448707984103389488235,1971820128165478628951648594533393927962⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-31272451030357163023060162583014724,-29928448880769198690926067652825864⟩
def obs : Array DyadicBox := #[⟨-1706025876949552139003658592794175080,-1539658656357236631955673924838716947⟩,⟨-4817478017972276361585556478247407173,-4649811643259683804990417189852723791⟩,⟨-3373786547595615418842906826982114197,-3268314240565507802685998296656536455⟩,⟨-984618862556643890925626492603504778,-955465973278813346684094920118952818⟩,⟨-95774382558299270246661402234668015,-92643148523573044822297902969783921⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P135
