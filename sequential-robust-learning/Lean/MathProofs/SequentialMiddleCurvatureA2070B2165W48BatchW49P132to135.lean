import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨188097002758045680806065881189417700455,188097002758045680806065881189417700456⟩,⟨389360795709154559268556374062094639941,407230010971168898945132632775089321488⟩,⟨415882473098039000262211663309802535705,416070570100797045943017729190991953409⟩,⟨127073642389512452647193342242993181285,127131115769154927750154533261646728638⟩⟩
def K : DyadicBox := ⟨1563593930636451312749958084180692578954,1565403429103918646034729440846084266203⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-28580998042071104310215612029327189,-27396220184445640200288939947120556⟩
def obs : Array DyadicBox := #[⟨-1064613674880190937692811970268021635,-958632481026596454278730725703887040⟩,⟨-3424386555082574046057041966398111785,-3287105759735450707004035058760905346⟩,⟨-2409522821743161200354229313693742962,-2358623804796632680876185378997774786⟩,⟨-600369301039744279740766505883268134,-583283322268682398249441315410262930⟩,⟨-51618690561712576644783208806311481,-49871766565464011344305221579606801⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P132



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨214054885421245230559740473048126549447,214054885421245230559740473048126549448⟩,⟨443093612821977627258662779209621957354,463428826936995924161838124149193979556⟩,⟨473275351666373204767586185909407800827,473489406551794449998145926382455927380⟩,⟨187277362952334816985585421179169954811,187362065513597745441933492378255965656⟩⟩
def K : DyadicBox := ⟨1949054814065861503206966430147334001796,1951699472751942092851894084725308402146⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-42051959826555598217257868184296602,-40100300445237541823606543145673665⟩
def obs : Array DyadicBox := #[⟨-1672657772390184289656554417102010290,-1498998025739006360336147010543900379⟩,⟨-4871043962000754005644874399518519176,-4676471472909108908259611883448012625⟩,⟨-3501417270249051576788256843908554997,-3389810500161863916556268697095527150⟩,⟨-976384436590502693876333663016581700,-944108594825531859033816987688135303⟩,⟨-87758264597539059365477543610810837,-84284899012383407756132787214489250⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P133



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186966067251821355930269622058160079172,186966067251821355930269622058160079173⟩,⟨387019759211270206775658117660391363885,404781535600193235589033731755916571410⟩,⟨413381974693777017961826134370591935049,413568940761028839317756403992650095131⟩,⟨124795300581370882278997882076269936797,124851743503388689100471874786390366446⟩⟩
def K : DyadicBox := ⟨1549656206593210037662847179909916669996,1551437006790759053856930771967044570401⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21114980069586350731839534431522030,-20219316174781106041392035177721325⟩
def obs : Array DyadicBox := #[⟨-1042793059501705751067733786917951252,-939305569747952794866762163881085499⟩,⟨-3363894219334332232041307291159217039,-3229473395952508466041398145761076730⟩,⟨-2363481598622592441224386832394445270,-2314478408576333109758962664216461769⟩,⟨-591497442685688737077721725814990087,-565691576700159240199641449089914887⟩,⟨-50402917715279808880249645161681176,-48712090414121543366013959404462967⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P134



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215185820927469555435536732179384170730,215185820927469555435536732179384170731⟩,⟨445434649319861979751561035611325233410,465877302307971587517937025168366729634⟩,⟨475775850070635187067971714848618401483,475991035891562656623407251580797785658⟩,⟨190261451883890641893954383872122655783,190347504100934463984363228007750029220⟩⟩
def K : DyadicBox := ⟨1969129948161495867448707984103389488235,1971820128165478628951648594533393927962⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-32118059663400635950471801379467444,-30621266021560412547838341243458468⟩
def obs : Array DyadicBox := #[⟨-1704667256981163221086322522147578540,-1527551425358171790687755599611582195⟩,⟨-4936126556716676850571179245226645438,-4739811646984266556213715919774599946⟩,⟨-3548455671496243285502527454818697541,-3433474601164389570388786636458090440⟩,⟨-995518967470303045352500894000415488,-962074627133909972905498931373541649⟩,⟨-89752348505130250855967427729728754,-86183514497754776225806051631611253⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P135
