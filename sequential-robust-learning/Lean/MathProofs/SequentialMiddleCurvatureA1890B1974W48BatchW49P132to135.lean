import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨188097002758045680806065881189417700455,188097002758045680806065881189417700456⟩,⟨355503335212706336723464515447999453859,371303483444382173911174049467910540701⟩,⟨415882473098039000262211663309802535705,416070570100797045943017729190991953409⟩,⟨127073642389512452647193342242993181285,127131115769154927750154533261646728638⟩⟩
def K : DyadicBox := ⟨1563593930636451312749958084180692578954,1565403429103918646034729440846084266203⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-28874225443420217178332890517224413,-27760869381074698755377248515065587⟩
def obs : Array DyadicBox := #[⟨-1050425323142894174257025740630732614,-953787428442213256749991607478887480⟩,⟨-3480601755093796024846138411778335690,-3349195585662014030538418097098115131⟩,⟨-2459667791466140386038476111395082194,-2408833025773205028346280726592190330⟩,⟨-588887080485894161638300231863678039,-575230723950484426313065253981001407⟩,⟨-48393733395662615871826192575634169,-46803178188633649025910006582220504⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P132



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨214054885421245230559740473048126549447,214054885421245230559740473048126549448⟩,⟨404563733446153485757909494060959178454,422544343821538085124927693797001808611⟩,⟨473275351666373204767586185909407800827,473489406551794449998145926382455927380⟩,⟨187277362952334816985585421179169954811,187362065513597745441933492378255965656⟩⟩
def K : DyadicBox := ⟨1949054814065861503206966430147334001796,1951699472751942092851894084725308402146⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-42791445340733045969450838058126804,-40930272877387117027649278060215900⟩
def obs : Array DyadicBox := #[⟨-1627652372627834657755872489878882282,-1470048013489459885015507206853507636⟩,⟨-4969679835175195132840595915515818613,-4771502503452475575082207740331797474⟩,⟨-3653678713844172166378421852000332319,-3552185062481662973283533371292081622⟩,⟨-972338374821720728139049954659446336,-941165413807403468731085908981724192⟩,⟨-81269252144787015898601641437885059,-78034122309188915676329125266880799⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P133



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨186966067251821355930269622058160079172,186966067251821355930269622058160079173⟩,⟨353365867105942362708209585689922549634,369071016755095356606352233942807996288⟩,⟨413381974693777017961826134370591935049,413568940761028839317756403992650095131⟩,⟨124795300581370882278997882076269936797,124851743503388689100471874786390366446⟩⟩
def K : DyadicBox := ⟨1549656206593210037662847179909916669996,1551437006790759053856930771967044570401⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-21314815180218040083172282119420009,-20489493073551115918957900012945754⟩
def obs : Array DyadicBox := #[⟨-1029462441732938887786536283945566595,-935102102756966370867606017416943300⟩,⟨-3417972891864355237840331280265245106,-3289581837058298547617646965244200700⟩,⟨-2414454221017487448069239311258275102,-2358043263350762862587809506292039237⟩,⟨-573045177678415417291298890246692390,-564030389780700696410192699885425346⟩,⟨-47283360610357100414947930719950391,-45744640505804688126135189601205337⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P134



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨215185820927469555435536732179384170730,215185820927469555435536732179384170731⟩,⟨406701201552917459773164423819036082679,424776810510824902429749509322104353024⟩,⟨475775850070635187067971714848618401483,475991035891562656623407251580797785658⟩,⟨190261451883890641893954383872122655783,190347504100934463984363228007750029220⟩⟩
def K : DyadicBox := ⟨1969129948161495867448707984103389488235,1971820128165478628951648594533393927962⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-32691766089412524111426536079502876,-31262718488973113307572900050187298⟩
def obs : Array DyadicBox := #[⟨-1657909978443721138339604779103978397,-1497249798560063092957945466990448082⟩,⟨-5035738396162813789786938039776318639,-4835126265035224813851763032614380446⟩,⟨-3707049023060479452055586021096649679,-3602170875188085981182189249797193390⟩,⟨-992131936863602170494055288521276297,-959967995703393278162302369494596555⟩,⟨-83081746799765782787158266843760770,-79752303290532573457230348951544064⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P135
