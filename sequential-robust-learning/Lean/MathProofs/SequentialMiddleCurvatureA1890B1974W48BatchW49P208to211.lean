import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P208
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨314976902426059740978487484916572929515,314976902426059740978487484916572929516⟩,⟨595306345585252910449341346492322836782,621764405389041928691534295225314962866⟩,⟨696413931264018087303435829150542747157,696728908166444147044414316635459320090⟩,⟨596686175271213361375130987778951463252,596956046901819970765169491165554335930⟩⟩
def K : DyadicBox := ⟨6015723673751702972768581283217320793613,6030032103479915498897473194612675695142⟩
def mask : ℕ := 1267650600228227993846941048831
def R : DyadicBox := ⟨-161389230617141802856259379639278546,-146279395831836653378097035760147035⟩
def obs : Array DyadicBox := #[⟨-7734561503172360206535693114558553759,-6471720463643994618649371806189267647⟩,⟨-13006432646437818908518595470131550624,-12268470817489158371087102614245382990⟩,⟨-5893502297950601286992830397565881633,-5391902879667963065884447278427899556⟩,⟨-2916827821913797204264838395574179606,-2662403290989310092296556531995637826⟩,⟨-488670091119922567017895774868108156,-433045607038770146182454281311914740⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P208



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P209
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨334653070786640961997045856544075474173,334653070786640961997045856544075474174⟩,⟨632494303786751418174416668868302646186,660605161732829258982168520818004986021⟩,⟨739917939509263166975468388818950873396,740252592580049807937465434675494948874⟩,⟨715639487412617124111117899669237504369,715963159727141148138305198583606223289⟩⟩
def K : DyadicBox := ⟨7878970937316119357655358623052001607067,7899639384914298752596932082887833410907⟩
def mask : ℕ := 1267650600228229383543739219967
def R : DyadicBox := ⟨-188843137945225024236297600424010036,-168348344038776951670943934282106707⟩
def obs : Array DyadicBox := #[⟨-9639201656117338035227458713346190750,-8168670794440048983795054650867451598⟩,⟨-16280407660965582816757931137557061804,-14791747057065093174728131125106367377⟩,⟨-5662616206195901593984745826358583723,-5215070946422795689104492410749344063⟩,⟨-2946134637479209522211127911145813669,-2609920841640972268494678166942888178⟩,⟨-621734905802084560561168716618841234,-549911101486400910455951771810249296⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P209



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P210
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨313271187168219598960645154791471404903,313271187168219598960645154791471404904⟩,⟨592082543747935042035619342555880955265,618397323470065488348313535558364553282⟩,⟨692642594828933533301986437243943276240,692955866016101752900947082398734747648⟩,⟨587044753746896481976603246034290438429,587310264716478976993327173327838285763⟩⟩
def K : DyadicBox := ⟨5881171281578573096669838184017054673586,5895039025091434399755084878526284699587⟩
def mask : ℕ := 1267650600228223490247313678335
def R : DyadicBox := ⟨-137438412628723636058067778985310707,-124478489915825577761950060769507259⟩
def obs : Array DyadicBox := #[⟨-7567062708265357151583868174199453071,-6340235461030725383444243807749056551⟩,⟨-12776180185765926774367540289318326993,-12067979422565759485288190159867941062⟩,⟨-5940164637617529831977557277058925961,-5378218801997470076701242581386170802⟩,⟨-2903566424897848339208653024652956413,-2656932814726539498464961032352355748⟩,⟨-476927972081321514242904033893474607,-423341623424583060701206989727729637⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P210



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P211
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨336358786044481104014888186669176998785,336358786044481104014888186669176998786⟩,⟨635718105624069286588138672804744527702,663972243651805699325389280484955395605⟩,⟨743689275944347720976917780725550344313,744025634730392202080932668912219521315⟩,⟨726638127082944119936354990377437393142,726966773906590860831848592815419047335⟩⟩
def K : DyadicBox := ⟨8071648776959656391044876683369375045363,8092999574009550689480852575199903657184⟩
def mask : ℕ := 1267650600228229379145692708863
def R : DyadicBox := ⟨-165243810793181783891426208632508330,-146805562255367281898448995603448245⟩
def obs : Array DyadicBox := #[⟨-9823095773656708304763495469860035137,-8309461294418738502581791868671119710⟩,⟨-16593770340920400202135253130799571218,-15054823014605694958543316469127573388⟩,⟨-5691805141334373658050591896583939434,-5154963574147494232818355248670922805⟩,⟨-2937719020012617607576392864843531667,-2595600611974134662359557937099720427⟩,⟨-618865920852338364082855236167646806,-570804140296104227979816794998424572⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P211
