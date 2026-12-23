import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P208
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨314976902426059740978487484916572929515,314976902426059740978487484916572929516⟩,⟨681924993752419339218425404844380392399,712792730190173193834317178366204539495⟩,⟨696413931264018087303435829150542747157,696728908166444147044414316635459320090⟩,⟨596686175271213361375130987778951463252,596956046901819970765169491165554335930⟩⟩
def K : DyadicBox := ⟨6015723673751702972768581283217320793613,6030032103479915498897473194612675695142⟩
def mask : ℕ := 1267650600228229400397107691519
def R : DyadicBox := ⟨-158088154445370287431858148019652889,-141258253222371348368926862452032929⟩
def obs : Array DyadicBox := #[⟨-6426354931950673380463712385957081272,-5454119149183022091028698746158171852⟩,⟨-14863420237362252414720171130128826876,-13374739449733039016719620945094305048⟩,⟨-5462266650783882678423852873062576039,-5085351195819634380664769669495135904⟩,⟨-2196027811897932293104139593357558992,-1951026016156685221003581408750052787⟩,⟨-477482803294635840561653591012575989,-427702782104151098699215855733605650⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P208



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P209
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨334653070786640961997045856544075474173,334653070786640961997045856544075474174⟩,⟨724523898253077682723604279417923401584,757319899190168496999314773359242798056⟩,⟨739917939509263166975468388818950873396,740252592580049807937465434675494948874⟩,⟨715639487412617124111117899669237504369,715963159727141148138305198583606223289⟩⟩
def K : DyadicBox := ⟨7878970937316119357655358623052001607067,7899639384914298752596932082887833410907⟩
def mask : ℕ := 1267650600228229357516217122815
def R : DyadicBox := ⟨-186271200272643259067402287822452128,-162144250602816650587420865408026252⟩
def obs : Array DyadicBox := #[⟨-7372721063796639909224506677159997929,-6055372517980752030970354185821752284⟩,⟨-18779282621307053133158859514061988990,-16514299664752945672555759134163563889⟩,⟨-5928260022085809066084411985517385842,-5349284579044765988589816683256537103⟩,⟨-2038362698738916870730816052818661210,-1769820473271961831069549881556624677⟩,⟨-552744071111592562014355784692616194,-491751881333408880182568301403354581⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P209



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P210
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨313271187168219598960645154791471404903,313271187168219598960645154791471404904⟩,⟨678232120219195431749796760123535591614,708932696561680952447939985293099789298⟩,⟨692642594828933533301986437243943276240,692955866016101752900947082398734747648⟩,⟨587044753746896481976603246034290438429,587310264716478976993327173327838285763⟩⟩
def K : DyadicBox := ⟨5881171281578573096669838184017054673586,5895039025091434399755084878526284699587⟩
def mask : ℕ := 1267650600228229395999061180415
def R : DyadicBox := ⟨-134625655692134372943287610151376581,-120121812628781233919051402617608044⟩
def obs : Array DyadicBox := #[⟨-6335755648741085659386848601304116982,-5390102118905347054628989987035015285⟩,⟨-14564782916085968745870645210473087995,-13130149863998208809938365779838398542⟩,⟨-5485319293631576856863948260758871023,-5023747630028273415208237997327306374⟩,⟨-2202138004646047245357575817881169891,-1960881949949851369695659091737389672⟩,⟨-468817084210273130193282409008178312,-421506854707571815707662855582149484⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P210



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P211
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨336358786044481104014888186669176998785,336358786044481104014888186669176998786⟩,⟨728216771786301590192232924138768202369,761179932818660738385691966432347548253⟩,⟨743689275944347720976917780725550344313,744025634730392202080932668912219521315⟩,⟨726638127082944119936354990377437393142,726966773906590860831848592815419047335⟩⟩
def K : DyadicBox := ⟨8071648776959656391044876683369375045363,8092999574009550689480852575199903657184⟩
def mask : ℕ := 1267650600228229357516217122815
def R : DyadicBox := ⟨-162914221611589242815928907756557358,-141482109051003983807232253899750203⟩
def obs : Array DyadicBox := #[⟨-7443643185786267100633535449668584375,-6093433599752704832806687837217395718⟩,⟨-19159936303809286503143407204248926539,-16814208158506715342346052795192353195⟩,⟨-5982075782880914184322692034500537688,-5384790642852352252866388648416830242⟩,⟨-2018120041567485195391590350904191578,-1749443482105931293701609186038137929⟩,⟨-558675999475913833606415966243163108,-494793795018288834551958994287687640⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P211
