import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P212
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨311836045274750576610929374800969777348,311836045274750576610929374800969777349⟩,⟨645500613718733693584623805838007439109,675125038019834998362662096444099567962⟩,⟨689469496102473524886764847684944177716,689781332147748275463375777059745147497⟩,⟨579013640155331421318149457228223032911,579275518780458210744344911528190569345⟩⟩
def K : DyadicBox := ⟨5770845731592622081704956528652503909637,5784354218885769500938636868661018835650⟩
def mask : ℕ := 1267650600228229379505128472575
def R : DyadicBox := ⟨-109864548761676463504121371204269140,-98968324590088535429685448284211144⟩
def obs : Array DyadicBox := #[⟨-6722989102094127763453898400258657972,-5843411817165484877286529452734428681⟩,⟨-13873658054677289194301626904256510812,-12644784634443368569980936344645965840⟩,⟨-5520344671019522075252182863840476852,-5052666855994002450320985966697911814⟩,⟨-2434474054180486585849691944465274318,-2184388186972064120321953541582807624⟩,⟨-472485187615120623449148188276141645,-420141561858153492168572201002687643⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P212



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P213
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨337793927937950126364603966659678626340,337793927937950126364603966659678626341⟩,⟨699233430831556761574730210985534756522,731323853985662023579367587818204226030⟩,⟨746862374670807729392139370284549442837,747200168598745679518503974251209121467⟩,⟨735978908056502361847420896580263228628,736311779566252023702620996488259729422⟩⟩
def K : DyadicBox := ⟨8238191765351870229158628966211505826088,8260135726704880237705243845562435015432⟩
def mask : ℕ := 1267650600228229390501251383295
def R : DyadicBox := ⟨-136238778697729631486378066170813233,-119291021382287896748417682787694897⟩
def obs : Array DyadicBox := #[⟨-8462936080114785772975958317717965320,-7112295371709897401580283111836703737⟩,⟨-18890433961621304107441745755222851631,-16696666766587037512707390981753146710⟩,⟨-5762760930027841371710869298042564810,-5192259269057109991390434298857695660⟩,⟨-2284410238811094477925204532950811168,-1976263699986474526620312416126020803⟩,⟨-590938218160001166824691533739455314,-536745885871943844459853595287687543⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P213



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P214
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨310705109768526251735133115669712156065,310705109768526251735133115669712156066⟩,⟨643159577220849341091725549436304163053,672676562648859335006563195424926817884⟩,⟨686968997698211542586379318745733577059,687279702807980068838114451861403289219⟩,⟨572736734990311098335091665514079918107,572995774671446471966179450075596914916⟩⟩
def K : DyadicBox := ⟨5685714141438359527979245737430242947075,5698946719121694699860157598875588152167⟩
def mask : ℕ := 1267650600228229383903174983679
def R : DyadicBox := ⟨-81773459588621480995550976598358069,-73986096781354212341308330412426743⟩
def obs : Array DyadicBox := #[⟨-6644934429230525320578651653385122403,-5782100560151950331851926995848583679⟩,⟨-13692413590786133674083444089403997671,-12493434234834495853300715949535607327⟩,⟨-5468626858534492024093429974577567865,-5093894118607136526808836656437707274⟩,⟨-2433478430733834373727175695502445481,-2187145212074707219690549241193046104⟩,⟨-465785449770600928471030738489352638,-415037979818380482472172660725124909⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P214



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P215
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨338924863444174451240400225790936247623,338924863444174451240400225790936247624⟩,⟨701574467329441114067628467387238032578,733772329356637686935466488837376976107⟩,⟨749362873075069711692524899223760043494,749701797938513886143765299449550979745⟩,⟨743395866267038019087682038529084696206,743732092348569922307531736420775824530⟩⟩
def K : DyadicBox := ⟨8372362985990851046257914081608063289589,8394787041973890431061103921361614318100⟩
def mask : ℕ := 1267650600228229390501251383295
def R : DyadicBox := ⟨-103509606389294938753908248869310599,-90481149787190528448635530115126546⟩
def obs : Array DyadicBox := #[⟨-8533767653329283313387616951737522165,-7158801239181256166460944403921824200⟩,⟨-19144781734479951262226107822765430609,-16902585008639445301635769809112267906⟩,⟨-5783680624328866068551777605647618106,-5203434600641123813517229598410398456⟩,⟨-2271017946954096375370585626781668514,-1961891024097947586021219921193706801⟩,⟨-602110483710183856846231824223203547,-535219454564601510644017340025714274⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P215
