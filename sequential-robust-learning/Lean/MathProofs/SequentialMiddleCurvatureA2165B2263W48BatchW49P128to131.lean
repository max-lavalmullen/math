import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨191237859909354845173623991305020852621,191237859909354845173623991305020852622⟩,⟨414029966703753239800895941175370145924,432771276974870014627911092323262189484⟩,⟨422826908259583562678882644775401105144,423018146119492917524056268766706126001⟩,⟨133546182370997183213333906685795448213,133606583177135128569830213292166228613⟩⟩
def K : DyadicBox := ⟨1603417138170887348303481953617991025539,1605309251371665352010971535694258111555⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-42401982828238575595281969703906703,-40580706873185224978631748130893489⟩
def obs : Array DyadicBox := #[⟨-1130538884433152549997642600218352456,-1015338361050768232980593558544255030⟩,⟨-3556481092727546977354695062244642180,-3412503089975656723944608575257107068⟩,⟨-2505350447514344311994005243941833123,-2446588139976104869971766274025861650⟩,⟨-643183953721410578511054425561871900,-624054093548467391639123079074885105⟩,⟨-56888755309277131155884008534202865,-54958394315589904664930603524030246⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P128



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨210914028269936066192182362932523397280,210914028269936066192182362932523397281⟩,⟨456628871204411583306074815748913155111,477298445974865317792908687316300448047⟩,⟨466330916504828642350915204443809231385,466541830533098578417107386806741754786⟩,⟨179153893834467092617960139465707458318,179234922280344282619144201039414245960⟩⟩
def K : DyadicBox := ⟨1894905357699574194314901235965293096199,1897428170458882903856027128732306871066⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-56606132981264502540602242938800603,-53988023959679013582235869656826386⟩
def obs : Array DyadicBox := #[⟨-1595203132592104568366185390766202262,-1427490737686293776996067898369560921⟩,⟨-4637590983653704864052425860654530726,-4453784330294931233475938166399089787⟩,⟨-3295288889260355714606814203359588104,-3191152852654333068703109995531264613⟩,⟨-922886583109527890563905925820886567,-894428233413236946978433444865005179⟩,⟨-85346304519474731067197535049455825,-82141099898956275612865467561773360⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P129



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨189532144651514703155781661179919328010,189532144651514703155781661179919328011⟩,⟨410337093170529332332267296454525345141,428911243346377773241533899250157439289⟩,⟨419055571824499008677433252868801634229,419245103969150523380589034529981553561⟩,⟨130004529325717428172020596279001138563,130063328298727702902084829927250347589⟩⟩
def K : DyadicBox := ⟨1581584274944641074582588609141362575208,1583430982560761154901070205006190538197⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-35565698657588209466340695508277691,-34049756638058686325751985689949132⟩
def obs : Array DyadicBox := #[⟨-1095957317503220317581765704773235575,-984727533847992915657389803309703337⟩,⟨-3465952261038391857088743187270673015,-3325999246861161413377496822972591010⟩,⟨-2437621231673261328474834910563295315,-2381986097345308698753041606968308503⟩,⟨-621888238340425634014317882346123521,-603354784820696658613074719444397413⟩,⟨-54873021638049085513639540315019650,-53032361537736349624987437191424039⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P130



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨212619743527776208210024693057624921891,212619743527776208210024693057624921892⟩,⟨460321744737635490774703460469757955893,481158479603357559179285880389405198242⟩,⟨470102252939913196352364596350408702300,470314872683440972560574621043466327226⟩,⟨183535729541562634018664951611835350408,183618739821771391428895012648294796526⟩⟩
def K : DyadicBox := ⟨1924023680500740978648238658506885643581,1926611842788048823619070467380211753331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-49933354909328958148753065459657409,-47609649937392144978689186642860858⟩
def obs : Array DyadicBox := #[⟨-1641905240530965048782330562189881667,-1468992888495639774992053682000240352⟩,⟨-4734321460798550048362572681803421767,-4547994147534763049090011117992823184⟩,⟨-3362520600952785565068367886013375055,-3253713417113824373833992085352281552⟩,⟨-950252354590717063607869282201641648,-920100692472988433817302664247336473⟩,⟨-88323179349444410876852184106540526,-84986820693681754718650585633942291⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P131
