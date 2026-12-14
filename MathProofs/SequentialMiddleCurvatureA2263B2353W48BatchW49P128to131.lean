import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨191237859909354845173623991305020852621,191237859909354845173623991305020852622⟩,⟨432771276974870014627911092323262189480,449982684366711950693537251540714066220⟩,⟨422826908259583562678882644775401105144,423018146119492917524056268766706126001⟩,⟨133546182370997183213333906685795448213,133606583177135128569830213292166228613⟩⟩
def K : DyadicBox := ⟨1603417138170887348303481953617991025539,1605309251371665352010971535694258111555⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-41947485170384421042113696942790517,-40285771036372366007511388688861454⟩
def obs : Array DyadicBox := #[⟨-1125570111896851688889482005105985202,-1019905867538828769961000159304317279⟩,⟨-3511596749202498366163401324132281682,-3382129312082812858180001813703963477⟩,⟨-2468127395322755938515383066210588320,-2412794401810765717206039516794252811⟩,⟨-644094551772718972319046784948717332,-627005606231949384641263355219054469⟩,⟨-58456939262557619878035588152527048,-56709356585354534840911675220330264⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P128



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨210914028269936066192182362932523397280,210914028269936066192182362932523397281⟩,⟨477298445974865317792908687316300448044,496280708519159563750205099980227553803⟩,⟨466330916504828642350915204443809231385,466541830533098578417107386806741754786⟩,⟨179153893834467092617960139465707458318,179234922280344282619144201039414245960⟩⟩
def K : DyadicBox := ⟨1894905357699574194314901235965293096199,1897428170458882903856027128732306871066⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-55803958194720910111574042184898168,-53438845815118429343162404520792950⟩
def obs : Array DyadicBox := #[⟨-1588195451469358053576501589523535446,-1434127364315115246216391447601147343⟩,⟨-4575954986679757713030399991958963833,-4413086532576620639633635847167936479⟩,⟨-3217265483893915595464586566494761202,-3121897526773502421160515285574677930⟩,⟨-917687407044180858166287372746601990,-892615759809217341267603353157862587⟩,⟨-87900704936699960966934069661684780,-85049443344229608581352124813569716⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P129



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨189532144651514703155781661179919328010,189532144651514703155781661179919328011⟩,⟨428911243346377773241533899250157439286,445969136365014096525554248756350178810⟩,⟨419055571824499008677433252868801634229,419245103969150523380589034529981553561⟩,⟨130004529325717428172020596279001138563,130063328298727702902084829927250347589⟩⟩
def K : DyadicBox := ⟨1581584274944641074582588609141362575208,1583430982560761154901070205006190538197⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-35196998448302336794444406301911033,-33810615172576748445232202380652679⟩
def obs : Array DyadicBox := #[⟨-1091041303486020331840738749465471134,-989017157400478245477077415436593789⟩,⟨-3422882958080824873223062816575630766,-3296868469523235434543218154664943685⟩,⟨-2403141106601016211263176815006067607,-2350649653357130442591820308650418047⟩,⟨-623279085141208781840977443158184730,-606248465902108451188729821774919788⟩,⟨-56369523394023558714447727928581031,-54701385104773504761973543613581934⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P130



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨212619743527776208210024693057624921891,212619743527776208210024693057624921892⟩,⟨481158479603357559179285880389405198238,500294256520857417918188102764591441212⟩,⟨470102252939913196352364596350408702300,470314872683440972560574621043466327226⟩,⟨183535729541562634018664951611835350408,183618739821771391428895012648294796526⟩⟩
def K : DyadicBox := ⟨1924023680500740978648238658506885643581,1926611842788048823619070467380211753331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-49212354422095038521166742156431142,-47114555549869898804817727169355024⟩
def obs : Array DyadicBox := #[⟨-1634444837220775321631800888689872717,-1475552686719221095169755846524026486⟩,⟨-4671889068226603105531612918273423125,-4506969351197066928062522182183403165⟩,⟨-3280240348731512945737702755833998479,-3180878759662435937506571869994534404⟩,⟨-944157156396069132859901877614743927,-917515670150813888137143365783843351⟩,⟨-90974903783437901355674136241282194,-88013226021503949934839796844349185⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P131
