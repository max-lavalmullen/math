import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨191237859909354845173623991305020852621,191237859909354845173623991305020852622⟩,⟨395862370012364529509401662001393164924,414029966703753239800895941175370145928⟩,⟨422826908259583562678882644775401105144,423018146119492917524056268766706126001⟩,⟨133546182370997183213333906685795448213,133606583177135128569830213292166228613⟩⟩
def K : DyadicBox := ⟨1603417138170887348303481953617991025539,1605309251371665352010971535694258111555⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-42768376253909765694641938802260885,-40902145908049557596519220556461081⟩
def obs : Array DyadicBox := #[⟨-1126979636593416912787644919743326809,-1013886775686449501979987505355048551⟩,⟨-3593774778323707355351342714394867021,-3448583602629772500138880547894460195⟩,⟨-2538726936740541233911501427507692628,-2482246666590790737892919978459853889⟩,⟨-646027820187300783376728580795239458,-615334000322118448183145927391384010⟩,⟨-55132170618769036513462671555422654,-53221709808818047644844017206513759⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P128



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨210914028269936066192182362932523397280,210914028269936066192182362932523397281⟩,⟨436592038518767657017817491270323432369,456628871204411583306074815748913155114⟩,⟨466330916504828642350915204443809231385,466541830533098578417107386806741754786⟩,⟨179153893834467092617960139465707458318,179234922280344282619144201039414245960⟩⟩
def K : DyadicBox := ⟨1894905357699574194314901235965293096199,1897428170458882903856027128732306871066⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-57239371663051307639573454195841300,-54614816254657419505095226978142208⟩
def obs : Array DyadicBox := #[⟨-1586489832950264651474376589949695699,-1422181317331448871132305889429357411⟩,⟨-4691145522768828835383292214522974967,-4501887504375071605031296043212079128⟩,⟨-3369765520756570279534380217622959940,-3267239225109658715110531924669724000⟩,⟨-924355333421799965618544662254768525,-895146827225869544347709085881660838⟩,⟨-82426819458907790183503105637107156,-79209625510723199092233597545957285⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P129



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨189532144651514703155781661179919328010,189532144651514703155781661179919328011⟩,⟨392331539428635435532468038642433008980,410337093170529332332267296454525345145⟩,⟨419055571824499008677433252868801634229,419245103969150523380589034529981553561⟩,⟨130004529325717428172020596279001138563,130063328298727702902084829927250347589⟩⟩
def K : DyadicBox := ⟨1581584274944641074582588609141362575208,1583430982560761154901070205006190538197⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-35832866378162529599642187738226670,-34336035382798173671610932236648373⟩
def obs : Array DyadicBox := #[⟨-1092783117885217952606826125993164809,-983586542105553217583180571099111334⟩,⟨-3501538914038236320333554915126071830,-3360635429195718628065152946515589651⟩,⟨-2468327693587612731743121836138518976,-2414936691016181819329101295686336206⟩,⟨-618107544786727238839306249944648598,-600351593128480230750991327749987475⟩,⟨-53198715754513775421641058331635106,-51378496337843314015714653257421640⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P130



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨212619743527776208210024693057624921891,212619743527776208210024693057624921892⟩,⟨440122869102496750994751114629283588313,460321744737635490774703460469757955897⟩,⟨470102252939913196352364596350408702300,470314872683440972560574621043466327226⟩,⟨183535729541562634018664951611835350408,183618739821771391428895012648294796526⟩⟩
def K : DyadicBox := ⟨1924023680500740978648238658506885643581,1926611842788048823619070467380211753331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-50504546785142763499894178809915058,-48173263560637367970875019246741738⟩
def obs : Array DyadicBox := #[⟨-1632793809283098566277999432985863395,-1463451309232687845187739643853391066⟩,⟨-4788690112489093505126416399458308766,-4596462532808473666084378168272916048⟩,⟨-3441430641942368463661358080600518816,-3334027140681296908404546146654771246⟩,⟨-952405993852436908843799246099150000,-921563730734973278137907631076048599⟩,⟨-85284987342894982601777041313711062,-81930315896529604866475740999384671⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P131
