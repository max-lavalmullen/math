import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨191237859909354845173623991305020852621,191237859909354845173623991305020852622⟩,⟨361439555228680657378149343566489411453,377503535461066464372733758836111163077⟩,⟨422826908259583562678882644775401105144,423018146119492917524056268766706126001⟩,⟨133546182370997183213333906685795448213,133606583177135128569830213292166228613⟩⟩
def K : DyadicBox := ⟨1603417138170887348303481953617991025539,1605309251371665352010971535694258111555⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-43220491297793342908451331577197031,-41512979218076651673737412921239802⟩
def obs : Array DyadicBox := #[⟨-1110193794202126614519663911654537327,-1007069053498444075618775944257347189⟩,⟨-3655970814361359009942164783777448933,-3516124338080805674267759051417491106⟩,⟨-2595378424725963765528909973695835145,-2544112540136525837698752490412054086⟩,⟨-631652527067431752829095950789133773,-609806027892249246390831154432757585⟩,⟨-51599683309974760125731356333085573,-49857534167138574781822464586452744⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P128



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨210914028269936066192182362932523397280,210914028269936066192182362932523397281⟩,⟨398627513430179165103224665942469220858,416344291804853794663367984428801186234⟩,⟨466330916504828642350915204443809231385,466541830533098578417107386806741754786⟩,⟨179153893834467092617960139465707458318,179234922280344282619144201039414245960⟩⟩
def K : DyadicBox := ⟨1894905357699574194314901235965293096199,1897428170458882903856027128732306871066⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-58251978853419897121196171235079462,-55658954752129761020698236977910674⟩
def obs : Array DyadicBox := #[⟨-1546224238726137019580506371290064709,-1396920345060249875077716544012578696⟩,⟨-4786450498462706935207651725939038600,-4595388936378427818725104919129133487⟩,⟨-3505198356934022287228407439897934278,-3412707775361328231986959293773151558⟩,⟨-928365886567647522618446078904071767,-881556500121758002953767324383905596⟩,⟨-76424495420890338021467427552291423,-73440432096987610614578794598230806⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P129



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨189532144651514703155781661179919328010,189532144651514703155781661179919328011⟩,⟨358215753391362788964427339630047529938,374136453542090024029512999169160753495⟩,⟨419055571824499008677433252868801634229,419245103969150523380589034529981553561⟩,⟨130004529325717428172020596279001138563,130063328298727702902084829927250347589⟩⟩
def K : DyadicBox := ⟨1581584274944641074582588609141362575208,1583430982560761154901070205006190538197⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-36216829498153137421377557725777119,-34808518437852144035690546205239441⟩
def obs : Array DyadicBox := #[⟨-1077447546972309687918927641105636673,-977875153751761016594071160018333218⟩,⟨-3560481040759544742295240139250597594,-3425228580219771515496754321506170118⟩,⟨-2522580992998491034964024193982744744,-2469209415278656945208390543455204387⟩,⟨-606482781840244028772580345691852109,-592376011311598170170989287045637737⟩,⟨-49835974215133602359415687777079569,-48177566229031625580362300363013465⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P130



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨212619743527776208210024693057624921891,212619743527776208210024693057624921892⟩,⟨401851315267497033516946669878911102373,419711373723830235006588744095751595816⟩,⟨470102252939913196352364596350408702300,470314872683440972560574621043466327226⟩,⟨183535729541562634018664951611835350408,183618739821771391428895012648294796526⟩⟩
def K : DyadicBox := ⟨1924023680500740978648238658506885643581,1926611842788048823619070467380211753331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-51374504113650357824671217638836341,-49154547789233202176111914225881164⟩
def obs : Array DyadicBox := #[⟨-1589978805593377711479952868590379686,-1436200802791720443824341290490317766⟩,⟨-4885911898414300660735713351942247247,-4690924797555856868875865496062366427⟩,⟨-3585863751784853778367497346947538434,-3488556335648142461388269943173044271⟩,⟨-947596003796262964063137134422850140,-917644599427327033265031782077446495⟩,⟨-79021579282678029087672494942356936,-75903133904024001901702696688098727⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P131
