import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P176
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨109135551771929732178232538835281648728,109135551771929732178232538835281648729⟩,⟨600245534745613526980278963594049068004,600245534745613526980278963594049068010⟩,⟨241298704967736637846072143364807725337,241407840519508567578250375903643006989⟩,⟨218271103543859464356465077670563297456,218271103543859464356465077670563297458⟩⟩
def K : DyadicBox := ⟨476586129656803119036108284362914107960,476694555135135638533959894716790093391⟩
def obs : Array DyadicBox := #[⟨6717694110838677765616967100246420632,6723508674631025749801523044328322240⟩,⟨5752521159931519651204424171650474961,5755836416747670097301405505653209820⟩,⟨3826805341664819128030716684928560930,3827701937729730716081301627558323863⟩,⟨1814465538811307844279970886585159862,1814728631580377872068907069091820453⟩,⟨589038720956389671158652516241314227,589184224088078175109587076641648059⟩,⟨129180723238440581407720553730240314,129220632589515575352997091860302183⟩,⟨19084960207147666250722203164994963,19091223262872533669157900662454894⟩,⟨1902827046042316026496132305945093,1903421948260563291128421858995667⟩,⟨128598620395736111873293984691060,128633990547932388082712144231287⟩,⟨5925655794320241621949167949535,5927006213314536992615106955941⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P176


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P177
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨122256457734308422976862194218320735061,122256457734308422976862194218320735062⟩,⟨672410517538696326372742068200764042835,672410517538696326372742068200764042841⟩,⟨270309028050555923201842311416707145219,270431284508290231624819173610925465958⟩,⟨244512915468616845953724388436641470122,244512915468616845953724388436641470124⟩⟩
def K : DyadicBox := ⟨508129868156259731156205812117289038158,508274941754677842885142537033480718068⟩
def obs : Array DyadicBox := #[⟨5269301331981086816409199724941190653,5275533083269985641638458461107237035⟩,⟨4872809842319399865086154630092474961,4876558450958836114190056694251313584⟩,⟨3533965272023940067265534196162379951,3535126630239924284315958978945771262⟩,⟨1790719119563615290330668936327075842,1790887432659377103117949534807424475⟩,⟨610024959440557119205459912037246397,610158311238682602460747259474319072⟩,⟨138650518086824014224018698682279853,138693805115910931382726571374474731⟩,⟨21025352596147278161142395457745539,21032606022156153769364589142936942⟩,⟨2133104805193125485694775712582762,2133807053417362100807340644190504⟩,⟨145587287772335215906233116738143,145628619485924107841525156200300⟩,⟨6735937152943306652817091220169,6737469362812107220568054428363⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P177


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P178
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨108937121745367475595629992174145783923,108937121745367475595629992174145783924⟩,⟨599154169599521115775964956957801811576,599154169599521115775964956957801811582⟩,⟨240859976179007488541937912697036328253,240968913300752856017533542689210474040⟩,⟨217874243490734951191259984348291567846,217874243490734951191259984348291567848⟩⟩
def K : DyadicBox := ⟨476150998378999438154457636665644435287,476258931258563620399312376035998153804⟩
def obs : Array DyadicBox := #[⟨6739182534077217898474712999643898240,6744986931202266709831634580151765310⟩,⟨5765000091052357025999178153613779949,5768307643466993262635170972481976666⟩,⟨3830385182643545110016870499758015268,3831278572351158895307888491617150178⟩,⟨1814358571472154782990682379036380836,1814623511542079074585292768740476137⟩,⟨588574807123800079539144697166193134,588720405368776775235708617973078715⟩,⟨129010648305317050697664223559303174,129050497963702968741645218584132205⟩,⟨19052735334135486606822870089469467,19058983632809136608993871559684753⟩,⟨1899160444894574824672537354147748,1899753820678106989254479298675479⟩,⟨128334315925112032837827792151381,128369602507793553935230849652624⟩,⟨5913197537460681742601280733753,5914545407195264424841418213925⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P178


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P179
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨122454887760870679559464740879456599867,122454887760870679559464740879456599868⟩,⟨673501882684788737577056074837011299268,673501882684788737577056074837011299274⟩,⟨270747756839285072505976542084478542305,270870211727045943185536006825357998909⟩,⟨244909775521741359118929481758913199734,244909775521741359118929481758913199736⟩⟩
def K : DyadicBox := ⟨508650975767900552053466741126980510774,508796670005610992651524243562552002573⟩
def obs : Array DyadicBox := #[⟨5247458784169585162695710965434824138,5253692732389214743401282524292747215⟩,⟨4858950622839311976904845879830054618,4862704531645343401794903544842567920⟩,⟨3528774262891583421293529810083028193,3529940129432805366518606388248444742⟩,⟨1789903130579808482405468842159859162,1790070726442366090044228452170477929⟩,⟨610191317241525768061001906614007772,610324387911705252224371300292724481⟩,⟨138764937531514331729975495001000533,138808264478948491541004197118720326⟩,⟨21051518159493318431966435241262451,21058786582727932784260546438119537⟩,⟨2136380595673499686263338701521910,2137084565277727538964272360140157⟩,⟨145835907397878342198156390405419,145877336619331807069094802464029⟩,⟨6747966304749399387694292692782,6749501501755398026507640111209⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P179
