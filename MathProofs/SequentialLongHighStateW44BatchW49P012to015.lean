import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P012
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨1094913152514868323459081939719417450,1094913152514868323459081939719417451⟩,⟨6022022338831775779024950668456795975,6022022338831775779024950668456795981⟩,⟨2420852980210373863168030168719631981,2421947893362888731491489250659351402⟩,⟨2189826305029736646918163879438834900,2189826305029736646918163879438834902⟩⟩
def K : DyadicBox := ⟨370648075918827938643936942949885186376,370648084405347772863132993132969452250⟩
def obs : Array DyadicBox := #[⟨247143651295069771965562896018367189,247143873135944943085523194642279027⟩,⟨174272407182907487566598519840384054,174272876052945417138851659691809377⟩,⟨86642236708005574974620610555593525,86642625304201869343278933955057364⟩,⟨30362708010865343362227698210516713,30362898722344096130037651583829674⟩,⟨7497235502849521539619224851387797,7497296073070051119803474191790838⟩,⟨1303803435563430480452853169427547,1303816315951162606358653366667676⟩,⟨159604167464614980022596416083523,159606031889344973713962363728569⟩,⟨13745123489002242353991737277706,13745308862559826669658169529854⟩,⟨832274162415937827024592498898,832286891128824074616381650202⟩,⟨35410884567669283819152582345,35411490222580315327209478961⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P012


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P013
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨12516381524322670215075902357551311007,12516381524322670215075902357551311008⟩,⟨68840098383774686182917462966532210538,68840098383774686182917462966532210544⟩,⟨27673719550277423845532820112545948636,27686235931801746515747896014903499950⟩,⟨25032763048645340430151804715102622014,25032763048645340430151804715102622016⟩⟩
def K : DyadicBox := ⟨371866404744224039306597890564555614997,371867517380557202762794250066997155479⟩
def obs : Array DyadicBox := #[⟨2781753545881347630771504664812794850,2781785673225093396379621109711883485⟩,⟨1963578548518612595171559241832692703,1963638883889474280239971609198155737⟩,⟨978253113114670749377217829736189376,978303024809802257585774932558016237⟩,⟨343883031863971373008534763899922640,343907458067946695922777950331999363⟩,⟨85262716515407550757755755442104496,85270445166491995435749161087798999⟩,⟨14903448291551314554594861307625836,14905084082197556324650381723710689⟩,⟨1835487748081197249065420482180269,1835723190959582353784412511576827⟩,⟨159180203154325302425271623141812,159203458196002621640420935078779⟩,⟨9714547296083201558638833049304,9716132074400047869094532566600⟩,⟨416937608215953115203717403729,417012375185658682003590505707⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P013


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P014
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨597301529776165378108727921966064086,597301529776165378108727921966064087⟩,⟨3285158413768909579598003570813352473,3285158413768909579598003570813352479⟩,⟨1320633682335101650998397435466967694,1321230983864877816376506163388933761⟩,⟨1194603059552330756217455843932128172,1194603059552330756217455843932128174⟩⟩
def K : DyadicBox := ⟨370641487632519296349436785330804664204,370641490158040043840203081676661887598⟩
def obs : Array DyadicBox := #[⟨134834140909338520056569984826284213,134834206882875777831453128721505701⟩,⟨95077295898379851887695297658629510,95077435443938560134475991946541658⟩,⟨47268652482613529363237840967113565,47268768138206973070814332846506918⟩,⟨16564450574891524075652431798520673,16564507336119089658753669020445370⟩,⟨4090046376300368008149586390399398,4090064404121893445268184045576348⟩,⟨711258251189674419464293273377465,711262084945880733610710417648548⟩,⟨87065299599665174049370022649221,87065854550098144000899475600264⟩,⟨7497780779062600332184052523915,7497835957988909861003715020677⟩,⟨453974290861759667931660131860,453978079895058998195865154565⟩,⟨19314341187038024493071684285,19314521484663428535573929969⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P014


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P015
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨13013993147061373160426256375304664371,13013993147061373160426256375304664372⟩,⟨71576962308837552382344410064175654040,71576962308837552382344410064175654046⟩,⟨28773938848152696057702452845798612924,28786952841299757430862879102173917591⟩,⟨26027986294122746320852512750609328742,26027986294122746320852512750609328744⟩⟩
def K : DyadicBox := ⟨371966142934312258092764267090639168615,371967346121831412029375959048512627653⟩
def obs : Array DyadicBox := #[⟨2888679789972081071829826446997596672,2888714801072493461926609288611049516⟩,⟨2039233705913911064278333385154239832,2039298850864850456804344260093283272⟩,⟨1016121210748178443409408224830532843,1016175093129060875711681063265610319⟩,⟨357287011486577683985355810319168236,357313375038340432059205831953187515⟩,⟨88616184427707642198494783000735686,88624523598814909985407125817380909⟩,⟨15496061800527145740677021138187171,15497826155155067022515042023733301⟩,⟨1909403557457673602383423579726039,1909657391823442530349399038532070⟩,⟨165681959096190342434633370084381,165707017674718968162383714893065⟩,⟨10117516031220518461457787932821,10119222703345773970742673533649⟩,⟨434519750847201377861853249449,434600214835890196473130720662⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P015
