import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P008
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨2476890299090900645184650390584804404,2476890299090900645184650390584804405⟩,⟨13622896644999953548515577148216424222,13622896644999953548515577148216424228⟩,⟨5476404451289981326503262013583002537,5478881341589072227148446663973587344⟩,⟨4953780598181801290369300781169608808,4953780598181801290369300781169608810⟩⟩
def K : DyadicBox := ⟨370686698508464220175087645821444565856,370686741942353411312054810979597091363⟩
def obs : Array DyadicBox := #[⟨558808613075948220948518323648801402,558809752285137848982876729944053579⟩,⟨394054100050950678711427888993742957,394056498319129147731545379131100994⟩,⟨195922609334028413202249729967115027,195924596879639795873346188283706360⟩,⟨68665282497848163472202901945488651,68666257836153819051916238217143994⟩,⟨16957188151109741934560154361053022,16957497881650221731033524035883789⟩,⟨2949409036975741076054582297823054,2949474891666133868039754880401234⟩,⟨361120037843522976343232486199689,361129568480548847421338874343234⟩,⟨31106761992685708033055128267570,31107709386364847403431523740202⟩,⟨1884021013661130798173909103197,1884086050445946493655989987024⟩,⟨80183254465093504753384923655,80186348162792963437722654621⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P008


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P009
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨11134404377746637893350333906685924054,11134404377746637893350333906685924055⟩,⟨61239224077606508413426836486772582297,61239224077606508413426836486772582303⟩,⟨24618168079197816382197588267682578083,24629302483575563020090938601589264010⟩,⟨22268808755493275786700667813371848108,22268808755493275786700667813371848110⟩⟩
def K : DyadicBox := ⟨371609925531924639809580682185083608603,371610805424914296230566404943757718766⟩
def obs : Array DyadicBox := #[⟨2482697130357707666479686392300482149,2482722028193136628583801451106807667⟩,⟨1752090015465372267356091637699036591,1752137919209573418831612432425974741⟩,⟨872501520519489369441563296976093330,872541163555470445731503772749888564⟩,⟨306505534934392287981677954004272099,306524946982944771072636786976882887⟩,⟨75929111253540221114751111428600871,75935258118987383212347533446321250⟩,⟨13257774072268100126833125490826115,13259076327977094479014649610981561⟩,⟨1630753366171223169886705501572114,1630941019663853317090453388580582⟩,⟨141222226872568439945154732489565,141240786735137564895355018994409⟩,⟨8604880471787567226331920935912,8606147238334513510245113263272⟩,⟨368672005847731837080890906407,368731873460142013490021619177⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P009


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P010
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨1726375585641238157334025135540133575,1726375585641238157334025135540133576⟩,⟨9495065721026809865337138245470734662,9495065721026809865337138245470734668⟩,⟨3817016419852777565865529574679235334,3818742795438418804022863599814775471⟩,⟨3452751171282476314668050271080267150,3452751171282476314668050271080267152⟩⟩
def K : DyadicBox := ⟨370662014981464425160572921319209359507,370662036080223415490289676018146600582⟩
def obs : Array DyadicBox := #[⟨389608127063101160316864663476628751,389608679177903949896512223300662903⟩,⟨274733761892174640808154103176290842,274734927327883866749224488314059901⟩,⟨136591286866128084367638358658248459,136592252749614880097123077711999246⟩,⟨47868396649827990765014152180836196,47868870660963016004756492874164057⟩,⟨11820332238225901880475210374525718,11820482778089288954741172751701838⟩,⟨2055729373682366327926586768078469,2055761384522000971213419879945714⟩,⟨251668289543016675716378381438709,251672922772780122058148213016021⟩,⟨21675471286842606310101200300512,21675931917331992197778773144205⟩,⟨1312584138869765725912204615067,1312615765311525848443289362334⟩,⟨55852623031626256935606231499,55854127721645049084472223265⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P010


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P011
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨11884919091196300381200959161730594883,11884919091196300381200959161730594884⟩,⟨65367055001579652096605275389518271856,65367055001579652096605275389518271862⟩,⟨26277556110635020142835320706586345286,26289441029726216443216521665748075884⟩,⟨23769838182392600762401918323461189766,23769838182392600762401918323461189768⟩⟩
def K : DyadicBox := ⟨371745471581398391224241770569586355678,371746474456362113795898488052993115914⟩
def obs : Array DyadicBox := #[⟨2645478202700557587857684535470240100,2645506873298781696639024787142768973⟩,⟨1867187690603010857576726841851523556,1867242175723579001680298068025301619⟩,⟨930035758447596087632096842303235254,930080838741366665246094072146881574⟩,⟨326831151273262276913962060678747933,326853219029939323829607041980294216⟩,⟨81001547823937666110703349018159770,81008532769939559264159750660571836⟩,⟨14151472609692156788826033819992911,14152951662290539065346084025576884⟩,⟨1741842612111027035816892037222018,1742055611044836213157610854893629⟩,⟨150957211941147678727276621319386,150978263505766240751494028181739⟩,⟨9205830993512230322691980833650,9207266649923473124645459336702⟩,⟨394783556735104419062758830410,394851343629502793463772579486⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P011
