import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P264
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨181209166289289786671885862179428140408,181209166289289786671885862179428140409⟩,⟨996650414591093826695372241986854772244,996650414591093826695372241986854772250⟩,⟨400653466665619718331539641278715618441,400834675831909008118211527140895046585⟩,⟨362418332578579573343771724358856280816,362418332578579573343771724358856280818⟩⟩
def K : DyadicBox := ⟨741281489737259435431291896014966388589,741746526968216282278667393524070865372⟩
def obs : Array DyadicBox := #[⟨773912061759423573509342256989740306,776647719404728045929116772150540390⟩,⟨1283628415289678768843823032933633928,1286824355948690060641320856167667866⟩,⟨1565375472865623196846606095532164802,1567792730097368447019614879922683318⟩,⟨1135985489936924567950245504817629504,1136869007806433300377083504822486925⟩,⟨489860452081142684665794966276024796,489966566443824086822836443971224285⟩,⟨131745737014787143778477414791695748,131767779692141542797183337040570874⟩,⟨23089653894068161359469183820454224,23098770133764626080237846137535683⟩,⟨2663661804664377253630461100106942,2664919215726587630204659714419833⟩,⟨200296319052279623474864618316409,200380904276170336481357098045684⟩,⟨9818559661629071814443887891093,9821625109579175140713505698513⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P264


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P265
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨186295789985323753868558713846881527964,186295789985323753868558713846881527965⟩,⟨1024626844919280646277072926157848403802,1024626844919280646277072926157848403808⟩,⟨411899991657550819803383316315455058328,412086287447536143557251875029301939859⟩,⟨372591579970647507737117427693763055928,372591579970647507737117427693763055930⟩⟩
def K : DyadicBox := ⟨771117548785485486998920711488740081565,771628852167375384284704953175862648859⟩
def obs : Array DyadicBox := #[⟨611797689679793377068351482502323853,614125658776379406381943738184601826⟩,⟨1082104128601018940980289074819047752,1085052045415213785896153347740806060⟩,⟨1397075163620127035904863304759491723,1399496691948961900226784618252982293⟩,⟨1059023743992155288565114631889615601,1059984851247566058379083587901261545⟩,⟨469326484827967891114614310684734895,469463083913414869515134558570847640⟩,⟨128099908469967843359009195795675445,128116297991442902333525194644597086⟩,⟨22703748139883378373932761489962405,22712496521020148532151306592580928⟩,⟨2654267667738608370873223721864666,2655555225143187177236421297222488⟩,⟨202284685106746906398668926456668,202374331376360571805699071494235⟩,⟨10012453885196298829934198699195,10015745440771149684621837907455⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P265


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P266
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨180275697485194147622690800347594629636,180275697485194147622690800347594629637⟩,⟨991516336168567811924799401911770462998,991516336168567811924799401911770463004⟩,⟨398589567139764260393769359568531726125,398769842837249454541392050368879320758⟩,⟨360551394970388295245381600695189259272,360551394970388295245381600695189259274⟩⟩
def K : DyadicBox := ⟨736020155707892207042864460440232800483,736477145943580512813740335024563105859⟩
def obs : Array DyadicBox := #[⟨807006758584875298767064320995438155,809820171385911593057346979834188791⟩,⟨1322969242601837743315166893868930602,1326208268483765886743527769671304877⟩,⟨1596889259534803917252531401886341527,1599302462307954023416350483911517147⟩,⟨1150003545857189480802591191036052793,1150872175675773169187183262939236681⟩,⟨493549417609800267665017151275168834,493650505153914641804739341587268562⟩,⟨132385170480203272706483477290402428,132408194626785425195454536461567432⟩,⟨23152149672004301781357152687867179,23161320329250353991756211573015255⟩,⟨2664282501283753248331879849590676,2665533504884972103573724088316237⟩,⟨199866866411116615426291242920692,199950534876550181091066443387598⟩,⟨9781163840832186702764544240966,9784189944083432979197040272807⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P266


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P267
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨187229258789419392917753775678715038736,187229258789419392917753775678715038737⟩,⟨1029760923341806661047645766232932713048,1029760923341806661047645766232932713054⟩,⟨413963891183406277741153598025638950645,414151120442195697134071351801317665687⟩,⟨374458517578838785835507551357430077472,374458517578838785835507551357430077474⟩⟩
def K : DyadicBox := ⟨776814046769859942947037188773636208632,777334303790690641097701782918410541371⟩
def obs : Array DyadicBox := #[⟨585227451577505343953406869185486854,587483907587503148083110365842081732⟩,⟨1047483757207498863406377818779450255,1050384042021163810809233570103968106⟩,⟨1366886675859440625564106899530247900,1369305631396606563692047477839512117⟩,⟨1044817583724052314501083905550754149,1045792180191750076797710408578297739⟩,⟨465486763067710301471798021992272466,465629306566582025510336191447239504⟩,⟨127404482869476675697167084229496915,127419915781639048199808586437472676⟩,⟨22625066085602272998869386500418031,22633733722440150784766872624787220⟩,⟨2651441244368164411760239270090148,2652733364018947964938671375117236⟩,⟨202582745183943320815114423585534,202673328415061944845346416319828⟩,⟨10046126422664405375459222240581,10049461669169861045742847483796⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P267
