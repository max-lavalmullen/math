import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P404
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨276488229027152556441630752260323239616,276488229027152556441630752260323239617⟩,⟨1520685259649339060428969137431777817888,1520685259649339060428969137431777817894⟩,⟨611315474379034302292445593247574682790,611591962608061454848887223999835006034⟩,⟨552976458054305112883261504520646479232,552976458054305112883261504520646479234⟩⟩
def K : DyadicBox := ⟨1861102545332505600638344667103835712046,1863821792783323358611476372970586070866⟩
def obs : Array DyadicBox := #[⟨1498445043520525845082031207401274,1512878371093237133535125064642641⟩,⟨7453529555152244843469138769383618,7516601995714777967065681424409557⟩,⟨27875232250231077968239620625282031,28077316483876376716567401980947960⟩,⟨65196753917974076275317354458711738,65573432708717733820164736768246492⟩,⟨82800732382731913541221914229636428,83131975824923067274534571090324532⟩,⟨48559510303213823498495615124251372,48666394745794270709006031452314082⟩,⟨12549513216407750392242368708783911,12560243017308646883576455719833833⟩,⟨1652740893802067069911327106288590,1652980991044056920299683185474901⟩,⟨139181786688004615317504426547734,139242436264217073293925296681333⟩,⟨8550469036080207188074442067047,8557301152879985943110764598561⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P404


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P405
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨281574852723186523638303603927776627171,281574852723186523638303603927776627172⟩,⟨1548661689977525880010669821602771449440,1548661689977525880010669821602771449446⟩,⟨622561999370965403764289268284314122674,622843574223688590287927571888241899305⟩,⟨563149705446373047276607207855553254342,563149705446373047276607207855553254344⟩⟩
def K : DyadicBox := ⟨1976031254918021425256566944084768437148,1979025714461083699046867159363986879090⟩
def obs : Array DyadicBox := #[⟨970884834769569695808405844396231,980601701556764338192839654954367⟩,⟨5063854750165911017662425048032784,5108599217541520488856562163509420⟩,⟨19908868633703595396066211217629207,20060808482676038716186885111894817⟩,⟨49579183289668008714243211993465706,49885250093990822927563967135427540⟩,⟨68174196254057511175197229726346112,68472669412088182045815569705948699⟩,⟨43481185782817614110006736598478895,43589368205006915248450306243714256⟩,⟨11944338415648423216115869638812276,11956469321432192008186585720500812⟩,⟨1607679961623747504058858730350105,1607998061725799144282982118191838⟩,⟨134376212736167840604161267113747,134426368163158816253748802930878⟩,⟨8197395386975805436824690601916,8203847250898189954405592048030⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P405


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P406
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨275554760223056917392435690428489728844,275554760223056917392435690428489728845⟩,⟨1515551181226813045658396297356693508642,1515551181226813045658396297356693508648⟩,⟨609251574853178844354675311537390790473,609527129613401901272067747227819280206⟩,⟨551109520446113834784871380856979457688,551109520446113834784871380856979457690⟩⟩
def K : DyadicBox := ⟨1840967543855478223786233161216720605079,1843639227080219485468599964861801927527⟩
def obs : Array DyadicBox := #[⟨1621023685453845806689845113356569,1636526795925837160905692025140166⟩,⟨7992617663684909713704334526464830,8059706874169029156275404829067551⟩,⟨29613777408064048541995056469377537,29826398595074723674164065942398374⟩,⟨68456012695409508379508467445495396,68846599373502241230075399728982392⟩,⟨85676194656523421976369228756427677,86013158724184777162687159259175806⟩,⟨49495734832127560519261090956285416,49602200562561820967121834560659226⟩,⟨12657640816159314116834451339166904,12668112883290567238287643491009679⟩,⟨1661294286608466509082816520119759,1661524057788840602964506941028930⟩,⟨140111814174783300421189685302970,140174385304914870414416331818724⟩,⟨8614919655346061092502051589443,8621810699706980129943899257014⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P406


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P407
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨282508321527282162687498665759610137943,282508321527282162687498665759610137944⟩,⟨1553795768400051894781242661677855758686,1553795768400051894781242661677855758692⟩,⟨624625898896820861702059549994498014991,624908407218348143864747048660257625133⟩,⟨565016643054564325374997331519220275886,565016643054564325374997331519220275888⟩⟩
def K : DyadicBox := ⟨1998117465167754840026902656935215792710,2001165518762335524574024543575804532363⟩
def obs : Array DyadicBox := #[⟨895660060267927146512182370694042,904686401473861269496027719368666⟩,⟨4711891078830867727812820586683581,4753851018415893361334603697168511⟩,⟨18692977600842186906008248955567443,18836955215527303820752773895469240⟩,⟨47080307611047508408248209327878400,47374397628544643780116968958956123⟩,⟨65683515947837638423305652573316529,65975749914262353953966646589060862⟩,⟨42556650626019134604942204217462851,42664883633799687939011317192482839⟩,⟨11830110898228155051901498013494885,11842497179999853819988052845132819⟩,⟨1599653211752087920084631592573562,1599987929786130644039045999680916⟩,⟨133544223836715393321860405860258,133592459680963300110076924291983⟩,⟨8132692542679554651301255362579,8139064430662313215837738356685⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P407
