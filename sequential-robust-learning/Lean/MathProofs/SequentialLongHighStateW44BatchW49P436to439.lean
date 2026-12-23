import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P436
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨286082382570817733179187334699801118686,286082382570817733179187334699801118687⟩,⟨1573453104139497532485530340848906152773,1573453104139497532485530340848906152779⟩,⟨632528147864078008059183197021260273414,632814230246648825792362384355960074536⟩,⟨572164765141635466358374669399602237372,572164765141635466358374669399602237374⟩⟩
def K : DyadicBox := ⟨2085696402886229311179558832971653278930,2088959130689430582204242141302182722685⟩
def obs : Array DyadicBox := #[⟨655837525419059236534562051785100,662622893130073748418769398611565⟩,⟨3564954421637583344562113385412214,3597648126816851442547393091152214⟩,⟨14633796302553342363980322785715602,14750470508355885391921227927245583⟩,⟨38462752678580791549771344370941004,38713864978898874676057068960163446⟩,⟨56704511600835155615680724517785286,56972481161116134156049885398553071⟩,⟨39051063937249495820105953741169541,39158932553768455271663968935507543⟩,⟨11382910168562383721195793838558932,11396263839700851048586605591800248⟩,⟨1569433347704452717741559022196982,1569841663182727062609984794521877⟩,⟨130505941537278011239625935693538,130546881016376519235940567990641⟩,⟨7886905885684723617816161093779,7892945541482065287140502692827⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P436


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P437
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨299203288533196423977816990082840205018,299203288533196423977816990082840205019⟩,⟨1645618086932580331877993445455621127599,1645618086932580331877993445455621127605⟩,⟨661538470946897293414953365073159693294,661837674235430489838931182063242533503⟩,⟨598406577066392847955633980165680410036,598406577066392847955633980165680410038⟩⟩
def K : DyadicBox := ⟨2452748574322437001229458286893300443852,2456945827225153518097917718562021016538⟩
def obs : Array DyadicBox := #[⟨200976909705664029473488927601862,203259068314602183204346435112112⟩,⟨1228185220107754301036796009549037,1240669855117226837892528418124873⟩,⟨5685059239901706162393162055674769,5736104457139553578777122781284873⟩,⟨17327408795684656552201013747417865,17458778973469684142194114230295470⟩,⟨31072423138907060688744805587920256,31252515383763906122728618984588201⟩,⟨26983340790282615240902914351764457,27082290413206802955508114533542934⟩,⟨9600316222991248147957803218622017,9616897690454643082511831099407652⟩,⟨1460505626344797588929278162112379,1461256492077342588022715069504825⟩,⟨121317786037572879732314073848133,121333868988729319703503258730591⟩,⟨7048520379921680421507847159048,7053088562179410545651592350388⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P437


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P438
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨285883952544255476596584788038665253880,285883952544255476596584788038665253881⟩,⟨1572361738993405121281216334212658896340,1572361738993405121281216334212658896346⟩,⟨632089419075348858755048966353488876328,632375303027893114231645551141527541586⟩,⟨571767905088510953193169576077330507760,571767905088510953193169576077330507762⟩⟩
def K : DyadicBox := ⟨2080705519559581115485769669909695139091,2083955922691340092458784265675595572937⟩
def obs : Array DyadicBox := #[⟨667363268443618413406577682634777,674257895172630383928524167204706⟩,⟨3621059728502520769461045646715975,3654214344406645601332444535435724⟩,⟨14836221001532201451573344252008172,14954285596512728760293598469395925⟩,⟨38903578519217900602955998453902328,39156956957845771374159195142515785⟩,⟨57179903481288391500001738436652636,57449230812031789889066031176615975⟩,⟨39244016681492275292978193751188327,39351928964631444331351882686489121⟩,⟨11408158792467192388224106184125411,11421459302460451824995953029607548⟩,⟨1571093340961998873310410951571018,1571497232607650357896206072129997⟩,⟨130668471737844684022280240986723,130709813538931289740762151054098⟩,⟨7900440363894636643774106855625,7906499478398957027605060101050⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P438


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P439
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨299401718559758680560419536743976069824,299401718559758680560419536743976069825⟩,⟨1646709452078672743082307452091868384032,1646709452078672743082307452091868384038⟩,⟨661977199735626442719087595740931090380,662276601454186201399648015277675066454⟩,⟨598803437119517361120839073487952139648,598803437119517361120839073487952139650⟩⟩
def K : DyadicBox := ⟨2458906209389557064683909912737102244487,2463119587311639103360243656177211818258⟩
def obs : Array DyadicBox := #[⟨197322868837541656436641746370469,199566606255188184333319564000210⟩,⟨1207954788945396585524123953203366,1220252229320382701723575990084392⟩,⟨5601269458630432833505250067775335,5651648383860046579377304898366857⟩,⟨17108581963836778465271098586382581,17238568209928957431178908194083817⟩,⟨30767924123624688771398826640559025,30946766629219466160955287022460437⟩,⟨26814267007013844036028800298425681,26912995453192773098159203733828518⟩,⟨9571703267874891161018884364479199,9588327146855704634067891320396861⟩,⟨1458822840997796752295678950895629,1459579496817053454569372022293980⟩,⟨121200967432565766107152625356203,121216798216461369766512582563324⟩,⟨7036982403078874511970463309417,7041526569090221690050963236991⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P439
