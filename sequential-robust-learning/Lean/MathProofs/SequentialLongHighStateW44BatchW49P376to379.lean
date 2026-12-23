import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P376
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨245248498540305117563582381807988933311,245248498540305117563582381807988933312⟩,⟨1348866741971678146599703099943939133210,1348866741971678146599703099943939133216⟩,⟨542244430272614614933080646177463531550,542489678771154920050644228559271520487⟩,⟨490496997080610235127164763615977866622,490496997080610235127164763615977866624⟩⟩
def K : DyadicBox := ⟨1319317480286367584447146124876347569620,1320833900461645566337640647157072653921⟩
def obs : Array DyadicBox := #[⟨17470523849608213040429038000244330,17600399689754178984084445971070407⟩,⟨63420522370976341525573082392689639,63816974253887883436954832368558370⟩,⟨168744539928942080013899131641601589,169587183335587129727015293372058764⟩,⟨259848447765979383664650266140585590,260771128903610317480048801621558349⟩,⟨205028736783238081216351766726604174,205456797425791508014442088519077707⟩,⟨78733813714726134774742157752385192,78805606015921897868753728156332316⟩,⟨15958758243650199973809491229885405,15961751376303703482278296719115523⟩,⟨2007401845586940868851134663069278,2008073829444810869925146482734989⟩,⟨174782156539320619877361998377230,174894809985848221268458816237005⟩,⟨10309831276333918721069879806212,10316750270663585568266613065377⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P376


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P377
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨258369404502683808362212037191028019643,258369404502683808362212037191028019644⟩,⟨1421031724764760945992166204550654108036,1421031724764760945992166204550654108042⟩,⟨571254753355433900288850814229362951430,571513122759936584097213026266553979453⟩,⟨516738809005367616724424074382056039286,516738809005367616724424074382056039288⟩⟩
def K : DyadicBox := ⟨1516797939370984816859504995982020537920,1518733001135318326482362092323837250211⟩
def obs : Array DyadicBox := #[⟨6512033430039932918401814679458223,6566311061441662818861945115791789⟩,⟨27135136073645585876504075842309110,27329468337714119830829256419262902⟩,⟨83894407999830449302612821689404986,84390865795842244633660028461803811⟩,⟨154756644387940596277743013492621825,155442786422870178984167626529094801⟩,⟨148168600131488917814134496116692305,148583606345366423917166915166988756⟩,⟨66499267036303141757686074602758539,66589886901668835090163467776799326⟩,⟨14543286551110330122343932310875464,14549111078605284822362731598323883⟩,⟨1840268974303482467265821917577247,1840608390686350602923479051030855⟩,⟨159273179775172959383930931657814,159368489279087988806716501272827⟩,⟨9705299122610230588927326172029,9712624985952032081360047257586⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P377


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P378
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨245050068513742860980979835146853068505,245050068513742860980979835146853068506⟩,⟨1347775376825585735395389093307691876777,1347775376825585735395389093307691876783⟩,⟨541805701483885465628946415509692134464,542050751552399208489927395344838987536⟩,⟨490100137027485721961959670293706137010,490100137027485721961959670293706137012⟩⟩
def K : DyadicBox := ⟨1316610780727880845733442885877383687193,1318121640586041197969610959068305223399⟩
def obs : Array DyadicBox := #[⟨17724128750728277104137470032726125,17855652574102967147843976221489913⟩,⟨64202586454906357840176830528899274,64603057307632383711924087410961326⟩,⟨170425297654612711438125681518553994,171274012609058672565236953858237290⟩,⟨261716064594299737149771285756730830,262642071623833664455343269606220521⟩,⟨205925681557129614433449494881026960,206353604844317227490778912471027351⟩,⟨78912994946670087033076665955525940,78984479805477117239509189517343399⟩,⟨15980653612357249254564914825775124,15983616124247495994893369930404008⟩,⟨2010105503309583395524370113032597,2010782322512085160759824565650345⟩,⟨175009039722721485155451015805463,175121881993322566959656926955636⟩,⟨10316996094528113341962337369762,10323905326017709953425077158125⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P378


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P379
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨258567834529246064944814583852163884449,258567834529246064944814583852163884450⟩,⟨1422123089910853357196480211186901364469,1422123089910853357196480211186901364475⟩,⟨571693482144163049592985044897134348516,571952049978692295657929859480986512404⟩,⟨517135669058492129889629167704327768898,517135669058492129889629167704327768900⟩⟩
def K : DyadicBox := ⟨1520085787950544330298401923980289696357,1522028025981667802384313837452914296137⟩
def obs : Array DyadicBox := #[⟨6412323712288834344988481517903073,6465859176829754369182319208347818⟩,⟨26773634455863749904743583340086285,26965752014420071148838826542386450⟩,⟨82958412221353624209115479685123827,83450516016019009517797287191404620⟩,⟨153442932553296153755243689476055617,154125400696180295311579933861857921⟩,⟨147356784017289155076677177348669450,147771256854764021156758323300751873⟩,⟨66308314860511648983491684737081757,66399187817294665488788217951073207⟩,⟨14522110544510726891508356397227111,14527986428276679718280307031021512⟩,⟨1837941370410857174352045902199741,1838275644469685400000718609656378⟩,⟨159037320787534114819955998449788,159132302619923718179952315912458⟩,⟨9694326720442745713567756841880,9701654423000743873275246868267⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P379
