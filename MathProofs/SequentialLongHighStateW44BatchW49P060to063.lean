import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P060
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨47118718854060751057440421019638546473,47118718854060751057440421019638546474⟩,⟨259152953697334130815922315608012005601,259152953697334130815922315608012005607⟩,⟨104179487386328320588000770874420826251,104226606105182381339058211295440464801⟩,⟨94237437708121502114880842039277092946,94237437708121502114880842039277092948⟩⟩
def K : DyadicBox := ⟨388422424779582537403319313961996072854,388438895344836308386219839333522094552⟩
def obs : Array DyadicBox := #[⟨8481924535192113960208219411272388374,8482865743947395324831020029561150805⟩,⟨6099545401114717142521185494379491922,6100238364453581652056125413260017342⟩,⟨3147590479133199447360424513649530143,3148135300667731735323748309599296305⟩,⟨1161281516463112704050221537114450656,1161543330906306346058815943143537556⟩,⟨304926597230426142517319857453586816,305007364534574023987945789152314808⟩,⟨56718533961714978163938431694955000,56735070890931015502271691387680729⟩,⟨7441943450285180976210414638921104,7444226484120686368100715731731958⟩,⟨686351359338200340025274651063778,686565698350698732675199474093955⟩,⟨44372245418862049005900060810627,44385998538280754438297349972672⟩,⟨2006794124435656025171141589978,2007399206630067128714055031836⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P060


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P061
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨48160343883802018712304469061256552733,48160343883802018712304469061256552734⟩,⟨264881891360911102917674579836911040031,264881891360911102917674579836911040037⟩,⟨106482520327086263372905181094438238092,106530680670970065391617485563499494648⟩,⟨96320687767604037424608938122513105466,96320687767604037424608938122513105468⟩⟩
def K : DyadicBox := ⟨389237010465290815653005220121338041547,389254253391122985714364177467594491239⟩
def obs : Array DyadicBox := #[⟨8580124527758630639903931939235903295,8581124059132812503508931612999386465⟩,⟨6176978165303544308422171624850657537,6177698090437031248313858420079063996⟩,⟨3193929744938813015346463517305657500,3194490981902668411025903602569683121⟩,⟨1181399317772024488088317570358646316,1181669050675740547337045838098146913⟩,⟨311066272456441815006639014628183189,311149479734254505037716288798707643⟩,⟨58014238792557164839080626840326160,58031270258404446689675296121726701⟩,⟨7629750201316535735661281657029857,7632099943887233555365146494339370⟩,⟨705014470793680105929751963946631,705234825932302618092782444652845⟩,⟨45644484539393886662414034682731,45658600768499928381210510856821⟩,⟨2066381298248630666254746429788,2067001028206986096682739739494⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P061


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P062
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨46089301197379794083861053507159555635,46089301197379794083861053507159555636⟩,⟨253491156585588867461235794289377555992,253491156585588867461235794289377555998⟩,⟨101903444947406724719416789304329777508,101949534248604104513500650357836937067⟩,⟨92178602394759588167722107014319111270,92178602394759588167722107014319111272⟩⟩
def K : DyadicBox := ⟨387636505302566126988192537341156519531,387652232153855975563909687830670140820⟩
def obs : Array DyadicBox := #[⟨8379944172261483391325055313178539636,8380829666756941974487317136869036030⟩,⟨6019885540216878391395462464280514075,6020552098625838598798408794778591608⟩,⟨3100555486968974517458911916151778193,3101083820195294294529390902261473367⟩,⟨1141116145228095120338181944693689411,1141370032495773448493413342661143584⟩,⟨298831360339662095011894673324979499,298909692959037297833668719572549020⟩,⟨55440687475124870723223908689046540,55456732203486953705603440724537094⟩,⟨7257491642379410474998736821877693,7259708370250308947923528227524928⟩,⟨668063481259186934186969797315267,668271838479482437039845785671463⟩,⟨43126743270005064697374665349203,43140134516656358491925851845186⟩,⟨1948457126730065551437169857344,1949047543590699584579641104633⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P062


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P063
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨49189761540482975685883836573735543572,49189761540482975685883836573735543573⟩,⟨270543688472656366272361101155545489646,270543688472656366272361101155545489652⟩,⟨108758562766007859241489162664529286837,108807752527548342217175046501103022384⟩,⟨98379523080965951371767673147471087144,98379523080965951371767673147471087146⟩⟩
def K : DyadicBox := ⟨390061281816705561479584350630441426551,390079307858219156448308914712944193803⟩
def obs : Array DyadicBox := #[⟨8672213493475475308743270270535400269,8673272578377864988608132664859679542⟩,⟨6250352179371687171024807737191089968,6251099442652810166823909270829816032⟩,⟨3238482094784163838238377384243282872,3239059253520787198347198604342088848⟩,⟨1200997270130889568732520509476074736,1201274714142456007200368940081804101⟩,⟨317106392838951873804438699467337975,317191985548210989530331630527564330⟩,⟨59297384932997721419881737593703683,59314901392557790773634106786425811⟩,⟨7816492634741713228939307414565037,7818907912397707382498988066110085⟩,⟨723612244515477538135123295200660,723838509509596882549406502573864⟩,⟨46913321592877097105550702799022,46927793736357182752012709588232⟩,⟨2125802273542169863447135446708,2126436294750908447024910793146⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P063
