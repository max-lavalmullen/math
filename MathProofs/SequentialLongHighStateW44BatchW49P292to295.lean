import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P292
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨191653038628240407862948862101509615866,191653038628240407862948862101509615867⟩,⟨1054091712455322243246218741558302887263,1054091712455322243246218741558302887269⟩,⟨423744868407039541784979934106437760679,423936521445667782192842882968539270298⟩,⟨383306077256480815725897724203019231732,383306077256480815725897724203019231734⟩⟩
def K : DyadicBox := ⟨804790262088327534168314674531823548963,805355035869511435830821799458492297588⟩
def obs : Array DyadicBox := #[⟨471650877614347180142457210432668513,473584251608297022306052606906752695⟩,⟨893333968651748808500096020403405042,896001753468082038779413578272667664⟩,⟨1227188001163932594104872765799841884,1229580281416705072015133706653641333⟩,⟨977290322384744096005901498563436369,978325037569064254076077340198368242⟩,⟨447031417941507343343614076367931937,447202380469244351631996474566050653⟩,⟨124017330622759088525128972490216867,124029672247928749291799720815785127⟩,⟨22222225394337112658261872225037113,22230454301916723353039898311555570⟩,⟨2633439052824892251106457672021677,2634748097884282958694294714353573⟩,⟨203699371785779971403354864689215,203794401301477146172230020960313⟩,⟨10197001785275324492074621811002,10200553591944303410778343869582⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P292


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P293
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨203074507000048209754565682519341509422,203074507000048209754565682519341509423⟩,⟨1116909788500265153650111253856378301821,1116909788500265153650111253856378301827⟩,⟨448997734977106591767344724050264077331,449200809484106639977099289732783418844⟩,⟨406149014000096419509131365038683018844,406149014000096419509131365038683018846⟩⟩
def K : DyadicBox := ⟨885142854280688763649791187057810684052,885840288541930191672369461283563440139⟩
def obs : Array DyadicBox := #[⟨259424185427956819255307558753112065,260657712485082360727983148175825552⟩,⟨568935014155246517768797346319047403,570979394222039448662433122251936614⟩,⟨897087498711783323855751768670590257,899302028531614583173848310240762760⟩,⟨803247389518636989847646624493221174,804400282089417602605252056564224964⟩,⟨397771304197708715246697316853956304,398016009935021024488299167545929055⟩,⟨114791444884784080950374266435148852,114804676439642791876550744997231517⟩,⟨20997616479688559070481366929833855,21004297899563860234279366866963988⟩,⟨2553256247339568295196668304416597,2554566099978223762024490153591442⟩,⟨204167742290407538924964952659189,204273836336087138818572484758961⟩,⟨10511314185960033106236928968693,10515498554632076386578903449548⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P293


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P294
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨191155427005501704917598508083756262501,191155427005501704917598508083756262502⟩,⟨1051354848530259377046791794460659443755,1051354848530259377046791794460659443761⟩,⟨422644649109164269572810301373185096389,422835804536169771277727899881268852655⟩,⟨382310854011003409835197016167512525002,382310854011003409835197016167512525004⟩⟩
def K : DyadicBox := ⟨801560649035115263285067285722934075168,802120238150615898730016735890001712597⟩
def obs : Array DyadicBox := #[⟨483450771410160399292559640891273203,485419124626899581543995314117196701⟩,⟨909859920909282670641859989512233626,912554329540355070345266783904744811⟩,⟨1242608540914283186177982121987194335,1245005020414797090757596567477238098⟩,⟨984897308529789268357368705279584427,985925600175003557676066631678461129⟩,⟨449127314719226337811969789372156063,449295064594675647710060849803122248⟩,⟨124405127975891638040880377287141180,124417718374020441549349292591981192⟩,⟨22269877874348040812221421623245262,22278160741539975215060999049875441⟩,⟨2635840959862290561676826431034245,2637148511150794522613305762508872⟩,⟨203598681945981134720958219571178,203693212075426815940654517108148⟩,⟨10180773828171816451713358467685,10184300484554039657431578489776⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P294


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P295
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨203572118622786912699916036537094862787,203572118622786912699916036537094862788⟩,⟨1119646652425328019849538200954021745328,1119646652425328019849538200954021745334⟩,⟨450097954274981863979514356783516741621,450301526393604650892214272820053836488⟩,⟨407144237245573825399832073074189725574,407144237245573825399832073074189725576⟩⟩
def K : DyadicBox := ⟨888931792478546410971034078850442656189,889635650341395526441200807638912241674⟩
def obs : Array DyadicBox := #[⟨252419566809696579362899029907305232,253627204582029537896651204122060387⟩,⟨557105499841949744585721761653978676,559122879290868567387313423703391893⟩,⟨883848836354797218445613908359732151,886052260530598853971981174938609771⟩,⟨795737245121144309892641083536488227,796893825992610565591282698322078055⟩,⟨395580663528790980690700485806066031,395828541236703257280775663678777949⟩,⟨114379610579206744539545178976575821,114393161398337424567072287498760393⟩,⟨20939704477123626939234090767345191,20946305714174452539315138220772361⟩,⟨2548731653017070754851987758242338,2550039933193928955919370436714812⟩,⟨204104760782722746430165580767233,204211305718891909718330393402690⟩,⟨10522242928918684232426487414052,10526457218766611691031988471941⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P295
