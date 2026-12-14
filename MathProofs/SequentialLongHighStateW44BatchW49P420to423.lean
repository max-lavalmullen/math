import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P420
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨292122023037136444751070138370511658722,292122023037136444751070138370511658723⟩,⟨1606671126704250446130885761037814122971,1606671126704250446130885761037814122977⟩,⟨645881792935108679344616075937201277434,646173914958145815789367146075571789096⟩,⟨584244046074272889502140276741023317444,584244046074272889502140276741023317446⟩⟩
def K : DyadicBox := ⟨2245254079219361766004562845926175850736,2248916397658597181945742137191909735013⟩
def obs : Array DyadicBox := #[⟨383370145501659207088870727173220,387512767460472376914291802324336⟩,⟨2200496292564955188396430422736731,2221675554471526880524349068659486⟩,⟨9555407109247205269191181591275224,9635993409719932132333323625976112⟩,⟨26931054342196212388204029786061173,27119855131660319584977339194711946⟩,⟨43514981505609704275975035067253226,43741632530216971537696531226516952⟩,⟨33304215051285383063443899686782368,33409430201181826387524773532968279⟩,⟨10589951229759958770600149776555775,10604875529182530067698009779453512⟩,⟨1519446109218413078758756618814564,1519999661405807885053639602921145⟩,⟨125903061088842487163344175017310,125931963581904390563959837869345⟩,⟨7484834980308586324478142546390,7490234896229006355141910238975⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P420


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P421
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨293163648066877712405934186412129664982,293163648066877712405934186412129664983⟩,⟨1612400064367827418232638025266713157401,1612400064367827418232638025266713157407⟩,⟨648184825875866622129520486157218689275,648477989523933499841926420343630818943⟩,⟨586327296133755424811868372824259329964,586327296133755424811868372824259329966⟩⟩
def K : DyadicBox := ⟨2274335182406320232617285562381669280372,2278071460930607103674618044997666359533⟩
def obs : Array DyadicBox := #[⟨349011488570636758191781117299219,352810796781610996307756354713959⟩,⟨2021984109239265482017287131598258,2041604802654317247558572819798620⟩,⟨8864311676370939134622826426926214,8939777403976875206674721617648443⟩,⟨25278659698483929517237391762329208,25457990512436834234112912782325103⟩,⟨41485943943619485197179244943420607,41705555423322114709343264577163444⟩,⟨32342460071616852647640847818439838,32446961024557899718793829193341258⟩,⟨10448368985975066523652784961915257,10463552105270464233895019975512904⟩,⟨1510858842711408188505909569811662,1511439923504479472589717967154869⟩,⟨125175427985827618942508862280165,125202300705490044637464641812944⟩,⟨7417920530669367742221908147155,7423202332384649752062837635025⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P421


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P422
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨291092605380455487777490770858032667883,291092605380455487777490770858032667884⟩,⟨1601009329592505182776199239719179673356,1601009329592505182776199239719179673362⟩,⟨643605750496187083476032094367110228689,643896843101567538963809585137968261360⟩,⟨582185210760910975554981541716065335766,582185210760910975554981541716065335768⟩⟩
def K : DyadicBox := ⟨2216978920177988609749986923760679634522,2220569655797278580860923818803850131521⟩
def obs : Array DyadicBox := #[⟨420490758568192402499633171941369,425001309699484290816293582621964⟩,⟨2391435776136762341928743729265691,2414266717920200221123107873472061⟩,⟨10286706881217612888442325673863324,10372650076340514107183931890989619⟩,⟨28654949743996037285594312169488797,28853471598174224238589616211374821⟩,⟨45590103054894992845204128911989596,45823752405889994820040038963772326⟩,⟨34264113278708975752186343732840293,34369961000427639622939383911192599⟩,⟨10728481427852991455903817269534566,10743145876202472063843256929301514⟩,⟨1527928062992769047676430716635963,1528455285219950515091827717113396⟩,⟨126640991889826199989305705368871,126671914542028513017136966186856⟩,⟨7551761035106066368219036196064,7557275739541748709008697411671⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P422


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P423
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨294193065723558669379513553924608655820,294193065723558669379513553924608655821⟩,⟨1618061861479572681587324546585347607010,1618061861479572681587324546585347607016⟩,⟨650460868314788217998104467727309738017,650755061380511776667483981281234346677⟩,⟨588386131447117338759027107849217311640,588386131447117338759027107849217311642⟩⟩
def K : DyadicBox := ⟨2303549185937542530431205149260132569678,2307360102159011936993475199732663379407⟩
def obs : Array DyadicBox := #[⟨317963160178150308834990877475236,321449729645639857259150020261186⟩,⟨1859052942880622527646535573125157,1877237945972984044523693279334258⟩,⟨8226762809105563943073192149621916,8297451006704936364363669154631302⟩,⟨23732710388321351164617271933170199,23903038860720272453273972423452826⟩,⟨39549679697785962846060642307011209,39762384845425030718182899672084345⟩,⟨31401949023998362439218257009083202,31505671808207561475659611809358339⟩,⟨10307063205186083800717348037080454,10322497662914360615931097575355884⟩,⟨1502358787131383852618444715056785,1502967499251796579368316135155976⟩,⟨124474884249396490243383121659834,124499765440209681298217810942551⟩,⟨7352639405270674134234808058280,7357802729935276508984241240194⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P423
