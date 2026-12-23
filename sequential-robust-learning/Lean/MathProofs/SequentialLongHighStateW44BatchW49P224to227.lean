import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P224
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨153986576935614709594815893584886683491,153986576935614709594815893584886683492⟩,⟨846926173145880902771487414716876759200,846926173145880902771487414716876759206⟩,⟨340464321604644122914137940716184457198,340618308181579737623732756609769343885⟩,⟨307973153871229419189631787169773366982,307973153871229419189631787169773366984⟩⟩
def K : DyadicBox := ⟨611406831816790929200208143654148363112,611683782482845531255842455890889372436⟩
def obs : Array DyadicBox := #[⟨2241934031791133208519783590722019447,2246998523602520230849003519956040366⟩,⟨2711603827143504955847275256928066820,2715622386903281040860333809981719893⟩,⟨2523012850384195082344769354132047920,2524988008637231975173844376423490758⟩,⟨1516082018613203006295533759297784218,1516503381054797268011396796911752286⟩,⟨581012211600578358270216316057311205,581061812541475468812190461922387683⟩,⟨144661962540763174212788768649757982,144703738726710251543792238583860500⟩,⟨23670954433586808188827850870471678,23680220839107665964873739193444507⟩,⟨2548370740918319891521110166856454,2549379372569445640229550591789701⟩,⟨180884531650647705818016608717504,180945233121400359628321030093245⟩,⟨8544741538525136223186697458418,8546896706508877673057904098737⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P224


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P225
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨159073200631648676791488745252340071047,159073200631648676791488745252340071048⟩,⟨874902603474067722353188098887870390758,874902603474067722353188098887870390764⟩,⟨351710846596575224385981615752923897084,351869919797206873062773104498176237159⟩,⟨318146401263297353582977490504680142094,318146401263297353582977490504680142096⟩⟩
def K : DyadicBox := ⟨632308237363572001168192883977853742268,632613895443075376270028987471254360121⟩
def obs : Array DyadicBox := #[⟨1883060616283223331956751480421616842,1887718769632258317319189485969181827⟩,⟨2403992373557944077599314822893604545,2407932762658827101572939852293475667⟩,⟨2342308169924109217866546180148285004,2344404965592812797588288284187905630⟩,⟨1451370560506749362163809970224717077,1451877442871495432919845018112053899⟩,⟨567332382447941084654048010798947696,567376229106962123695019555300479832⟩,⟨143336395492761841222930059292169116,143375931127489713165086473278760005⟩,⟨23768347538650483093955302505302228,23777779485364438647428435157903662⟩,⟨2589681813439398257161797303138323,2590742335054171673829730746395222⟩,⟨185463643176235435767448364383521,185528287104627181880614825020169⟩,⟨8807401562591602475310631709770,8809693626655689946274597571944⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P225


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P226
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨153053108131519070545620831753053172719,153053108131519070545620831753053172720⟩,⟨841792094723354888000914574641792449954,841792094723354888000914574641792449960⟩,⟨338400422078788664976367659006000564881,338553475186920184046913279837753618057⟩,⟨306106216263038141091241663506106345438,306106216263038141091241663506106345440⟩⟩
def K : DyadicBox := ⟨607718923582132728262792567001472035808,607990875593431915102561486053923094713⟩
def obs : Array DyadicBox := #[⟨2312150018575447762429126282046585591,2317284904440543983813291100117130198⟩,⟨2769784081437080328133669054378744014,2773813068848864645479211716421685141⟩,⟨2555972234967650126972925290977821049,2557923981926640251716297376449436306⟩,⟨1527506644614051853892410822806839247,1527912674917029489172137735339876294⟩,⟨583300803436754046371690497022452834,583352260054152738439390067966533267⟩,⟨144840667780107973688347406476237200,144882784476129028528361488400792405⟩,⟨23642594841630797118311517232283429,23651823652779989465424679761859056⟩,⟨2539904516252528198514786821732187,2540903584042154565849481047415064⟩,⟨180004772171645886363589805937236,180064777674835478883325692957105⟩,⟨8495543792606885045535128491230,8497675219692579816657102512910⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P226


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P227
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨160006669435744315840683807084173581819,160006669435744315840683807084173581820⟩,⟨880036681896593737123760938962954700004,880036681896593737123760938962954700010⟩,⟨353774746122430682323751897463107789401,353934752791866426639592581270191962986⟩,⟨320013338871488631681367614168347163638,320013338871488631681367614168347163640⟩⟩
def K : DyadicBox := ⟨636296306246403383572947296799902104717,636607513570967617456805128192227524162⟩
def obs : Array DyadicBox := #[⟨1821575401055545496648695337406686526,1826155493182398255706903895685606483⟩,⟨2349361922607302454939844368810355188,2353284029115399283451514923353011952⟩,⟨2309017272917448029006683437985109124,2311135085884139038985452798271883019⟩,⟨1439081006210333643080691685018629558,1439603870755691305052881231373408681⟩,⟨564613817471903173136095316685807905,564657281282837213312209421770271099⟩,⟨143030617346245782022764281803323542,143069669858598095718748791094006077⟩,⟨23775693535774390625670070170270692,23785148016705270178241948594683488⟩,⟨2596350047881272074801881848495725,2597420005840374115128754584964509⟩,⟨186262695272336647428620936500877,186328090337532251540946685432119⟩,⟨8854557524170726776322022640983,8856876158895895291587601117756⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P227
