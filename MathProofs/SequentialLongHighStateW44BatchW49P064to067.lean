import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P064
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨45096219520914401286536019206720855825,45096219520914401286536019206720855826⟩,⟨248029207365029207075948105636964707037,248029207365029207075948105636964707043⟩,⟨99707741360741741244531138466059812229,99752837580262655645817674485266533088⟩,⟨90192439041828802573072038413441711650,90192439041828802573072038413441711652⟩⟩
def K : DyadicBox := ⟨386896237083916626801095147310407341683,386911264740636606570095308057174931613⟩
def obs : Array DyadicBox := #[⟨8276948979798980913949635380436598065,8277782546603495062928812097791539983⟩,⟨5940101828310408198537295490683720594,5940744045374271028188282158215208556⟩,⟨3054019161682612849097107640448439372,3054531372166068145759762093538384825⟩,⟨1121396400423382420133223589268541440,1121642557018301732043440846601990244⟩,⟨292925394041604939361882572752215136,293001358537495226826492159567387463⟩,⟨54210493572084493074023785096842574,54226060514114673174785152009823237⟩,⟨7080651155945578887174258665197470,7082803578116731099424655013063675⟩,⟨650571231675244283190868003708159,650773784221592984188353840668373⟩,⟨41936630000578715781646181712298,41949669253672107599332797359431⟩,⟨1892717168472987874245012608964,1893293256070237678350176790622⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P064


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P065
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨50182843216948368483208870874174243381,50182843216948368483208870874174243382⟩,⟨276005637693216026657648789807958338595,276005637693216026657648789807958338601⟩,⟨110954266352672842716374813502799252115,111004449195889791084858022373673426362⟩,⟨100365686433896736966417741748348486762,100365686433896736966417741748348486764⟩⟩
def K : DyadicBox := ⟨390874684337585747550894799098806926313,390893484715045653911346245836208777050⟩
def obs : Array DyadicBox := #[⟨8756356326901400462476284812046266374,8757474653962194773875731813559078230⟩,⟨6318154525426740377921000065475037044,6318929061486410532633390410329580095⟩,⟨3280286142541081398885870798302636766,3280878343680746389754133065692440924⟩,⟨1219635220396775754111237343724514942,1219919983489469609573879888755123395⟩,⟨322907193207289359692969097382623020,322995060369599584630986586670073424⟩,⟨60537654868236086663478015902866226,60555635437662849767187379340552081⟩,⟨7997695802812232745495655807179459,8000173925973980688840278292891339⟩,⟨741694920894507607106826361548605,741926854228574245380061001447294⟩,⟨48147904401337550187500369380704,48162717220460885796669810672234⟩,⟨2183608533191928936129567084598,2184256171803871733578507274170⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P065


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P066
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨44162750716818762237340957374887345053,44162750716818762237340957374887345054⟩,⟨242895128942503192305375265561880397791,242895128942503192305375265561880397797⟩,⟨97643841834886283306760856755875919912,97688004585603102068998197713250807260⟩,⟨88325501433637524474681914749774690106,88325501433637524474681914749774690108⟩⟩
def K : DyadicBox := ⟨386216356059279019341238977666770293484,386230742688026674267848055594159089428⟩
def obs : Array DyadicBox := #[⟨8176035148999779327528729529916907169,8176821537957201489851273241240145479⟩,⟨5862496878239333586783229296536316132,5863116286096846963714923362395402186⟩,⟨3009241758790727195024485228082875505,3009738649368193011210994934954864339⟩,⟨1102622828493518468632626269078612052,1102861654676300224358886305780098643⟩,⟨287350797559220992721318554552804943,287424521063291137547938885630075162⟩,⟨53056440472225404311425764845330597,53071555946980454269939879981197520⟩,⟨6915421045480865077414410104028022,6917512736443296489111712566751671⟩,⟨634265499118702586316902618215810,634462565405987465794635268489144⟩,⟨40828419981446621905638331482191,40841125757397162713122439559113⟩,⟨1840819972709169737930798824629,1841382426528203705297022201319⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P066


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P067
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨51116312021044007532403932706007754153,51116312021044007532403932706007754154⟩,⟨281139716115742041428221629883042647841,281139716115742041428221629883042647847⟩,⟨113018165878528300654145095212983144432,113069282190549344661677499145689152189⟩,⟨102232624042088015064807865412015508306,102232624042088015064807865412015508308⟩⟩
def K : DyadicBox := ⟨391655674003051968155432495699707924037,391675219302921202613857575850563048947⟩
def obs : Array DyadicBox := #[⟨8831227883157999704317322825571918304,8832403485801567192962070722174775688⟩,⟨6379208411989774225242856846554426390,6380008673281668939793887748816460838⟩,⟨3318525341995173421934006697152121846,3319131369472365277667881645035970906⟩,⟨1236913708024935819311896460536382796,1237205233437996329246814934743036685⟩,⟨328336262079626119601481938600819350,328426241277491512655048530836898236⟩,⟨61705573370842409157200843806555759,61723986644297457243509787964791373⟩,⟨8168945743765906178973792990790945,8171482600584787553183465187831457⟩,⟨758815795076971610313850042089252,759053028009651766747189296522858⟩,⟨49317532331424715340319118018752,49332663076414748826580448817917⟩,⟨2238360741707100881348692935589,2239021033176973651340412277548⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P067
