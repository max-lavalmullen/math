import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P248
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨165812426421141363107604461957833545903,165812426421141363107604461957833545904⟩,⟨911968345316277497091824540768084502466,911968345316277497091824540768084502472⟩,⟨366611274817143553830913465388769969991,366777087243564695194021069850727803540⟩,⟨331624852842282726215208923915667091806,331624852842282726215208923915667091808⟩⟩
def K : DyadicBox := ⟨662217979016599608307582602369459287808,662565801137993876657545579678177874622⟩
def obs : Array DyadicBox := #[⟨1469414464404581376204804632678848264,1473492939471063076576009526726500360⟩,⟨2023231854137191952988891580641316345,2027012950953367002309949080693313192⟩,⟨2101918504437149421818238710892653006,2104155372863187242249125509399190208⟩,⟨1360176564168601570418071284193458911,1360799923140915523650276528825592690⟩,⟨546418692407942253141085997842540620,546467217222758243099882441716493419⟩,⟨140721659851202471791858715944421727,140757197655583835477912191979740656⟩,⟨23748215770967791865912718186056057,23757748346323514284804157424363578⟩,⟨2631150825595808025848695391514649,2632278260340712168954386495114769⟩,⟨190921981147995053668478586704072,190992238742766407272069173279293⟩,⟨9139919591819077980267316199787,9142414373569622563349918736125⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P248


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P249
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨174469940499797100355770145473934665552,174469940499797100355770145473934665553⟩,⟨959584672748884051956735800106640660536,959584672748884051956735800106640660542⟩,⟨385753038445051388886607791642869545535,385927508385551185986963561788343480204⟩,⟨348939880999594200711540290947869331104,348939880999594200711540290947869331106⟩⟩
def K : DyadicBox := ⟨704706927482807786494272252382524211322,705116738914107715872419695700521861487⟩
def obs : Array DyadicBox := #[⟨1037968613838879332561173392883955406,1041280910349205078505019908250685417⟩,⟨1583882587163031372420760716897273579,1587369362755778350802780327632680615⟩,⟨1796441089977900544552428570190397724,1798807720447235673279576406231511583⟩,⟨1236175901735162355357921583349495882,1236948568767244298034062217859840904⟩,⟨515834138337405702112271590531061629,515907958456626491006709875032757602⟩,⟨136115500166044204921938244983100864,136144171992189125850538156698684913⟩,⟨23478102167498401774721466303592297,23487523192418329006195872588827161⟩,⟨2660520770010276198947867112755264,2661726919868452244026494526317553⟩,⟨196773605130692643244836464714560,196851692513653690676711077349736⟩,⟨9537019163174779782187118549113,9539814867301112430297969794773⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P249


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P250
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨165061911707691700619753836702788875074,165061911707691700619753836702788875075⟩,⟨907840514392304353408646101865338812907,907840514392304353408646101865338812913⟩,⟨364951886785706350070275732949866202788,365116948697414041770895486786568991667⟩,⟨330123823415383401239507673405577750148,330123823415383401239507673405577750150⟩⟩
def K : DyadicBox := ⟨658755763560540526677221675283128743892,659098641246085718757470052841483721825⟩
def obs : Array DyadicBox := #[⟨1512030519849116134114231134268569168,1516174999450472068165133824608057221⟩,⟨2064024714930250707988552351702031298,2067826665191727215788056753637651976⟩,⟨2128653256275577413773252938770743164,2130875991223660549134918483329853216⟩,⟨1370596692418839549812981589491381468,1371207000837322553782047340233120055⟩,⟨548887444836583392751010907350144731,548934869143395589579895908579515103⟩,⟨141058083009924645122481947649592980,141094124769280663743340004274810183⟩,⟨23758828911297182981692158431644419,23768357768502915224103050478012380⟩,⟨2627313893280018402530103549686170,2628434049219377899219648063211169⟩,⟨190350952756828412726175079365684,190420563490963263534411796005195⟩,⟨9103833228985746332403146908736,9106304144075552208899361686329⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P250


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P251
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨175220455213246762843620770728979336381,175220455213246762843620770728979336382⟩,⟨963712503672857195639914239009386350095,963712503672857195639914239009386350101⟩,⟨387412426476488592647245524081773312738,387587646931701839410089144852502292078⟩,⟨350440910426493525687241541457958672762,350440910426493525687241541457958672764⟩⟩
def K : DyadicBox := ⟨708621853970523362139501356913059299919,709037496080452411288495971641963588295⟩
def obs : Array DyadicBox := #[⟨1005590604237389564148481106309919772,1008837216666618597785450228729128369⟩,⟨1548595245309998606525031690547198315,1552052096500789098924304180231665879⟩,⟨1770341286807918582328705649893512651,1772715923845179175285609631774261351⟩,⟨1225148794559352994953634568355706533,1225934137987262464088653780732085369⟩,⟨513023121291582106041408439741644403,513100099825055986549768196389806425⟩,⟨135659192213091786814492925394341478,135687179551673706930071176935822821⟩,⟨23442255451397331466742192321951277,23451652451352730950982493579900679⟩,⟨2661740587020778912259574553164727,2662952968616860281904907116332654⟩,⟨197213081472208824688929358954202,197291877124340861644116031082104⟩,⟨9569651607287224536508951458330,9572475743321932995269398538836⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P251
