import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P016
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨245194357229423869952664457115821062,245194357229423869952664457115821063⟩,⟨1348568964761831284739654514137015841,1348568964761831284739654514137015847⟩,⟨542124723834256176465341114683080368,542369918191485600335293779140196192⟩,⟨490388714458847739905328914231642124,490388714458847739905328914231642126⟩⟩
def K : DyadicBox := ⟨370639166692423570218150338881605578637,370639167118011995982230507210983791648⟩
def obs : Array DyadicBox := #[⟨55351525179268017870674677253041050,55351536294947211781311406991787018⟩,⟨39030653362672104062092384991480814,39030676878608680133957095085594813⟩,⟨19404419527333561870712436075769608,19404439017453001766734417679748380⟩,⟨6799892616624785336241608061831379,6799902182000844891248216498548791⟩,⟨1678997249179598868785130434044546,1679000287242363677867804429985119⟩,⟨291974515703303260438028341546118,291975161776942508214262635903470⟩,⟨35740263017535230823671808525845,35740356540137141235514512066354⟩,⟨3077793900792957654508437541999,3077803199901404605728944058045⟩,⟨186350832124092534366978906164,186351470685985206584450240573⟩,⟨7928159585123507632066123468,7928189971010874357772258607⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P016


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P017
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨13366100319608114668582319840154907395,13366100319608114668582319840154907396⟩,⟨73513551757844630677202759120851990672,73513551757844630677202759120851990678⟩,⟨29552447806653541532235509166582500250,29565813906973149646904091486422655160⟩,⟨26732200639216229337164639680309814790,26732200639216229337164639680309814792⟩⟩
def K : DyadicBox := ⟨372039082939577611828340736943741153718,372040352363843354017812911272288178819⟩
def obs : Array DyadicBox := #[⟨2964084354927777756910691047113222270,2964121492828581405801146218082333058⟩,⟨2092599016729359876476273686215340550,2092667670209322759299351202911887165⟩,⟨1042845426117975412321747172039684976,1042902204338040945676382848029539979⟩,⟨366753160261589790931665132740878610,366780936196761869366814272655875877⟩,⟨90986626033542786642819481142601843,90995410066966106929524123715777475⟩,⟨15915412746330009858314531387349500,15917270721183805766175585507066677⟩,⟨1961772780350843254399497461316349,1962039997150785031316928618393679⟩,⟨170294595631809799533577863132065,170320965363873635943233910082820⟩,⟨10403803147270162467626894295650,10405598343566295464648960263487⟩,⟨447029010341548632399182700574,447113606897761860830798644896⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P017


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P018
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨46764330667167287350117795979956257,46764330667167287350117795979956258⟩,⟨257203818669420080425647877889759413,257203818669420080425647877889759419⟩,⟨103395935105106872331110446911683284,103442699435774039618460564707663243⟩,⟨93528661334334574700235591959912514,93528661334334574700235591959912516⟩⟩
def K : DyadicBox := ⟨370638713431333972450278271599903133966,370638713446823900349719865342318884334⟩
def obs : Array DyadicBox := #[⟨10556899350418681636031006392633397,10556899754734613979840345624969901⟩,⟨7444105436994248942971393936385629,7444106292402461578758536790908372⟩,⟨3700897783971918444812794218040371,3700898492938692164884224644446613⟩,⟨1296904699054522261668324154000381,1296905047002146538087380419100138⟩,⟨320225123847214760446497054368537,320225234359150542860206091999525⟩,⟨55686459355327326793182237907328,55686482856809226900799197598308⟩,⟨6816500581391456904166882387335,6816503983363597884244499914915⟩,⟨587005500332837644558062592909,587005838597470606568772662809⟩,⟨35541250702178944509944828204,35541273930592460828023714360⟩,⟨1512071463402922556722584748,1512072568727709614673447908⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P018


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P019
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨13564530346170371251184866501290772201,13564530346170371251184866501290772202⟩,⟨74604916903937041881516765757099247105,74604916903937041881516765757099247111⟩,⟨29991176595382690836369739834353897336,30004741125728861207620924700855188111⟩,⟨27129060692340742502369733002581544402,27129060692340742502369733002581544404⟩⟩
def K : DyadicBox := ⟨372081052611498121255382519775948459483,372082360154251140929756372601977944534⟩
def obs : Array DyadicBox := #[⟨3006482783810412338986043077105019413,3006521152076198454845601139988090190⟩,⟨2122610190838142525849875678467737795,2122680859758741394278323926033571109⟩,⟨1057879273377074598871599911077396594,1057937714807733700313403092610535318⟩,⟨372080917295028542145834484765942917,372109504222851733011472153762723151⟩,⟨92321573365823765938258498091894920,92330612754472272672201689368885802⟩,⟨16151746486391732412844854160292307,16153658177597954410431775696462410⟩,⟨1991310526818786874482066444191748,1991585418152668762461011134640359⟩,⟨172898549772918343490232440953304,172925670976088228679290901031254⟩,⟨10565569515270259690094855417663,10567415413387674335455844936999⟩,⟨454104066367868302120257476127,454191027999484486197026038976⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P019
