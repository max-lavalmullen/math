import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P004
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨4262335490401785670931066314908670451,4262335490401785670931066314908670452⟩,⟨23442845197209821190120864731997687480,23442845197209821190120864731997687486⟩,⟨9424023769278348118428587622263070367,9428286104768749904099518688577979040⟩,⟨8524670980803571341862132629817340902,8524670980803571341862132629817340904⟩⟩
def K : DyadicBox := ⟨370780863026404642971366204900893637773,370780991679645833204813780968345139169⟩
def obs : Array DyadicBox := #[⟨960469912380224084032449857016066274,960473314037379525554106724087159024⟩,⟨677345591262508568676606281457838078,677352684905137515897219357384647247⟩,⟨336827247934097242574045767625716912,336833125855595698405893110520512008⟩,⟨118076243849335613855560003918103000,118079127645210101675662086122339007⟩,⟨29168647917416902633629031744087449,29169563427503565426119567518141127⟩,⟨5075386392590824518777974323374849,5075580974670206276250608361001584⟩,⟨621715706045042613011497231576429,621743853690474881685048909804903⟩,⟨53584066878720048388908886026267,53586863421451245777132737649977⟩,⟨3247443558788920784750501902072,3247635420156229806728373967692⟩,⟨138308481131381438023473416437,138317601457259865873283146363⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P004


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P005
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨9348959186435752867603917982362058007,9348959186435752867603917982362058008⟩,⟨51419275525396640771821548902991319038,51419275525396640771821548902991319044⟩,⟨20670548761209449590272262659002510253,20679897720395885343139866576984872314⟩,⟨18697918372871505735207835964724116014,18697918372871505735207835964724116016⟩⟩
def K : DyadicBox := ⟨371323153974650123957534272567026066027,371323773825186087213347075797188851931⟩
def obs : Array DyadicBox := #[⟨2092204409711104344609938281979226875,2092221549756191037762632392669214701⟩,⟨1476146873298341827846530826355580209,1476180768749184660740596529145782177⟩,⟨734725788315362553918625339492200535,734753850962573097487685862393675039⟩,⟨257915894193673999714188509578262972,257929644676735900642811468882820000⟩,⟨63830184675641860859676187125105856,63834542607420152056774907543708649⟩,⟨11131843817237780510617470740287496,11132768086704118852717825270754383⟩,⟨1367314539137277069797007468815989,1367447900572575238317022330572007⟩,⟨118216166262671019481195294348386,118229376645620734809391464162944⟩,⟨7189987864215776223523947017966,7190891097780264746211067291727⟩,⟨307436426525125396556642657248,307479197971938212063305250438⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P005


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P006
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨3328866686306146621736004483075159679,3328866686306146621736004483075159680⟩,⟨18308766774683806419548024656913378234,18308766774683806419548024656913378240⟩,⟨7360124243422890180658305912079178050,7363453110109196327280041916562253213⟩,⟨6657733372612293243472008966150319358,6657733372612293243472008966150319360⟩⟩
def K : DyadicBox := ⟨370725405078372875983706541010374377855,370725483539276506089214724772848929398⟩
def obs : Array DyadicBox := #[⟨750652406405980407039056010766769476,750654471110264607435532720564832898⟩,⟨529353110970035814263957720189175603,529357440766060885503579649154842383⟩,⟨263209852687633226635895731346300193,263213440750853504486098531239157859⟩,⟨92256489384659699031808383007058168,92258249974329059623923972530275183⟩,⟨22786093007353899742032316195818062,22786652035050005198283858664283379⟩,⟨3963889679407539237225660753241413,3964008521122173330536222450664649⟩,⟨485425849429506793148277793081827,485443045271039054027775218715373⟩,⟨41823957504389912081448395804590,41825666486941115854074755197618⟩,⟨2533782389320521722389664957855,2533899678545037947718938965535⟩,⟨107868522994526737626659177742,107874100693012431489423088681⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P006


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P007
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨0,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨10282427990531391916798979814195568779,10282427990531391916798979814195568780⟩,⟨56553353947922655542394388978075628284,56553353947922655542394388978075628290⟩,⟨22734448287064907528042544369186402570,22744730715055438919959343349000598142⟩,⟨20564855981062783833597959628391137558,20564855981062783833597959628391137560⟩⟩
def K : DyadicBox := ⟨371466820447295166468145777451428235343,371467570548528616380930625397593271800⟩
def obs : Array DyadicBox := #[⟨2296904529780497806007082011219514060,2296925526392888654227021169016664490⟩,⟨1620772111347449669037816416902649852,1620813038944576417194568922100786886⟩,⟨806909170398815989910661784725776056,806943047638084891522019430632729952⟩,⟨283359103051160539410827289446260941,283375697164004093036194008350252563⟩,⟨70161105518894233871526238489284333,70166362365207676053786403612377843⟩,⟨12243306303797400247592924524929372,12244420609047036960770847986352466⟩,⟨1504906197071059333551445066286784,1505066872102896580719758281868755⟩,⟨130218608548630951031858998554567,130234512237755839171654043773065⟩,⟨7927251518646380341810429051787,7928337940817050964048599592879⟩,⟨339303406291026959962955845437,339354801228968246978983693920⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P007
