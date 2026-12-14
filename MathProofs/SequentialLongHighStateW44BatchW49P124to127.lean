import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P124
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨85930103551427016902140972098533041200,85930103551427016902140972098533041201⟩,⟨472615569532848592961775346541931726600,472615569532848592961775346541931726606⟩,⟨189991458952205134370633689309856554093,190077389055756561387535830281955087137⟩,⟨171860207102854033804281944197066082400,171860207102854033804281944197066082402⟩⟩
def K : DyadicBox := ⟨433155398539104700854276404179583121677,433216488954658362329647447052606761857⟩
def obs : Array DyadicBox := #[⟨8848735568876470285011724946691174254,8852813198218970385747783397946296792⟩,⟨6881243069545709790200898354587895944,6883499176438517206706860623013695127⟩,⟨4030366382306571914348257346663394804,4031124723959217887620059133928886251⟩,⟨1708866296191286655936738851920505402,1709264181440464227422821331336859989⟩,⟨509542229877953109238348872415558483,509684628276090901010235917445087418⟩,⟨105138151399213899813273184189164462,105170325445770150540130235778067874⟩,⟨14905727588515464419921577582324896,14910375896387377798231484014058238⟩,⟨1449189802986306845086026496272777,1449624249399584820008896346322958⟩,⟨96708751263582706409459523543029,96735319087498722338000352091169⟩,⟨4439912114638917808351295878056,4440986856491984832204975232391⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P124


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P125
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨91016727247460984098813823765986428756,91016727247460984098813823765986428757⟩,⟨500591999861035412543476030712925358158,500591999861035412543476030712925358164⟩,⟨201237983944136235842477364346595993979,201329000671383696826576178170361980411⟩,⟨182033454494921968197627647531972857512,182033454494921968197627647531972857514⟩⟩
def K : DyadicBox := ⟨441463789789549212405611311361755668724,441533641963697275336930845350845700849⟩
def obs : Array DyadicBox := #[⟨8474683326838650758689589749142800611,8479211638672857169452660469028126664⟩,⟨6705553481241335181888004578276581855,6708061318289802719042043635474246232⟩,⟨4026262151876114334701483101722821600,4027020083248540169435845092055082743⟩,⟨1747641524973190418551988775010560618,1748024391800545728532478860010529399⟩,⟨530852451951306290830589808338956180,530997790461560683226900187055942440⟩,⟨111005335764742453172930266497166038,111039285935793736550490689288769067⟩,⟨15877556512900378171358545333664876,15882537049159237679472378130744680⟩,⟨1551830759629368869975621829619439,1552297454347032043653347937176048⟩,⟨103821399029457819207131520751345,103849755374936087454312868289088⟩,⟨4769300382218223984936302534916,4770433014821940083138209207377⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P125


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P126
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨84996634747331377852945910266699530428,84996634747331377852945910266699530429⟩,⟨467481491110322578191202506466847417354,467481491110322578191202506466847417360⟩,⟨187927559426349676432863407599672661776,188012556061097007810716353509939361310⟩,⟨169993269494662755705891820533399060856,169993269494662755705891820533399060858⟩⟩
def K : DyadicBox := ⟨431698963939251187085373038055653958563,431758533237565521376174474449250962567⟩
def obs : Array DyadicBox := #[⟨8909464959187206270206734908670930530,8913457802978653188584413606042744803⟩,⟨6907917214094019760744893639985084108,6910126643337141549815255206426998794⟩,⟨4028393787654012916973568343201108520,4029153853061174605643063204497726843⟩,⟨1700847518133158288183027302370883308,1701247247309740415575314307279535978⟩,⟨505436643558958698498141072076202292,505578372427269709233537814463877178⟩,⟨104035217186849043082267649943054619,104067062120214406615626478641961554⟩,⟨14725261677736258378839735293009554,14729850343948568499865068925854538⟩,⟨1430252096167079402685223324519117,1430680781831465201230527557129440⟩,⟨95400300973160383823132759770662,95426547172677374854126706464608⟩,⟨4379364166297541438103215302887,4380428340637998816617545821148⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P126


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P127
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨91950196051556623148008885597819939528,91950196051556623148008885597819939529⟩,⟨505726078283561427314048870788009667404,505726078283561427314048870788009667410⟩,⟨203301883469991693780247646056779886296,203393833666043250403395654942377706239⟩,⟨183900392103113246296017771195639879056,183900392103113246296017771195639879058⟩⟩
def K : DyadicBox := ⟨443058270229769087411075065798472505121,443129820171677439561788440985434138220⟩
def obs : Array DyadicBox := #[⟨8398761015682993626337726682367710224,8403369307224716491833874706817294474⟩,⟨6668081071839388242610843153562628352,6670634405252686951721420246056566536⟩,⟨4022852024533679449610553822235204100,4023611252890560437717706316420695237⟩,⟨1753838142942929328665467117280507691,1754217345202896700217371388821395565⟩,⟨534555913934942884424053533589719274,534701661416253817738007594971217719⟩,⟨112052863023366138530224958098231324,112087135951159374230136055859859950⟩,⟨16053405757423815114107456443774530,16058448633361895428534832543035919⟩,⟨1570537081410261561197099822225448,1571009858803936848319868693425066⟩,⟨105122149621222339329921679434836,105150841331573342197061481857088⟩,⟨4829605393274780707977732945523,4830748732136204544004045810933⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P127
