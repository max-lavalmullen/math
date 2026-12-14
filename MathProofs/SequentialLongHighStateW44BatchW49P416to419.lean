import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P416
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨272471087893980194640652350402530390227,272471087893980194640652350402530390228⟩,⟨1498590983416891070523587927213917146248,1498590983416891070523587927213917146254⟩,⟨602433575333590210350482346739994692791,602706046421484190545122999090397223185⟩,⟨544942175787960389281304700805060780454,544942175787960389281304700805060780456⟩⟩
def K : DyadicBox := ⟨1776452534672668908526195759452808343954,1778973172474363536075827453458785093182⟩
def obs : Array DyadicBox := #[⟨2097121827285257246758722814370934,2116706856513075593589680257716443⟩,⟨10041526573212275007275730180854427,10123561435478631965155096612545264⟩,⟨36063281598831450042876218211907906,36313923211778737733044493716596242⟩,⟨80164018826659902550655039309648737,80602504850848237186927819953597762⟩,⟨95586095445148693354660085802998972,95941121021932863321405788705799241⟩,⟨52589498541387949120831643731746914,52694208217938970710342438636291855⟩,⟨13009170931714683702769982096075773,13018792929429211866694122539006730⟩,⟨1690287883850276771101333933008830,1690490845011904487628437051466436⟩,⟨143283126471565030726901104840701,143352001815288342819200748580914⟩,⟨8825816601877174136665043619994,8832876939203409760628676596463⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P416


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P417
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨285591993856358885439282005785569476560,285591993856358885439282005785569476561⟩,⟨1570755966209973869916051031820632121080,1570755966209973869916051031820632121086⟩,⟨631443898416409495706252514791894112673,631729490410265854591691796797679682154⟩,⟨571183987712717770878564011571138953120,571183987712717770878564011571138953122⟩⟩
def K : DyadicBox := ⟨2073390188050863475365114286095597985676,2076622546061709154451144429419343745338⟩
def obs : Array DyadicBox := #[⟨684673498681016269542516426375495,691731894291290516484665086187114⟩,⟨3705117428510275447490200248824020,3738960995108099487022286924983840⟩,⟨15138689175647255319827901577161718,15258825298609555405269727333038823⟩,⟨39559938885174375323005189239181758,39816677214892387511921312203327064⟩,⟨57884294819420991442880238726702980,58155618383827693537865161301125829⟩,⟨39528313233707473535417627033945387,39636284730823252154953042476615050⟩,⟨11445216932040433919707908313356262,11458439087955272379048017420464915⟩,⟨1573539040486792441372541600518660,1573936432751867653873686225574690⟩,⟨130908926778692791961945095309932,130950861202115239979833095311400⟩,⟨7920382633897532745642525748863,7926470173216381229435517713024⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P417


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P418
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨272272657867417938058049803741394525421,272272657867417938058049803741394525422⟩,⟨1497499618270798659319273920577669889815,1497499618270798659319273920577669889821⟩,⟨601994846544861061046348116072223295705,602267119202728478984406165875964690234⟩,⟨544545315734835876116099607482789050842,544545315734835876116099607482789050844⟩⟩
def K : DyadicBox := ⟨1772403733322779037562428474819495584793,1774914961958393544399641005402818520778⟩
def obs : Array DyadicBox := #[⟨2131909095822783702257472400485092,2151788308553487244815573589379415⟩,⟨10188743822369461055817979018512214,10271834801066780374123816747015272⟩,⟨36517974622275341997623635807790875,36771238054848085977304448050027327⟩,⟨80968671001526900618398098233258493,81410337654129577209517849467776354⟩,⟨96245032194375599981886456517964894,96601171610178458866656843002793295⟩,⟨52788439992868532831156075448065489,52893017764318888136396283200647172⟩,⟨13031515052198998936935169672864394,13041082472578049791445847111871045⟩,⟨1692194794008108009851064761692355,1692396403777053305584107377028347⟩,⟨143492183441727848377770146088266,143561461258226828806880219493840⟩,⟨8839251499360004757835334810660,8846321372334779832994770098840⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P418


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P419
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨285790423882921142021884552446705341365,285790423882921142021884552446705341366⟩,⟨1571847331356066281120365038456879377507,1571847331356066281120365038456879377513⟩,⟨631882627205138645010386745459665509757,632168417629021566152408630012112215102⟩,⟨571580847765842284043769104893410682730,571580847765842284043769104893410682732⟩⟩
def K : DyadicBox := ⟨2078358441130226413961433627222154969027,2081603052052126994549219796841180543047⟩
def obs : Array DyadicBox := #[⟨672862614741147469812612847981292,679809311647759151560169738061140⟩,⟨3647790815553495600325193590801523,3681164729360822806873560302089523⟩,⟨14932512735784780718869353557643387,15051237587246636367517102438420792⟩,⟨39112834252010532183985641450697766,39367285705985527275861104192074585⟩,⟨57404915644478728421113679460622807,57674882671899509079344511258743723⟩,⟨39335039823549714104042345494044511,39442971728233705216466163622932281⟩,⟨11420042142668839288997066659457793,11433317569376499274650009462736205⟩,⟨1571876386214311190103807496054263,1572278194554501626425973335811165⟩,⟨130745330497075943521121032154171,130786862058312050018199254991590⟩,⟨7906825222362319511529382827959,7912893469519616764371791344508⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P419
