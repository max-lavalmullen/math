import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P168
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨111367247713791208953464524768750632070,111367247713791208953464524768750632071⟩,⟨612519862425851649244054886228128476385,612519862425851649244054886228128476391⟩,⟨246232984695192362996110064263707647506,246344351942906154205063528788476398142⟩,⟨222734495427582417906929049537501264140,222734495427582417906929049537501264142⟩⟩
def K : DyadicBox := ⟨481562546299391845436122165405891062474,481676630937150055632364968310942840067⟩
def obs : Array DyadicBox := #[⟨6474331220011109940126196052608181013,6480252734534297913335644759693506904⟩,⟨5610013001389217195767393393484557374,5613412731518095520192778856864076227⟩,⟨3784660569325949562889740379000050488,3785596092095171800635882897086761009⟩,⟨1814703700169206144538292207639048535,1814945242748940040058918047600001749⟩,⟨593965098949692540053033951999153189,594109364421672094026633882659373741⟩,⟨131041847523497927381412348455345975,131082414464435385205400658478549314⟩,⟨19441979623729981804040668402530566,19448409392620566203334750270160579⟩,⟨1943723941109478421716522090569257,1944336206964677242264566585836814⟩,⟨131557550790780070774698453888301,131593873132802565818335759352977⟩,⟨6065386124356118478874249648263,6066765564441105007095011404012⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P168


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P169
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨120024761792446946201630208284851751719,120024761792446946201630208284851751720⟩,⟨660136189858458204108966145566684634454,660136189858458204108966145566684634460⟩,⟨265374748323100198051804390517807223050,265494773084892644998006020726092074805⟩,⟨240049523584893892403260416569703503438,240049523584893892403260416569703503440⟩⟩
def K : DyadicBox := ⟨502363239053643749265518467300152966416,502501477026895819302494480647717796780⟩
def obs : Array DyadicBox := #[⟨5515829028196288331216736404450875094,5522027319022019564391761091406726788⟩,⟨5027965835342105201451071372208634766,5031652106038356839723348042437198797⟩,⟨3590927396085188568453074975459755075,3592038990403331375498189230560208669⟩,⟨1798981024369169973522296830124855144,1799158052854770755337733290972363900⟩,⟨607838868384477477825382406312539110,607975167606897455909641067212444605⟩,⟨137301662102841935902699832564726725,137344472775592270579521013833497224⟩,⟨20724064623332598429302467824785813,20731149046036535705121591391130373⟩,⟨2095800644961782781998466112079071,2096483734523483187238199405226680⟩,⟨142772534528869781904830139589415,142812785974098743828489638158691⟩,⟨6600152261058891861707519974815,6601651428416680905313761633388⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P169


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P170
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨110616733000341546465613899513705961241,110616733000341546465613899513705961242⟩,⟨608392031501878505560876447325382786825,608392031501878505560876447325382786831⟩,⟨244573596663755159235472331824803880303,244684213396755500781937945724317586268⟩,⟨221233466000683092931227799027411922482,221233466000683092931227799027411922484⟩⟩
def K : DyadicBox := ⟨479871954707071941540442440639512654774,479984111562789411081702111630405905652⟩
def obs : Array DyadicBox := #[⟨6556491830340438422352147502100303852,6562378912370559851347116015278948175⟩,⟨5658365639100259300774123482543510349,5661737413522231893754940266848252302⟩,⟨3799215449799881172928754943356919206,3800137205817053730383441814705019132⟩,⟨1814821292824012727234593027477935272,1815070240527762501485672891135670025⟩,⟨592368414981361888023931450591770874,592513131517435707172926297003323233⟩,⟨130426662950398287239368025186986174,130467011677965862558798558153452749⟩,⟨19323039052109677551728393083779182,19329412611106150955394568039418064⟩,⟨1930041366607307841145781309797541,1930647752772635782791474914146940⟩,⟨130565311959148601006942774956400,130601311523014812073518788899857⟩,⟨6018475072313808929163550578020,6019844679065709465792754164385⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P170


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P171
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨120775276505896608689480833539896422548,120775276505896608689480833539896422549⟩,⟨664264020782431347792144584469430324014,664264020782431347792144584469430324020⟩,⟨267034136354537401812442122956710990253,267154911631043298421131603790250886679⟩,⟨241550553011793217378961667079792845096,241550553011793217378961667079792845098⟩⟩
def K : DyadicBox := ⟨504283370121362764708295728343502055693,504423877547231684728157323008119285570⟩
def obs : Array DyadicBox := #[⟨5432765866658419228768479492900350913,5438977197975269034748195521790948202⟩,⟨4975946446947316038630804046495674844,4979654236440825813334242374476371857⟩,⟨3572066798849557442814745046454017559,3573194934099020910395274301258979704⟩,⟨1796391250060490766578580202747454705,1796564871014802935805669500601988579⟩,⟨608638546934470475246988495494199182,608773898426569311227496690570213529⟩,⟨137767907019092445423663705839099833,137810883356431257420982739769658768⟩,⟨20826808989336911577865203544120807,20833950302537135065768857340739437⟩,⟨2108439464770158038161094897180356,2109128956044669445072935171650525⟩,⟨143722889907000322746428471350382,143763501328874904648127818777609⟩,⟨6645916969090466795221910459529,6647427137334200594587340130208⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P171
