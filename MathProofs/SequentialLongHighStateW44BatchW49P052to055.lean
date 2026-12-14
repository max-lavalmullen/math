import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P052
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨28317502506189945400529050534260874367,28317502506189945400529050534260874368⟩,⟨155746263784044699702909777938434809018,155746263784044699702909777938434809024⟩,⟨62609998041185969280569730731250793225,62638315543692159225970259781785054103⟩,⟨56635005012379890801058101068521748734,56635005012379890801058101068521748736⟩⟩
def K : DyadicBox := ⟨376965874690336536133036982360201017448,376971647979525574679506896333884973994⟩
def obs : Array DyadicBox := #[⟨5897955917316376084786157490653874499,5898183597596984694143793553280384418⟩,⟨4183607079411990796624887269683842797,4183895365506988150496660913336290196⟩,⟨2104290298965243128054967822639881363,2104527250282319873228309025202823146⟩,⟨750040948860230711743242364046657779,750155794892469678066684023338850416⟩,⟨189272685129986728381184692375558841,189308557565515686469506840383199926⟩,⟨33777189806175800381552668423610929,33784660693499742336520996162952731⟩,⟨4257358463076595083859498134497328,4258413105841544545518796929364117⟩,⟨378491127003330747118488620641898,378592962983521518514283593106599⟩,⟨23701914195012662043355069431765,23708676754533762116475282046005⟩,⟨1044130345816985602970607020130,1044440241530732591987539487024⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P052


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P053
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨39738970877997747292145870952092767923,39738970877997747292145870952092767924⟩,⟨218564339828987610106802290236510223576,218564339828987610106802290236510223582⟩,⟨87862864611253019262934520675077109877,87902603582131017010226666546029202648⟩,⟨79477941755995494584291741904185535846,79477941755995494584291741904185535848⟩⟩
def K : DyadicBox := ⟨383202216030689174763289900758367845998,383213773848579695253743542244947388477⟩
def obs : Array DyadicBox := #[⟨7644794523743488873848095605400979652,7645378807863685532140773508887823897⟩,⟨5460923955151379597207073643217907153,5461442178004404848146621018844452638⟩,⟨2783597761429774146843542631798444274,2784020682097265116157015123791867832⟩,⟨1010549408774532465284634473239687787,1010752966369570197250776541609592637⟩,⟨260626674044839960701163742323936554,260689650115618790581691691726452631⟩,⟨47617333049820811610224912228124246,47630287481659544596310125659704474⟩,⟨6145650136208153542786048280916909,6147451025013854309942552792672376⟩,⟨558837005909909010990566803941126,559007711436181890979884847222977⟩,⟨35720258067936057371436166522361,35731349730657259724247831943357⟩,⟨1601826984013131136956234363700,1602322646788033655728111215096⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P053


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P054
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨27819890883451242455178696516507521002,27819890883451242455178696516507521003⟩,⟨153009399858981833503482830840791365511,153009399858981833503482830840791365517⟩,⟨61509778743310697068400097997998128935,61537598634194148310855276694514636459⟩,⟨55639781766902484910357393033015042004,55639781766902484910357393033015042006⟩⟩
def K : DyadicBox := ⟨376743653558228870281804415590118501789,376749222440718900243061419521788407627⟩
def obs : Array DyadicBox := #[⟨5810736728345816963173018229481906204,5810953924029476081385166785869575650⟩,⟨4120793753533700658885344510211738873,4121072874382137941652134425053428503⟩,⟨2071777405181520749430621659157146488,2072006876295095121616596506234454489⟩,⟨737987991489339497710347247416311127,738099250707811606189378986557086044⟩,⟨186086724811361435755757921821101099,186121493111540631580901861638718346⟩,⟨33179485699566575051941088131343470,33186730886371286973295693869086579⟩,⟨4178116258628814491212449843100248,4179139764921155849797746592139879⟩,⟨371094515414941009772902258190482,371193427102156273219611808194751⟩,⟨23217303146449832674866293476470,23223877793518847596999337927273⟩,⟨1021897118269783471643865513377,1022198728135962103344662530856⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P054


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P055
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨2,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨40236582500736450237496224969846121288,40236582500736450237496224969846121289⟩,⟨221301203754050476306229237334153667084,221301203754050476306229237334153667090⟩,⟨88963083909128291475104153408329774167,89003320491629027925341649633299620292⟩,⟨80473165001472900474992449939692242576,80473165001472900474992449939692242578⟩⟩
def K : DyadicBox := ⟨383524268633084447614025173635035447251,383536127680142344223548400639147997697⟩
def obs : Array DyadicBox := #[⟨7708845948027432476614050154112681146,7709451204723966354267860655155157006⟩,⟨5508837393035144277204659641042515726,5509366484591646518647097056092853666⟩,⟨2810073285889212323317522392743379463,2810504589590020684020374002253933556⟩,⟨1021160233978369407513626166324049343,1021367782527303853982497786106219274⟩,⟨263658023895317710624785193716328582,263722214691329601677633146101981321⟩,⟨48226717871592104466555000514141399,48239916483343890296036060430318633⟩,⟨6231140445167703343864897750934681,6232974230860410557402787579225293⟩,⟨567167148437182656087239565043930,567340845535977823040042056012517⟩,⟨36282676049796802855839088747154,36293951941182200498737877945418⟩,⟨1628113137112289253629768365960,1628616490281180596379276206632⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P055
