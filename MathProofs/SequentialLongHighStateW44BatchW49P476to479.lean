import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P476
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨313304971924492810256257303294342575602,313304971924492810256257303294342575603⟩,⟨1723177345584710456409415168118884165811,1723177345584710456409415168118884165817⟩,⟨692717292925053603476584897583791434655,693030597896978096286841154887085777235⟩,⟨626609943848985620512514606588685151204,626609943848985620512514606588685151206⟩⟩
def K : DyadicBox := ⟨2943314956688882032029030915651608757717,2948838102700619691265835523378462394259⟩
def obs : Array DyadicBox := #[⟨52735725887472480304002650012078,53394137386259334619791589792562⟩,⟨364009968667756161109138461633712,368112256522385863620142940916850⟩,⟨1903044408507391719608172141100126,1922232076090715311917128295041654⟩,⟨6705976845751006404758015704625911,6764536251805278647598372372324508⟩,⟨14603298430789352999315738921825684,14705733515200966931393290139800592⟩,⟨16326180503836039379738065506835082,16404627810893157378988395969035158⟩,⟨7477694941296041359141632066979427,7496469877917139579100648809586355⟩,⟨1331291435512546245298060850669521,1332477353256322151473811650876746⟩,⟨114290651580065775618292500608603,114306731067041516405888794462799⟩,⟨6340723972205719145411976568501,6343597163060708014434265769436⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P476


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P477
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨326425877886871501054886958677381661934,326425877886871501054886958677381661935⟩,⟨1795342328377793255801878272725599140637,1795342328377793255801878272725599140643⟩,⟨721727616007872888832355065635690854535,722054041885759760333409952594368236201⟩,⟨652851755773743002109773917354763323868,652851755773743002109773917354763323870⟩⟩
def K : DyadicBox := ⟨3513886219419441794420741999879261012206,3521044469926473431431093195543370941871⟩
def obs : Array DyadicBox := #[⟨14283772285895660233860824347893,14477755601325963948864902988713⟩,⟨110128185989999329840957950962995,111486627229608390026135165175090⟩,⟨641613843894992207293394813942407,648758086608230895467059601971288⟩,⟨2559303985110697429480071830636526,2584423678111034280223122816718429⟩,⟨6559339545272531683386302155286740,6613001445331844504795834538809519⟩,⟨9196215713164282783275326277327502,9251297018471956512584258654151316⟩,⟨5461691620408297767960068221526316,5480465261010270083881227618695028⟩,⟨1183215093927552751204056075581025,1184836541746388788694343413259092⟩,⟨109165337523477407901967572379684,109198946019628157674746253706003⟩,⟨5895395132971233579525822047577,5896878290017145556518590667020⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P477


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P478
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨313106541897930553673654756633206710796,313106541897930553673654756633206710797⟩,⟨1722085980438618045205101161482636909378,1722085980438618045205101161482636909384⟩,⟨692278564136324454172450666916020037569,692591670678222384726124321672653244284⟩,⟨626213083795861107347309513266413421592,626213083795861107347309513266413421594⟩⟩
def K : DyadicBox := ⟨2935602320848887994573346728164346758582,2941104011958721559986601816236828113691⟩
def obs : Array DyadicBox := #[⟨53763481201424406234603305368124,54433851495805292935667555095187⟩,⟨370477241064711997149265726179518,374646550864745949674311695553441⟩,⟨1933623310545978936705321312392305,1953088909825879814705589461431236⟩,⟨6800456781320195321723808922998285,6859730450645322089037032126216342⟩,⟨14770624992375336179234175554807762,14873975743147239557809114454820674⟩,⟨16455299022435474210228413760514070,16534085761387341016998153120061277⟩,⟨7508408572525096475076800919627454,7527166617608783593718913083349267⟩,⟨1333290176293547002885070939205545,1334469654902410572279688929098692⟩,⟨114374927651233081451691218697103,114390839015793860808492014892332⟩,⟨6349021639762624372040754771313,6351917715146003078579507094816⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P478


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P479
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨326624307913433757637489505338517526740,326624307913433757637489505338517526741⟩,⟨1796433693523885667006192279361846397070,1796433693523885667006192279361846397076⟩,⟨722166344796602038136489296303462251621,722492969104515471894126785808800769152⟩,⟨653248615826867515274979010677035053480,653248615826867515274979010677035053482⟩⟩
def K : DyadicBox := ⟨3523511299787527011728351396167690290002,3530697896055841687942884078245049453437⟩
def obs : Array DyadicBox := #[⟨13998073912569528424683640733917,14188413908018817663121827868743⟩,⟨108104497469560820373318925028840,109439750201996175926556557613999⟩,⟨630838507350685381786068257641279,637872941045962827771648247657351⟩,⟨2520870768955255944876430445735543,2545654732478903226414238556955125⟩,⟨6475918416786369041648067721374191,6529012834436338849168058297438357⟩,⟨9109352163308414611911653224058924,9164083081053071253511628840573363⟩,⟨5432025629460528691760443538193712,5450781511570737361108357041549499⟩,⟨1180713882488480535965814679987679,1182341908279865578405674388720425⟩,⟨109090763642516593443376178291256,109124706331830646556313520645968⟩,⟨5890130244607214628628365834132,5891594406079055243716806781979⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P479
