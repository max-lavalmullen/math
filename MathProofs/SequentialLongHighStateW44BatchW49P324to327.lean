import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P324
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨222043050319802402287490815071240325783,222043050319802402287490815071240325784⟩,⟨1221236776758913212581199482891821791806,1221236776758913212581199482891821791812⟩,⟨490937184257083111457642192122512360306,491159227307402913859929682937583600635⟩,⟨444086100639604804574981630142480651566,444086100639604804574981630142480651568⟩⟩
def K : DyadicBox := ⟨1049395386790993467812936330564367728487,1050383999213851655869263299651926838538⟩
def obs : Array DyadicBox := #[⟨84610852777694838183640549165769000,85111414070273005941755942607970875⟩,⟨235211182563390853412335165963387281,236322208947820271164925330415786259⟩,⟨470538715613569551754117115984654299,472185027831926346010564995144294365⟩,⟨529147023798307030112677738305135621,530333066916297211762646151712492609⟩,⟨312171673606110812779619466105686998,312527598872185359889728413386645959⟩,⟨98879960005382449926577472162653769,98914628646336421574482387466950954⟩,⟨18681224462718994994207073108478613,18684252942239229755117670167218661⟩,⟨2333632507576912027349249819807112,2334774971159354103576824991005394⟩,⟨196633147559113885739380393335367,196752100156392748097378755119860⟩,⟨10728485308791807936473536399515,10733920006517200967622346119917⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P324


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P325
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨227129674015836369484163666738693713338,227129674015836369484163666738693713339⟩,⟨1249213207087100032162900167062815423359,1249213207087100032162900167062815423365⟩,⟨502183709249014212929485867159251800190,502410838923030049298970030825990493907⟩,⟨454259348031672738968327333477387426676,454259348031672738968327333477387426678⟩⟩
def K : DyadicBox := ⟨1101247409420887662729895186016810367912,1102332971527688257113911416226735970447⟩
def obs : Array DyadicBox := #[⟨61023640720297908736237459717062451,61404446974387055125618383333213019⟩,⟨180308533718163471031901655432107981,181218581004971696330056728555382766⟩,⟨384516662338359747144344497140307739,385980572840302715627663115201521082⟩,⟨462234025523843644890078974813077798,463388822380648539010012756986133783⟩,⟨288646349569651420388342865103486966,289026259618830994328230711985670337⟩,⟨94561012733721768517075897230322639,94603822028151522704766039866318701⟩,⟨18058214392332719439934759122817192,18060370261210382217830533831561464⟩,⟨2263285968407514187657104042842740,2264346451797979457057057414689471⟩,⟨192869454656912388922275462398362,192989586979895138907646880890888⟩,⟨10707192004317792722658035355126,10712982329897687278178827830391⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P325


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P326
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨221109581515706763238295753239406815011,221109581515706763238295753239406815012⟩,⟨1216102698336387197810626642816737482560,1216102698336387197810626642816737482566⟩,⟨488873284731227653519871910412328467989,489094394312743360283110206165567874807⟩,⟨442219163031413526476591506478813630022,442219163031413526476591506478813630024⟩⟩
def K : DyadicBox := ⟨1040271789514982619685295735576343674341,1041243580293802192538143546265337819959⟩
def obs : Array DyadicBox := #[⟨89733657375127703843946261999532490,90259234727315608964332744235735107⟩,⟨246641301251366426536241242141102559,247791872151664840429687796200598438⟩,⟨487631930556179011641870315998872663,489311117897586249103808915587727019⟩,⟨541812242187056603264469694495738521,543002156813934654779716971700905539⟩,⟨316470198570414197094829489532567917,316821359636098809222957599305918234⟩,⟨99669733863634954383630967697361513,99702949021718798957886792594441725⟩,⟨18796533356561841637228009450328054,18799765108910991010024598271300566⟩,⟨2346208299836246717321854906784816,2347364193853812852251224935560741⟩,⟨197247778631352128563767751025060,197366383979935190955552448413967⟩,⟨10728404752402746426668419172528,10733774275148873836989939907487⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P326


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P327
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨228063142819932008533358728570527224110,228063142819932008533358728570527224111⟩,⟨1254347285509626046933473007137899732605,1254347285509626046933473007137899732611⟩,⟨504247608774869670867256148869435692507,504475671917689602875789507598006219734⟩,⟨456126285639864017066717457141054448220,456126285639864017066717457141054448222⟩⟩
def K : DyadicBox := ⟨1111169377972667994224761691258330099827,1112273747098444761249629169960039180061⟩
def obs : Array DyadicBox := #[⟨57403659781305692585267011513046520,57765322935620845945224647761329616⟩,⟨171496504992160855881796934532497804,172372395555278176915593584482395788⟩,⟨370020461796877436186468383356932930,371450607606780496276060966687427572⟩,⟨450370967061039900416349212583666451,451518205711165114065761026829500835⟩,⟨284314937792676248327130269505844406,284698846997281723146835509444827774⟩,⟨93764897712057876831994506029114359,93809210577720910105918808286603324⟩,⟨17945132042187108929626989178163669,17947197904434067589421109994992987⟩,⟨2250121090222690842234089240369490,2251164989264382184519049459573130⟩,⟨192105619038386479731395426697141,192225827826706636845035090670131⟩,⟨10699182320928933958479979029756,10705037537630426593079826778291⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P327
