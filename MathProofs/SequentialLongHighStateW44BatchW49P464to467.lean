import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P464
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨317322113057665172057235705152135424990,317322113057665172057235705152135424991⟩,⟨1745271621817158446314796378336744837445,1745271621817158446314796378336744837451⟩,⟨701599191970497695418548144091371424652,701916514083555360590605379796523560081⟩,⟨634644226115330344114471410304270849980,634644226115330344114471410304270849982⟩⟩
def K : DyadicBox := ⟨3104995940155788895840748558326707986479,3110972997671893879118883606612752311923⟩
def obs : Array DyadicBox := #[⟨35574977345499797484261318333214,36030902683306640876530096842654⟩,⟨254076267934057872957319056934790,257021486109387003683307080649354⟩,⟨1373682552663228986297806891622917,1387971523526861450203569100347709⟩,⟨5032953703696531097684322253738969,5078565953747356598373470481117582⟩,⟨11541879672691077087771476727903356,11626938152192328704352038159952723⟩,⟨13848676952415331024064278237972357,13920087553464595102219670307582953⟩,⟨6854844523359203683923865001895131,6873858324969164872905744634147526⟩,⟨1289398634835415794604689790844478,1290716403640654279999039914742008⟩,⟨112644157520339207193781264593339,112664446521057200466930771387582⟩,⟨6183059509519672184561382702408,6185480216039327235895194102417⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P464


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P465
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨322408736753699139253908556819588812546,322408736753699139253908556819588812547⟩,⟨1773248052145345265896497062507738469003,1773248052145345265896497062507738469009⟩,⟨712845716962428796890391819128110864539,713168125699182496029645727684930453355⟩,⟨644817473507398278507817113639177625092,644817473507398278507817113639177625094⟩⟩
def K : DyadicBox := ⟨3325774975262176886480081335801526593646,3332384126471378928074336769293311380418⟩
def obs : Array DyadicBox := #[⟨21440235204185277442477920964208,21724116730993559234015203445242⟩,⟨159834744365601601953473057807209,161753534752007151661226631583556⟩,⟨901198574552048558624640038357610,910940331884581392458708499824374⟩,⟨3464277067002489225831812041702520,3497126742433227616775690447010230⟩,⟨8462327290467767506211866283845107,8528520052540278549979793958469544⟩,⟨11086317530979840502536382797119729,11148581122629943475275929929039527⟩,⟨6070167474138257698212180386075777,6089185159678763850947972359181975⟩,⟨1232104582325705726887488988015143,1233592005538526236007413835451435⟩,⟨110677203413323400455582331995520,110704382931285645939460783152993⟩,⟨6010906983706028640685041309507,6012787971168491375387471709958⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P465


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P466
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨316388644253569533008040643320301914218,316388644253569533008040643320301914219⟩,⟨1740137543394632431544223538261660528199,1740137543394632431544223538261660528205⟩,⟨699535292444642237480777862381187532335,699851681088895807013785903024507834253⟩,⟨632777288507139066016081286640603828436,632777288507139066016081286640603828438⟩⟩
def K : DyadicBox := ⟨3066464803597539412697082583608589541727,3072332978212262693478430265421091419217⟩
def obs : Array DyadicBox := #[⟨39001835097768979783493419860935,39498666726769468636676370555273⟩,⟨276357645488967064839539910899809,279540372924901237325758378713670⟩,⟨1482587133256133688756304206609783,1497898599374814610333050738990871⟩,⟨5383457257555572863623627351552641,5431832349580787077234828036544260⟩,⟨12199958277720158760538806659864582,12288857411689828722485910853649813⟩,⟨14401090793144131001584684418034174,14474159830185837848405936673351295⟩,⟨6999611237304948046427414242520655,7018587480752890515040599716106406⟩,⟨1299384448431076885943610536787657,1300671350603929758450044497327425⟩,⟨113017585451880413494379797418482,113036797083117543251315395704032⟩,⟨6217953833802106526745373715586,6220477749494065072655111556474⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P466


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P467
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨323342205557794778303103618651422323318,323342205557794778303103618651422323319⟩,⟨1778382130567871280667069902582822778249,1778382130567871280667069902582822778255⟩,⟨714909616488284254828162100838294756855,715232958693842049606465204456946179182⟩,⟨646684411115589556606207237302844646636,646684411115589556606207237302844646638⟩⟩
def K : DyadicBox := ⟨3368363470106042222999900097016668989382,3375096111226936465773353770487983326054⟩
def obs : Array DyadicBox := #[⟨19518901082635732047172649841607,19778878253577102738855706554476⟩,⟨146655984571590407816295092258131,148427772588678687317225954331207⟩,⟨833234579530514908124017416055158,842304393771849739453170869932075⟩,⟨3230885843251521749942590281116656,3261771830791283281205238473031435⟩,⟨7981938736895274790681200446331975,8045038827619899968566868114448088⟩,⟨10624494671435996476288964303338062,10685078193118297098798205456333140⟩,⟨5927594682023503106743904966674719,5946575300761270464783289881803805⟩,⟨1221038320668519142891518305716030,1222556975232556425124641888420541⟩,⟨110324490835546533015934631754964,110353113477295688989008326927308⟩,⟨5982512622631436124116939827297,5984298901514152299510654512284⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P467
