import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P288
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨193035015774816440184674430552375002819,193035015774816440184674430552375002820⟩,⟨1061692586761490421015709368038062515504,1061692586761490421015709368038062515510⟩,⟨426800419878119149248315165951301131232,426993454893893965688499840381853506239⟩,⟨386070031549632880369348861104750005638,386070031549632880369348861104750005640⟩⟩
def K : DyadicBox := ⟨813872649515936619852199874196797966574,814452066532502720107582402728714503699⟩
def obs : Array DyadicBox := #[⟨440111179158727482750665628638697720,441949297764695822418829842876584237⟩,⟨848510736326396419136366387280100849,851104096426095146842234588266020132⟩,⟨1184776902958306584552628854772263511,1187155928607702204823923356645445754⟩,⟨956158261714544958867453803542554426,957210325948602683870610273794660470⟩,⟨441186103687360820272460153171879714,441366002260569686075432522283697811⟩,⟨122932417357469467998004468028069668,122944221100308875177087878785252801⟩,⟨22086990673558681174583871590799253,22095063643422214787115296901189293⟩,⟨2626273416665348669891252752799299,2627586029016117720759953445561225⟩,⟨203945082720744432530690409142801,204041495984503098290256738397634⟩,⟨10241039426633195428187201772417,10244662139637806574102321733773⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P288


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P289
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨201692529853472177432840114068476122469,201692529853472177432840114068476122470⟩,⟨1109308914194096975880620627376618673579,1109308914194096975880620627376618673585⟩,⟨445942183506026984304009492205400706778,446143876035880456481442332319469182904⟩,⟨403385059706944354865680228136952244938,403385059706944354865680228136952244940⟩⟩
def K : DyadicBox := ⟨874752594055140972770181784425799047788,875432488732091631223039919112474289500⟩
def obs : Array DyadicBox := #[⟨279751898785637575175126864920467182,281059347654900691648326954354972412⟩,⟨602759892628649833703476396919941235,604879570321575403408536897854103630⟩,⟨934388758748010264381444349636489794,936632749231873854786149743042911640⟩,⟨824154362393381245326151403363032765,825296309107353895195628623922524350⟩,⟨403837356641308632381186089213389542,404073219737076772987129549675002934⟩,⟨115932137918309760785336352924567093,115944705168343313991085474975221698⟩,⟨21156864318237715068952947814178128,21163763142037495799358530879315413⟩,⟨2565396197126252618061157928339023,2566709665641866524262884340783784⟩,⟨204305190372805667806846159887940,204410013177566161308533124225128⟩,⟨10479666772800890146779573417506,10483769046173745308892548910360⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P289


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P290
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨192284501061366777696823805297330331990,192284501061366777696823805297330331991⟩,⟨1057564755837517277332530929135316825945,1057564755837517277332530929135316825951⟩,⟨425141031846681945487677433512397364029,425333316347743312265374257317694694365⟩,⟨384569002122733555393647610594660663980,384569002122733555393647610594660663982⟩⟩
def K : DyadicBox := ⟨808919512128878118726916824185351305065,809490931911716382231625099195493025205⟩
def obs : Array DyadicBox := #[⟨457017257882489433877735530079424851,458906760014930268762320789116250029⟩,⟨872657646900238048955489880092719214,875291508375130441798574175114074885⟩,⟨1207732625989820791584368800799663531,1210119140097982603949750875729447658⟩,⟨967635247872154679543652272219726835,968677981214623490873239212713938595⟩,⟨444364952274697187171896531203272422,444539995669769937979265079509508999⟩,⟨123523032891483891105325572619514997,123535055320934689474552845053701592⟩,⟨22160953044381166240274113573734331,22169111806746654518919591924947891⟩,⟨2630254938161263414427523169019587,2631565720515782557907041386636301⟩,⟨203817861315691283451916604408789,203913523760031818494458315305088⟩,⟨10217313412967271672961233536580,10220897425352498699476915148683⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P290


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P291
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨202443044566921839920690739323520793298,202443044566921839920690739323520793299⟩,⟨1113436745118070119563799066279364363139,1113436745118070119563799066279364363145⟩,⟨447601571537464188064647224644304473981,447804014582031109904567915383627994778⟩,⟨404886089133843679841381478647041586596,404886089133843679841381478647041586598⟩⟩
def K : DyadicBox := ⟨880371233640611908994092929589368000103,881060599223000189096341209659061591425⟩
def obs : Array DyadicBox := #[⟨268550813956557335013351572808384379,269817748508987361113611124068608604⟩,⟨584212338089390766178357601879724577,586291071667597235168870029778687567⟩,⟨914034533497496286455767194972207725,916262779217204545345612843719540239⟩,⟨812791671867382909759564993661290747,813939689963718679744811766030534846⟩,⟨400546327649721307042476948649061357,400786998697339865423970840957386761⟩,⟨115313237545440039383868051865623725,115326128519201846386531659633583325⟩,⟨21070678961449891037853127074175832,21077460690063016204431311557297610⟩,⟨2558881632583912974046368050911992,2560193273645806941365416839866328⟩,⟨204237365929625914634632536606556,204342882461590005179727747210588⟩,⟨10497088271522146628093503473346,10501234944747546206831691538555⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P291
