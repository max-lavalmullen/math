import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P380
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨264899433683461367674000169775970201805,264899433683461367674000169775970201806⟩,⟨1456946885259037522207000933767836109927,1456946885259037522207000933767836109933⟩,⟨585692647874133083927214375374670116190,585957547307816545294888375544446086396⟩,⟨529798867366922735348000339551940403610,529798867366922735348000339551940403612⟩⟩
def K : DyadicBox := ⟨1630244942820701002499665177308982242212,1632431264336037604700698875836405557584⟩
def obs : Array DyadicBox := #[⟨3888863022115973978628617557652477,3923066139745540480126330133642036⟩,⟨17300558511967734878947692155116737,17432470539036478703820451945645263⟩,⟨57417403322555219051407453921865609,57784393278190526005869313142893591⟩,⟨115627495598004512982901442456875798,116194527862850865137701218861932591⟩,⟨122449670683790865519611904111654852,122842174291471378728001383700664873⟩,⟨60132729995724791578295682813800447,60230953199314004576923430201558811⟩,⟨13843141376491793524190067397269836,13850699860528579558900854659522228⟩,⟨1767002588918998796747051647811770,1767214660136935022990237991545328⟩,⟨151628851001635410115202272079131,151712600197452089408168861852386⟩,⟨9320513173318399171798534926330,9327818737264189698189164988667⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P380


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P381
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨265941058713202635328864217817588208065,265941058713202635328864217817588208066⟩,⟨1462675822922614494308753197996735144357,1462675822922614494308753197996735144363⟩,⟨587995680814891026712118785594687528031,588261621873604229347447649812505116243⟩,⟨531882117426405270657728435635176416130,531882117426405270657728435635176416132⟩⟩
def K : DyadicBox := ⟨1649384589325869555944774790965016263628,1651614020759946964057960096668869768778⟩
def obs : Array DyadicBox := #[⟨3576600689435856533578148420191855,3608322629501839978605569132806171⟩,⟨16075477337474004170108564708319952,16199245285216746730730105517006236⟩,⟨53945182662001743556253361855916975,54294095527512555657088965794609457⟩,⟨110143932129330706888015402101761961,110692513667018440428889438550216729⟩,⟨118553223026824402606985149335626927,118941240233362963335186206787881953⟩,⟨59103145130685032587756956525190440,59202424913591420910656585100632617⟩,⟨13730298305005666385196559907796657,13738137895617769127109628048536278⟩,⟨1755942259362868940690894533599965,1756145644407867186228222288928324⟩,⟨150440778608025914579606713567767,150522556288429438977981805931999⟩,⟨9255079630504631728083170782997,9262365893067722890557400750654⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P381


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P382
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨263870016026780410700420802263491210967,263870016026780410700420802263491210968⟩,⟨1451285088147292258852314412449201660318,1451285088147292258852314412449201660324⟩,⟨583416605435211488058630393804579067447,583680475451238268469330814606842558662⟩,⟨527740032053560821400841604526982421934,527740032053560821400841604526982421936⟩⟩
def K : DyadicBox := ⟨1611620351182011144143224166734226856027,1613764918479554305936201110095863316762⟩
def obs : Array DyadicBox := #[⟨4222572820272593733615773598539830,4259402382718705478846856603651471⟩,⟨18594755325948252157997595145397152,18735170002325958932768121170977609⟩,⟨61037475306829703665869293523356230,61423011657638499958171677175632355⟩,⟨121246315075932572146360133658121549,121831769860061774750750321183325011⟩,⟨126359241293788854853825390340840424,126755947078969560876674566726472754⟩,⟨61146853373616689838723208173618279,61243986513219836724836255580024460⟩,⟨13954239196132331229549444961403347,13961520874514296794162346810873036⟩,⟨1778099902971786451446196046640585,1778324148789848062299621694776516⟩,⟨152813182726464232891090461582338,152898850139961112485276018272608⟩,⟨9384183041772066744701343392272,9391503229245786016090203268808⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P382


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P383
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨266970476369883592302443585330067198904,266970476369883592302443585330067198905⟩,⟨1468337620034359757663439719315369593972,1468337620034359757663439719315369593978⟩,⟨590271723253812622580702767164778576776,590538693730182506173005210750108643979⟩,⟨533940952739767184604887170660134397808,533940952739767184604887170660134397810⟩⟩
def K : DyadicBox := ⟨1668595780633435089225599538805413103318,1670868685667697239950060090433641286073⟩
def obs : Array DyadicBox := #[⟨3291342678208854090700185176558940,3320776460295693351562123203471661⟩,⟨14943424985880849781250687287768050,15059578915964188059387451242765992⟩,⟨50694377086284459867738650722235170,51026095407270093789821205599723053⟩,⟨104920760698820324980210385051837183,105451316071592516126153636565932138⟩,⟨114762832780732248485953150662104928,115146191739529096307120816727974772⟩,⟨58082505862353464214797596432486497,58182781926208147061822906041268404⟩,⟨13618293523753443839420130937700049,13626411894633885174027510283499843⟩,⟨1745176548209818353703564920392171,1745373283510006506895894174479780⟩,⟨149277710643544726864709772160219,149357512175656884735535275370947⟩,⟨9189476749084387626322802363112,9196739443889764737595948086136⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P383
