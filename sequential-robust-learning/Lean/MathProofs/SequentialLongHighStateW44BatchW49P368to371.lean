import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P368
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨247480194482166594338814367741457916652,247480194482166594338814367741457916653⟩,⟨1361141069651916268863479022578018541586,1361141069651916268863479022578018541592⟩,⟨547178710000070340083118567076363453717,547426190194552506677457381444104911637⟩,⟨494960388964333188677628735482915833304,494960388964333188677628735482915833306⟩⟩
def K : DyadicBox := ⟨1350299587468088354417571333302978964528,1351880009649178502327937792562615324593⟩
def obs : Array DyadicBox := #[⟨14840567216006285673036115352033277,14953133890345264288000554340777616⟩,⟨55187395059318053446276895039191538,55540815969942012263129937722332680⟩,⟨150740662753219178110758474952182531,151516616263825634554480350837858675⟩,⟨239412887064869953365031572129744733,240297389556072208115759762119802155⟩,⟨194998920382813199567103006276936431,195427853422579764789467143174367374⟩,⟨76707175965140315994576816987524673,76782392844197190645329368418193889⟩,⟨15713872576241612733425329368758988,15717259293834796103703824843919366⟩,⟨1977303294480500402653591589596610,1977920344943492279204393514974684⟩,⟨172204216030177240985262309216052,172314584678341994218240954305461⟩,⟨10225010821774576328830003791468,10232033433093359254725902335404⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P368


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P369
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨256137708560822331586980051257559036302,256137708560822331586980051257559036303⟩,⟨1408757397084522823728390281916574699661,1408757397084522823728390281916574699667⟩,⟨566320473627978175138812893330463029263,566576611336538997470399873381720588303⟩,⟨512275417121644663173960102515118072604,512275417121644663173960102515118072606⟩⟩
def K : DyadicBox := ⟨1480475904265971027467425145062941876402,1482332120443699366437137489452821563829⟩
def obs : Array DyadicBox := #[⟨7738160415947149855567308194227581,7801454937085408737314703147052147⟩,⟨31516472010036538402536500386960676,31737240216425795332938879264435865⟩,⟨95051520561040792846750712473709622,95598787026956541967917207848244228⟩,⟨170086533420473031171958332120369350,170814046874933737586291503682344548⟩,⟨157415811157054662117055106317582852,157836138004571119158113377777484998⟩,⟨68635024057023126182823879839697815,68722716529564584326731889120063044⟩,⟨14781442534679463126317166305061527,14786707121268698451631659025439394⟩,⟨1866883820092535255317877732281916,1867280953251931356111272616868901⟩,⟨161933487142009807061975064159493,162032363910632296127407092848660⟩,⟨9825256040049377638222966463340,9832551285392483008822333635637⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P369


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P370
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨246729679768716931850963742486413245823,246729679768716931850963742486413245824⟩,⟨1357013238727943125180300583675272852026,1357013238727943125180300583675272852032⟩,⟨545519321968633136322480834637459686514,545766051648401853254331798379946099763⟩,⟨493459359537433863701927484972826491646,493459359537433863701927484972826491648⟩⟩
def K : DyadicBox := ⟨1339768570847423155033757655912416632440,1341327165282503039960350710096263152295⟩
def obs : Array DyadicBox := #[⟨15680994899720016287437510999100184,15799138076106967509479343773598844⟩,⟨57843775545416029610456164942085104,58211228895045300082594354536330232⟩,⟨156613623511563132055480626806682944,157411672292571325004156572312520831⟩,⟨246168395185316680353298644087194616,247065887518183952560263870249123341⟩,⟨198359500392873726547622182811844778,198788278723037493780692466507778408⟩,⟨77391102946230022011745289426507099,77465175321570222402215724911108640⟩,⟨15795953038851208288961671910564710,15799204780632127359868485286377358⟩,⟨1987359988661513394048122660236001,1987995620778258749641936876229172⟩,⟨173076222492236127764108462337431,173187392322704969788624314825236⟩,⟨10254401029954310757133100999121,10261390102159802534937879093977⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P370


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P371
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨18,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨256888223274271994074830676512603707131,256888223274271994074830676512603707132⟩,⟨1412885228008495967411568720819320389220,1412885228008495967411568720819320389226⟩,⟨567979861659415378899450625769366796466,568236749882689650893525456445879400177⟩,⟨513776446548543988149661353025207414262,513776446548543988149661353025207414264⟩⟩
def K : DyadicBox := ⟨1492557785780725820207120184685794793709,1494440139825782142889656851428352867940⟩
def obs : Array DyadicBox := #[⟨7303539589359794208968645020867724,7363660164386791889179250024864371⟩,⟨29976416746424607212613906197283677,30187975209651001881445654028856556⟩,⟨91167692957560469481389052551063497,91697495034415430657424655585677935⟩,⟨164816851223451097117294569479058173,165530448476216100148016188492521709⟩,⟨154282594472056957969933776204969590,154701271813476551487145082432034017⟩,⟨67919226659795965158586783935130254,68007919655343854106393691339716768⟩,⟨14701336162572587645078984239072289,14706784945815316602098143304447268⟩,⟨1857844166867296492417573109285207,1858221916969559444101621998871607⟩,⟨161037579083655908863955156092434,161135280963628110902112661196936⟩,⟨9785633224175076970368400369680,9792940771997661275130250868574⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P371
