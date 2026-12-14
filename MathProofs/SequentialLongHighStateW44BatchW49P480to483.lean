import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P480
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨332955907067649060366675091262323844096,332955907067649060366675091262323844097⟩,⟨1831257488872069832016713001942781142528,1831257488872069832016713001942781142534⟩,⟨736165510526572072470718626780998019296,736498466433639721531085301872260343143⟩,⟨665911814135298120733350182524647688192,665911814135298120733350182524647688194⟩⟩
def K : DyadicBox := ⟨3848231011502323679292556352728998033010,3856387486013025262910389323543337393524⟩
def obs : Array DyadicBox := #[⟨7295079458586923055367942071761,7398249551170512610025030094617⟩,⟨59386633584492089819854705276642,60151528347579067333362070894828⟩,⟨364685096101999585753643878840560,368940635633389928207706284649308⟩,⟨1542306590134219654278721536367920,1558282269692125992789857248520818⟩,⟨4259629591532231267010580304046502,4296969950758688357860148773512994⟩,⟨6644273797211587480771881579867524,6688207810170726891354261065597492⟩,⟨4512050012262557356724850336945595,4529964046917528477438403019932852⟩,⟨1096598814852865953892344935067172,1098431609369500046920740132208081⟩,⟨106669000216821410072379916255073,106714525000225504229650832647519⟩,⟨5742117727096403103717105405844,5743006810208044573086882340649⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P480


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P481
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨333997532097390328021539139303941850357,333997532097390328021539139303941850358⟩,⟨1836986426535646804118465266171680176963,1836986426535646804118465266171680176969⟩,⟨738468543467330015255623037001015431139,738802540999427405583644576140319372993⟩,⟨667995064194780656043078278607883700714,667995064194780656043078278607883700716⟩⟩
def K : DyadicBox := ⟨3905080291156549460307352586465671497796,3913409183821014486796740858426822932790⟩
def obs : Array DyadicBox := #[⟨6544858929088753308857581604331,6638012293902009118695516588203⟩,⟨53741305652706247647740882929999,54438209715063270026108861249046⟩,⟨332778824708885857480791868519859,336690646074341899336498789441318⟩,⟨1420326681310710020530322927337368,1435162390937358110839900127016279⟩,⟨3968332723814906676012692435288877,4003490319663369015791932149993434⟩,⟨6293306451042626496135444784945388,6335554586885432414982343971507434⟩,⟨4366583260924559540191632108751372,4384309551533154601945731007650816⟩,⟨1081969303488869362848487233275357,1083834371118127687913500572220372⟩,⟨106256482555854288272582842415820,106304068839844423426092266941151⟩,⟨5721214710393718299093972857415,5722014627365470023715023821275⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P481


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P482
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨331926489410968103393095723749844853258,331926489410968103393095723749844853259⟩,⟨1825595691760324568662026480624146692919,1825595691760324568662026480624146692925⟩,⟨733889468087650476602134645210906970553,734221394577061444705527740934656815410⟩,⟨663852978821936206786191447499689706516,663852978821936206786191447499689706518⟩⟩
def K : DyadicBox := ⟨3793031830297497859899891040762020967018,3801021620446969542597465321837415105786⟩
def obs : Array DyadicBox := #[⟨8118023028733279422002154634302,8232106638172741952393298192848⟩,⟨65523878709416220663287808854608,66362149188690455398330013010929⟩,⟨399067345868703745371913289027191,403690279925162237691773541381715⟩,⟨1672426226921511825349802720032050,1689606120401405060772850902199715⟩,⟨4566105868590865375276587835028139,4605711284211057328201876057772077⟩,⟨7005777439642017549823327700742698,7051406063724035035587354227729102⟩,⟨4657620803089502300428367408531231,4675707162677500639556971107401066⟩,⟨1110840037460891986460106250160878,1112640449841369783544151569435740⟩,⟨107071555232255603385140479292256,107115085249824430705426842241390⟩,⟨5763679307655169619795085861068,5764657947284202420134850856286⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P482


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P483
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨335026949754071284995118506816420841195,335026949754071284995118506816420841196⟩,⟨1842648223647392067473151787490314626572,1842648223647392067473151787490314626578⟩,⟨740744585906251611124207018571106479881,741079612856005682409202137077922900726⟩,⟨670053899508142569990237013632841682390,670053899508142569990237013632841682392⟩⟩
def K : DyadicBox := ⟨3962266707784810517294411803920561323779,3970769798869936057335374499365712627352⟩
def obs : Array DyadicBox := #[⟨5877136921609694325170801605847,5961314653015663979637890765886⟩,⟨48671539528956662863757328677391,49306937777278030767263476136782⟩,⟨303872638061387553737508659399412,307470535842347396075432464760587⟩,⟨1308697190433722787799364525851511,1322479513289054571124946807405352⟩,⟨3698087967931518829235843215231483,3731192845539579031128050091725713⟩,⟨5960783707097038015729369422144899,6001395928241135461029272251740189⟩,⟨4224727440401399230881926167340974,4242255310649337858697686505835818⟩,⟨1067297305102565676894075003341534,1069193720868863278741256644108869⟩,⟨105842973373414615776483409835819,105892634165695618894874637626226⟩,⟨5701424690069308603349479587695,5702143921911353582902512609488⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P483
